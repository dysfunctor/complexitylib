/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOldFactorDispatch
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape
public import CslibFrontier.Computability.WordRAM.CopyExact
public import CslibFrontier.Computability.WordRAM.Trace.JobArrayEmitter
public import CslibFrontier.Computability.WordRAM.UniformRecord
import all CslibFrontier.Computability.WordRAM.UniformRecord
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOldFactorDispatch
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock

/-! # Native descriptor bytes for the retained cursor-zero bucket -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

open WordRAM WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput ShrinkVertexStep
open Turing Turing.MultiTapeTM Cslib.Encoding Jobs
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program)

section Bucket

variable {h low t k w : ℕ}

local notation "P" => Memory.ordinary program
local notation "D" => inputPortSize h low 115 k w
local notation "Fixed" => (117 * k + (w + 1))

/-- The original processor's register image depends on the numbered bucket position and
the public clock material. The retained candidate enters through the four cut starts. -/
noncomputable def retainedBucketHead (t k : ℕ) (bucket : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (low : ℕ) : Fin 1936 → ℕ :=
  let slice := Clock.bucketAdvice h low t advice bucket.2
  let dispatch := ProgramTape.backend (instructionArea h low 115 k w slice.length (P).length)
  let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
  (initialWith dispatch bucket low t 115 k inputBase (inputFixed h low 115 k w)
    (inputClip h low 115 k w) advice (fun _ => 0) (zero 267) (zero 544)
    (zero 238) (zero 89)).regs

/-- The private processor's actual input length is governed by the clipped bucket, while
its timeout charges the original public advice length. -/
def retainedBucketTicks (t k : ℕ) (bucket : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (low : ℕ) : ℕ :=
  3878 + serializedTicks bucket low t 115 k w advice.length

/-- The literal portion of the exact request in the physical high-bit-first order. -/
def retainedBucketLiterals (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) : List Bool :=
  (List.ofFn fun i : Fin slice.length => List.ofFn (BitString.highBits w (slice[i]).2.val)).flatten

/-- The physically serialized head uses the original advice length. Its words do
not depend on any literal value. -/
theorem retainedBucketHead_eq_of_length {t k low : ℕ} (bucket : Position h)
    {a b : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))} (length : a.length = b.length) :
    retainedBucketHead t k bucket a low = retainedBucketHead t k bucket b low := by
  unfold retainedBucketHead NativeWeightedBucket.initialWith Butterfly.BucketReplay.initialWith
  simp only [Clock.bucketAdvice_length, Clock.literals, List.length_append,
    List.length_replicate, List.length_map, length]

/-- The packed literal bits of the bucket come from the cropped public word band. -/
theorem retainedBucketLiterals_eq_payload {t low : ℕ} (bucket : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (literalBase : ℕ) (mem : ℕ → ℕ)
    (image : ∀ j : Fin advice.length, mem (literalBase + j.val) = (advice[j.val]'j.isLt).2.val) :
    let pad := 2 ^ (h + low) - (advice.length + t)
    let base := bucket.2.val * 2 ^ low
    let first := LiteralSlices.cut pad advice.length base
    let count := LiteralSlices.count pad advice.length base (2 ^ low)
    retainedBucketLiterals (Clock.bucketAdvice h low t advice bucket.2) =
      WordEmitter.payload mem (literalBase + first) w count := by
  intro pad base first count
  let slice := Clock.bucketAdvice h low t advice bucket.2
  have len : slice.length = count := Clock.bucketAdvice_length h low t advice bucket.2
  have endLe : first + count ≤ advice.length := LiteralSlices.end_le ..
  unfold retainedBucketLiterals WordEmitter.payload
  congr 1
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using len
  · intro j hj hj'
    simp only [List.getElem_ofFn]
    have bound : first + j < advice.length := by
      simp only [List.length_ofFn] at hj'
      omega
    have get : (slice[j]'(by simpa only [List.length_ofFn] using hj)).2.val =
        (advice[first + j]'bound).2.val := by
      simp only [slice, Clock.bucketAdvice, List.getElem_take, List.getElem_drop]
      rfl
    change List.ofFn (BitString.highBits w (slice[j]'(by
      simpa only [List.length_ofFn] using hj)).2.val) = _
    rw [get, Nat.add_assoc, image ⟨first + j, bound⟩]
    exact (WordEmitter.digits_highBits (advice[first + j].2).isLt).symm

variable {d : ℕ} {K W E : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low)) (start : RowAdjacency.Row 115 k)
  {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition h h → W} {records : RecordFamily W}

local notation "pre" => Clock.literals h low t advice
local notation "cap" => Clock.length_literals advice cover
local notation "haltOne" => (fun a => (BucketTerminal.haltOne a : K))

variable (eval : PreparedContraction (paddedButterflyPhysicalNetwork hh hd
    (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu
    (Memory.ordinary program) start (fun a => (BucketTerminal.haltOne a : K)))
    M place records.Address)
  (ports : OriginalPortRecords eval) (v : W) (hidden : eval.Hidden v)
  (edgeBits : (e : E) → BitString (M.width e)) {count : ℕ}
  (order : records.Address v ≃ Fin count) (u : {u // place u = v})

local notation "Layout" => eval.sourceLayout v hidden edgeBits order
local notation "Head" => retainedBucketHead t k (oldPosition v u) advice low
local notation "AdviceSlice" => Clock.bucketAdvice h low t advice (Prod.snd (oldPosition v u))
local notation "Ticks" => retainedBucketTicks t k (oldPosition v u) advice low

/-- The row number in the retained terminal descriptor of each original port. -/
noncomputable def retainedPortRow (i : Fin 4) : Fin count :=
  order (ports.key v u (bucketHalfSlot (butterflyPortSlot hd) (butterflyPortSlot hd) i))

local notation "PortRow" => retainedPortRow hh hd cmp control alu advice cover start eval ports
  v order u

end Bucket

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
