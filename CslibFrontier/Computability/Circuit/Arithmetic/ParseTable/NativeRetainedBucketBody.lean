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

/-- The literal portion of the exact request in the physical high-bit-first order. -/
def retainedBucketLiterals (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) : List Bool :=
  (List.ofFn fun i : Fin slice.length => List.ofFn (BitString.highBits w (slice[i]).2.val)).flatten

variable {d : ℕ} {K W E : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low)) (start : RowAdjacency.Row 115 k)
  {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition h h → W} {records : RecordFamily W}

variable (eval : PreparedContraction (paddedButterflyPhysicalNetwork hh hd
    (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu
    (Memory.ordinary program) start (fun a => (BucketTerminal.haltOne a : K)))
    M place records.Address)
  (ports : OriginalPortRecords eval) (v : W) (hidden : eval.Hidden v)
  (edgeBits : (e : E) → BitString (M.width e)) {count : ℕ}
  (order : records.Address v ≃ Fin count) (u : {u // place u = v})

end Bucket

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
