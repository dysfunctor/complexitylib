/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOldFactorDispatch
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedPortOffsets
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBodyPrepare
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOldFactorDispatch
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketPreparedClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketJobRequest
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHeaderWrite
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBodyPrepare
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
open SixPartyLayout.NativeMotifInput.TerminalRecordGather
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
local notation "Cuts" => retainedPortCuts hh hd cmp control alu advice cover start eval ports
  v hidden edgeBits order u
local notation "Body" => historyRequestBody Head start P Cuts (List.length AdviceSlice)
local notation "Header" => RequestHeaderTape.header (2 * w + 16) Ticks Body

/-- The row number in the retained terminal descriptor of each original port. -/
noncomputable def retainedPortRow (i : Fin 4) : Fin count :=
  order (ports.key v u (bucketHalfSlot (butterflyPortSlot hd) (butterflyPortSlot hd) i))

local notation "PortRow" => retainedPortRow hh hd cmp control alu advice cover start eval ports
  v order u

/-- Each cut descriptor is the actual word offset from the terminal address order. -/
theorem retainedPortCuts_start (i : Fin 4) :
    (Cuts i).start = Packing.offset (Layout).lengths id (PortRow i) := by
  unfold retainedPortCuts
  apply eval.bucketCuts_start

/-- Subtract the packed tape base from the retained destination column to read
the numeric start used by both request writers. -/
theorem retainedPortCuts_read_destination {rows base : ℕ} {mem source}
    (image : RowImage Layout rows base mem source) (i : Fin 4) :
    mem (rows + 3 * (PortRow i).val + 1) - base = (Cuts i).start := by
  rw [image.destinationWord, retainedPortCuts_start]
  simp only [destination, SixPartyLayout.NativeMotifInput.FieldTape.numberedSlice,
    Nat.add_sub_cancel_left]

/-- The four retained port row numbers suffice to write the canonical cuts.
The numeric offset cells are produced from the authoritative terminal descriptor. -/
theorem retainedPortCuts_exec {W' rows keys base target : ℕ} {mem source}
    (image : RowImage Layout rows base mem source)
    (atKeys : ∀ i : Fin 4, mem (keys + i.val) = (PortRow i).val)
    (beforeKeys : keys + 4 ≤ target) (beforeBase : base ≤ target)
    (fit : Fits W' (target + 4)) (endFit : Fits W' (base + (Layout).extent)) :
    ∃ y, ExecWithin W' PortOffsets.code (PortOffsets.initial rows keys base target mem) y 50 ∧
      (∀ i : Fin 4, y.mem (target + i.val) = (Cuts i).start) ∧
      ∀ a, a < target ∨ target + 4 ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, written, frame⟩ :=
    PortOffsets.code_exec image PortRow atKeys beforeKeys beforeBase fit endFit
  refine ⟨y, run, fun i => (written i).trans ?_, frame⟩
  rw [retainedPortCuts_start]
  rfl

/-- The serialized descriptor and retained payload form the exact bucket request. -/
theorem retainedBucketInput_eq_parts (base : ℕ) (mem : ℕ → ℕ) :
    retainedBucketInput hh hd cmp control alu advice cover start eval ports
        v hidden edgeBits order u base mem =
      RequestHeaderTape.header (2 * w + 16) Ticks Body ++
        WordEmitter.tagBits (retainedBucketLiterals AdviceSlice) ++
        false :: List.ofFn (readTape Layout base mem) := by
  let frame := historyRawFrame h low Head start AdviceSlice P Cuts
  change requestEncoding (2 * w + 16, Ticks, (frame, List.ofFn (readTape Layout base mem))) = _
  rw [requestEncoding_eq_header (2 * w + 16) Ticks frame
    (List.ofFn (BucketLiterals.fixedWord w start)) (retainedBucketLiterals AdviceSlice) _
    (historyRawFrame_exterior Head start AdviceSlice P Cuts)]
  rw [show requestHeader (2 * w + 16) Ticks frame
      (List.ofFn (BucketLiterals.fixedWord w start)) =
      historyRequestHeader Head start P Cuts (2 * w + 16) Ticks (List.length AdviceSlice) from
    historyRequestHeader_eq Head start P Cuts (2 * w + 16) Ticks AdviceSlice,
    historyRequestHeader_eq_body]

/-- Assemble the exact untagged descriptor body in the retained memory. The native program
constructs all cut records and packs the head, opcode and fixed-start fields in wire order.
The original history remains readable at its earlier address. -/
theorem retainedBucketBody_exec {wordWidth : ℕ} (base : ℕ) (mem : ℕ → ℕ)
    (bodyLayout : HistoryBodyLayout)
    (hOne : Fits wordWidth 1) (hMem : ∀ j, Fits wordWidth (mem j))
    (hWidth : Fits wordWidth w) (hLiteral : Fits wordWidth (List.length AdviceSlice))
    (hExtent : Fits wordWidth (Fixed + List.length AdviceSlice * w + (Layout).extent))
    (hHead : ∀ j : Fin 1936, mem (bodyLayout.head + j.val) = Head j)
    (hProg : ∀ j : Fin (ProgramTape.words P).length,
      mem (bodyLayout.program + j.val) = (ProgramTape.words P)[j.val])
    (hFixed : ∀ j : Fin Fixed, mem (bodyLayout.fixed + j.val) =
      (BucketLiterals.fixedWord w start j).toNat)
    (room : bodyLayout.Room wordWidth (ProgramTape.words P).length Fixed
      (encList encNat (List.ofFn Head)).length (encList encNat (ProgramTape.words P)).length
      (encPi RawCut.encoding (historyRequestCuts Cuts (List.length AdviceSlice))).length)
    (hEnd : Fits wordWidth (bodyLayout.output + (Body).length))
    (historyBefore : base + (Layout).extent ≤ bodyLayout.cuts) :
    ∃ y, ExecWithin wordWidth prepareHistoryBodyCode
        (prepareHistoryBodyInput Cuts (List.length AdviceSlice) mem bodyLayout
          (ProgramTape.words P).length Fixed) y
        (prepareHistoryBodyTicks wordWidth (ProgramTape.words P).length Fixed) ∧
      y.regs preparedBodyEndReg = bodyLayout.output + (Body).length ∧
      (∀ j : Fin (Body).length, y.mem (bodyLayout.output + j.val) = ((Body)[j.val]'j.isLt).toNat) ∧
      readTape Layout base y.mem = readTape Layout base mem ∧
      retainedBucketInput hh hd cmp control alu advice cover start eval ports
        v hidden edgeBits order u base y.mem =
        retainedBucketInput hh hd cmp control alu advice cover start eval ports
          v hidden edgeBits order u base mem ∧
      (∀ j < bodyLayout.cuts, y.mem j = mem j) ∧ (∀ j, Fits wordWidth (y.mem j)) ∧
      (∀ j, bodyLayout.output + (Body).length ≤ j → y.mem j = mem j) := by
  obtain ⟨y, exec, finish, body, frame, fit, above⟩ := prepare_history_request_body
    Head start P Cuts (List.length AdviceSlice) mem bodyLayout hOne hMem hWidth hLiteral hExtent
    hHead hProg hFixed room hEnd
  have tape : readTape Layout base y.mem = readTape Layout base mem := by
    funext j
    exact congrArg (fun n : ℕ => decide (n = 1)) (frame _ (by omega))
  refine ⟨y, exec, finish, body, tape, ?_, frame, fit, above⟩
  rw [retainedBucketInput_eq_parts, retainedBucketInput_eq_parts, tape]

/-- Prefix the numeric width and timeout and tag the unwrapped body already written in RAM.
The native header is read back in the complete retained request, whose two remaining bit
bands are the resident advice values and the retained history. -/
theorem retainedBucketHeader_exec {W' : ℕ} (base literalBase src target : ℕ) (mem : ℕ → ℕ)
    (bodyImage : ∀ j : Fin (Body).length, mem (src + j.val) = ((Body)[j.val]'j.isLt).toNat)
    (literalImage : ∀ j : Fin advice.length,
      mem (literalBase + j.val) = (advice[j.val]'j.isLt).2.val)
    (bodyBefore : src + (Body).length ≤ target)
    (tapeBefore : base + (Layout).extent ≤ target)
    (literalBefore : literalBase + advice.length ≤ target)
    (hWidth : Fits W' (2 * w + 16)) (hTicks : Fits W' Ticks)
    (endRoom : Fits W' (target + (Header).length)) :
    let lane := (oldPosition v u).2.val
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length (lane * 2 ^ low)
    let count := LiteralSlices.count pad advice.length (lane * 2 ^ low) (2 ^ low)
    ∃ y, Exec W' RequestHeaderTape.code
        (RequestHeaderTape.initial mem target (2 * w + 16) Ticks src (Body).length) y
        (8 * ((2 * w + 16) + (Ticks).bits.length) + 9 * (Body).length + 12) ∧
      y.regs RequestHeaderTape.endReg = target + (Header).length ∧
      (∀ j < target, y.mem j = mem j) ∧
      retainedBucketInput hh hd cmp control alu advice cover start eval ports
          v hidden edgeBits order u base mem =
        (List.ofFn fun j : Fin (Header).length => decide (y.mem (target + j.val) = 1)) ++
        WordEmitter.tagBits (WordEmitter.payload y.mem (literalBase + first) w count) ++
        false :: List.ofFn (readTape Layout base y.mem) := by
  intro lane pad first count
  obtain ⟨y, exec, written, finish⟩ := RequestHeaderTape.code_exec mem target
    (2 * w + 16) Ticks src Body hWidth hTicks bodyImage bodyBefore endRoom
  have frame (j : ℕ) (hj : j < target) : y.mem j = mem j := by
    rw [written, RequestHeaderTape.writeBits_before _ _ _ hj]
  have headerBytes :
      (List.ofFn fun j : Fin (Header).length => decide (y.mem (target + j.val) = 1)) =
        Header := by
    apply List.ext_getElem
    · exact List.length_ofFn
    · intro i hi hi'
      simp only [List.getElem_ofFn]
      have read := (congrFun written (target + i)).trans
        (RequestHeaderTape.writeBits_read _ _ _ ⟨i, hi'⟩)
      change decide (y.mem (target + i) = 1) = (Header)[i]'hi'
      exact (congrArg (fun a : ℕ => decide (a = 1)) read).trans (by
        cases (Header)[i]'hi' <;> rfl)
  have advAfter (j : Fin advice.length) :
      y.mem (literalBase + j.val) = (advice[j.val]'j.isLt).2.val :=
    (frame _ ((Nat.add_lt_add_left j.isLt literalBase).trans_le literalBefore)).trans
      (literalImage j)
  have tapeAfter : readTape Layout base y.mem = readTape Layout base mem := by
    funext j
    exact congrArg (fun n : ℕ => decide (n = 1))
      (frame _ ((Nat.add_lt_add_left j.isLt base).trans_le tapeBefore))
  have literalBytes : retainedBucketLiterals AdviceSlice =
      WordEmitter.payload y.mem (literalBase + first) w count :=
    retainedBucketLiterals_eq_payload (oldPosition v u) advice literalBase y.mem advAfter
  refine ⟨y, exec, finish, frame, ?_⟩
  rw [retainedBucketInput_eq_parts, headerBytes, tapeAfter, literalBytes]

end Bucket

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
