/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalOldIndicator
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalRelayMachine
public import CslibFrontier.Computability.WordRAM.InputArray
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketPreparedClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketIterationClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import Mathlib.Data.List.GetD

/-!
# Check the original physical bucket and relay factors on retained history

The original half-port fields use the same four terminal cuts at every cursor.
A relay frame enumerates them in the scalar order of the fixed physical relay
processor. The checked verdict can be used in the original owner fiber's conjunction.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch SlotDirection Turing Turing.MultiTapeTM
open SixPartyLayout.NativeMotifInput ShrinkVertexStep

/-- The first port begins after the standard header and the 25 serialized registers. -/
abbrev relayBase : ℕ := 26

/-- The initialized input of the original relay processor: 25 register words followed
by the four old ports, with each bit in the actual physical slot order. -/
def relayWords {h low r k w : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w)) : List ℕ :=
  let L := RelayScan.physical pos.1 low (tickWidth r k w + memoryWidth h low w) relayBase
  List.ofFn (RelayScan.initial L (fun _ => 0)).regs ++
    (List.finRange 4).flatMap (fun i => List.ofFn fun j => (ports i j).toNat)

/-- The relay memory input has exactly four original ports and the processor's fixed bank. -/
theorem relayWords_length {h low r k w : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w)) :
    (relayWords pos ports).length = 25 + 4 * inputPortSize h low r k w := by
  simp [relayWords, List.length_flatMap, List.map_const']
  omega

private theorem relayWords_reg {h low r k w : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w)) (j : Fin 25) :
    let L := RelayScan.physical pos.1 low (tickWidth r k w + memoryWidth h low w) relayBase
    (RelayScan.initial L (Data.init (relayWords pos ports) : Data 25).mem).regs j =
      (relayWords pos ports).getD j.val 0 := by
  intro L
  unfold relayWords
  rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using j.isLt),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
    List.getElem_ofFn]
  rfl

private theorem relayWords_read {h low r k w : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w)) (i : Fin 4)
    (j : Fin (inputPortSize h low r k w)) :
    (Data.init (relayWords pos ports) : Data 25).mem
      (relayBase + i.val * inputPortSize h low r k w + j.val) = (ports i j).toNat := by
  let L := RelayScan.physical pos.1 low (tickWidth r k w + memoryWidth h low w) relayBase
  have read := Data.init_mem_flatMap_finRange (r := 25)
    (List.ofFn (RelayScan.initial L (fun _ => 0)).regs) (fun i j => (ports i j).toNat) i j
  simpa only [relayWords, List.ofFn_eq_map, List.length_map, List.length_finRange,
    ← Nat.add_assoc, L, relayBase] using read

private theorem relayRows_ordinal {h low r k w : ℕ} (v : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w))
    (bits : Butterfly.Arc h → Port h low r k w → Bool)
    (reads : ∀ i j, ports i j = bits (packetArc v i) (portIndex.symm j)) :
    let L := RelayScan.physical v.1 low (tickWidth r k w + memoryWidth h low w) relayBase
    let mem := (Data.init (relayWords v ports) : Data 25).mem
    (∀ b s, mem (L.outBase b + ordinal s) = (bits (v, b) s).toNat) ∧
      ∀ b s, mem (L.incBase b + ordinal s) = (bits (incoming v b) s).toNat := by
  intro L mem
  constructor
  · intro b s
    let i : Fin 4 := ⟨b.toNat, (Bool.toNat_lt b).trans (by decide)⟩
    have key : packetArc v i = (v, b) := by cases b <;> rfl
    change mem (relayBase + i.val * inputPortSize h low r k w + ordinal s) = _
    rw [← portIndex_val s, show mem _ = _ from relayWords_read v ports i (portIndex s),
      reads, Equiv.symm_apply_apply, key]
  · intro b s
    let i : Fin 4 := ⟨2 + b.toNat, by have := Bool.toNat_lt b; omega⟩
    have key : packetArc v i = incoming v b := by cases b <;> rfl
    change mem (relayBase + i.val * inputPortSize h low r k w + ordinal s) = _
    rw [← portIndex_val s, show mem _ = _ from relayWords_read v ports i (portIndex s),
      reads, Equiv.symm_apply_apply, key]

private theorem relay_width_pos (h low r k w : ℕ) :
    0 < tickWidth r k w + memoryWidth h low w := by
  dsimp only [memoryWidth]
  omega

/-- A fixed binary machine checks the nonzero cursor on the physical original ports. -/
def VerifiesOldRelay {tapes : ℕ} {Q : Type} (threshold : ℕ)
    (tm : MultiTapeTM tapes Bool Q) : Prop :=
  ∀ {h low t r k w W : ℕ} {K : Type} [Field K] (n : ℕ)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : RowAdjacency.Row r k)
    (v : Position h) (_ : v.1.val ≠ 0) (bits : Butterfly.Arc h → Port h low r k w → Bool)
    (ports : Fin 4 → BitString (inputPortSize h low r k w))
    (_ : ∀ i j, ports i j = bits (packetArc v i) (portIndex.symm j)),
    let port := inputPortSize h low r k w
    let words := relayWords v ports
    let ticks := 55 * port + 58
    let last := tm.runFrom (tm.initCfg (RelayScan.requestEncoding (W, ticks, words))) (n ^ 20)
    threshold ≤ n → Fits W (relayBase + 4 * port + 2 * (h + low)) →
    InputFits W words → words.length ≤ n ^ 2 → ticks ≤ n ^ 2 → W + 1 ≤ n →
    4 * (RelayScan.requestEncoding (W, ticks, words)).length ≤ n ^ 18 →
    last.Halted ∧ (last.output = encNat 1 ↔
      (physicalNetwork pre cap cmp control alu p start
        (fun a => (BucketTerminal.haltOne a : K))).tensor v bits = 1)

/-- One fixed binary relay machine checks the actual field-valued old factor for every
nonzero original cursor. Its input is made from the retained four-word slices. -/
theorem exists_relayChecksOld :
    ∃ (threshold tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM tapes Bool Q),
      VerifiesOldRelay threshold tm := by
  obtain ⟨threshold, tapes, Q, finite, tm, relay⟩ := RelayScan.exists_physical_machine
  refine ⟨threshold, tapes, Q, finite, tm, ?_⟩
  unfold VerifiesOldRelay
  intro h low t r k w W K field n pre cap cmp control alu p start v hv bits ports reads
    port words ticks last hN room fit cells clock width encoded
  let key := Memory.sortKey (h + low) (w + 1) w
  obtain ⟨out, inc⟩ := relayRows_ordinal v ports bits reads
  have len : 25 ≤ words.length := by
    rw [show words.length = _ from relayWords_length v ports]
    omega
  have endFit : Fits W (words.length + 1) := by
    rw [show words.length = _ from relayWords_length v ports]
    exact room.of_le (by unfold relayBase; omega)
  obtain ⟨halt, exactCheck⟩ := relay _ n W h low (tickWidth r k w) (memoryWidth h low w)
    relayBase key v (fun b => bits (v, b)) (fun b => bits (incoming v b)) words
    hN (relay_width_pos h low r k w) room fit len endFit (relayWords_reg v ports) out inc
    cells clock width encoded
  refine ⟨halt, exactCheck.trans ?_⟩
  unfold physicalNetwork
  rw [tensor_of_relay _ _ _ v hv bits]
  change Butterfly.checks (Neighbors.mask (physicalSchedule h low r k w)) (fun _ _ => true)
      v (fun b => bits (v, b)) (fun b => bits (incoming v b)) ↔ _
  split_ifs with good <;> simp [good]


/-- Numerical prerequisites for the actual initialized relay processor. -/
structure RelayBudget (n W h low k w : ℕ) (words : List ℕ) : Prop where
  /-- The four port buffers and direction arithmetic fit the verified word width. -/
  room : Fits W (relayBase + 4 * inputPortSize h low 115 k w + 2 * (h + low))
  /-- The serialized native input fits that same width. -/
  input : InputFits W words
  /-- The native input length is below the private budget. -/
  cells : words.length ≤ n ^ 2
  /-- The fixed scan and register load are below the native timeout. -/
  ticks : 55 * inputPortSize h low 115 k w + 58 ≤ n ^ 2
  /-- The private word width fits the ambient bound. -/
  width : W + 1 ≤ n
  /-- The encoded input fits the fixed private simulation clock. -/
  encoded : 4 * (RelayScan.requestEncoding
    (W, 55 * inputPortSize h low 115 k w + 58, words)).length ≤ n ^ 18

section Prepared
set_option autoImplicit false

-- Unfold the nested native register and replay images when comparing the execution.

open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program BorderBucketBounds)
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather

variable {h d low t k w : ℕ} {K W E : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low))
  (start : RowAdjacency.Row 115 k)
  {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition h h → W} {records : RecordFamily W}

local notation "P" => Memory.ordinary program
local notation "pre" => Clock.literals h low t advice
local notation "cap" => Clock.length_literals advice cover
local notation "haltOne" => (fun a => (BucketTerminal.haltOne a : K))
local notation "N" => paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu P start haltOne

variable (eval : PreparedContraction
    (paddedButterflyPhysicalNetwork hh hd (Clock.literals h low t advice)
      (Clock.length_literals advice cover) cmp control alu (Memory.ordinary program) start
      (fun a => (BucketTerminal.haltOne a : K))) M place records.Address)
  (ports : OriginalPortRecords eval) (v : W) (hidden : eval.Hidden v)
  (edgeBits : (e : E) → BitString (M.width e))
  {count : ℕ} (order : records.Address v ≃ Fin count)

include hh hd cmp control alu advice cover start ports

local notation "Layout" => eval.sourceLayout v hidden edgeBits order
local notation "Packed" => FieldTape.pack Layout (eval.sourceWords v hidden edgeBits order)

/-- The original physical vertex of an owner in the selected fiber. -/
abbrev oldPosition (u : {u // place u = v}) :=
  (numberedButterflyPosition h).symm u.val

local notation "OldBits" =>
  (fun (u : {u // place u = v}) =>
    readPaddedButterflyBits (h := h) (low := low) (r := 115) (k := k) (w := w)
      hd (eval.oldAssignment v hidden edgeBits u))


/-- The verified bucket machine uses the actual gathered history as its hidden tape.
Its encoded result is one exactly when the original retained factor is one. -/
theorem bucketRetained_accepts {tapes : ℕ} {Q : Type} (tm : MultiTapeTM tapes Bool Q)
    {threshold n R recordCap fieldGain : ℕ}
    (verified : VerifiesPreparedBucket (K := K) hh hd cmp control alu P advice cover start
      threshold tm eval ports)
    (profile : BorderBucketBounds n R h low t k w recordCap fieldGain)
    (hThreshold : threshold ≤ n) (bounded : eval.BoundsFieldWidths fieldGain)
    (hCount : count ≤ recordCap) (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (u : {u // place u = v}) (cursor : u.val.1.val = 0) (base : ℕ) (mem : ℕ → ℕ)
    (gathered : readTape Layout base mem = Packed) :
    ∃ (ticks : ℕ) (frame : RawFrame × List Bool),
      frame.2 = List.ofFn (readTape Layout base mem) ∧
      let z := tm.runFrom (tm.initCfg (requestEncoding (2 * w + 16, ticks, frame))) (n ^ 20)
      z.Halted ∧ (z.output = encNat 1 ↔
        (N).tensor u.val (eval.oldAssignment v hidden edgeBits u) = 1)
    := by
  rw [gathered]
  obtain ⟨_, value, bit, halt, output, sound⟩ :=
    VerifiesPreparedBucket.run_of_border_bounds
      hh hd cmp control alu advice cover start
      verified profile hThreshold bounded v hidden edgeBits u order hCount cursor dense
  refine ⟨_, _, ?_, halt, ?_⟩
  · rfl
  · rw [output, encNat.injective.eq_iff, ← sound]
    have binary : value = 0 ∨ value = 1 := by omega
    rcases binary with rfl | rfl <;> simp

/-- The four relay arguments also come from the existing prepared bucket cuts.
Their order is unchanged at nonzero original cursors. -/
theorem relayCuts_read (u : {u // place u = v}) (base : ℕ) (mem : ℕ → ℕ)
    (gathered : readTape Layout base mem = Packed) :
    ∃ cut : Fin 4 → SixPartyLayout.NativeMotifInput.Slice (Layout).extent
        (inputPortSize h low 115 k w),
      ∀ i j, (cut i).read (readTape Layout base mem) j =
        OldBits u (packetArc (oldPosition v u) i) (portIndex.symm j) := by
  rw [gathered]
  let slots := butterflyPortSlot hd
  let key (i : Fin 4) := ports.key v u (bucketHalfSlot slots slots i)
  have read := ports.paddedBucketRead hh hd pre cap cmp control alu P start haltOne
    v hidden edgeBits u
  let vertex := oldPosition v u
  let bits : Butterfly.Arc h → Port h low 115 k w → Bool := OldBits u
  exact ⟨eval.bucketCuts v hidden edgeBits order vertex bits key read,
    eval.bucketCuts_read v hidden edgeBits order vertex bits key read⟩

/-- The nonzero-cursor processor receives the exact four cuts into the same retained tape
used by the bucket verifier. -/
theorem relayRetained_accepts {tapes : ℕ} {Q : Type} (tm : MultiTapeTM tapes Bool Q)
    {threshold n privateWidth : ℕ} (verified : VerifiesOldRelay threshold tm)
    (hThreshold : threshold ≤ n) (u : {u // place u = v}) (cursor : u.val.1.val ≠ 0)
    (base : ℕ) (mem : ℕ → ℕ) (gathered : readTape Layout base mem = Packed)
    (budget : ∀ fields : Fin 4 → BitString (inputPortSize h low 115 k w),
      (∀ i j, fields i j = OldBits u (packetArc (oldPosition v u) i) (portIndex.symm j)) →
      RelayBudget n privateWidth h low k w (relayWords (oldPosition v u) fields)) :
    ∃ cut : Fin 4 → SixPartyLayout.NativeMotifInput.Slice (Layout).extent
        (inputPortSize h low 115 k w),
      (∀ i j, (cut i).read (readTape Layout base mem) j =
        OldBits u (packetArc (oldPosition v u) i) (portIndex.symm j)) ∧
      let words := relayWords (oldPosition v u) (fun i => (cut i).read (readTape Layout base mem))
      let ticks := 55 * inputPortSize h low 115 k w + 58
      let z := tm.runFrom (tm.initCfg (RelayScan.requestEncoding (privateWidth, ticks, words)))
        (n ^ 20)
      z.Halted ∧ (z.output = encNat 1 ↔
        (N).tensor u.val (eval.oldAssignment v hidden edgeBits u) = 1) := by
  obtain ⟨cut, reads⟩ := relayCuts_read hh hd cmp control alu advice cover start eval ports
    v hidden edgeBits order u base mem gathered
  let fields (i : Fin 4) := (cut i).read (readTape Layout base mem)
  have fit := budget fields reads
  have oldCursor : (oldPosition v u).1.val ≠ 0 := cursor
  unfold VerifiesOldRelay at verified
  obtain ⟨halt, exactVerdict⟩ := verified (K := K) n pre cap cmp control alu P start
    (oldPosition v u)
    oldCursor (OldBits u) fields reads hThreshold fit.room fit.input fit.cells fit.ticks
    fit.width fit.encoded
  refine ⟨cut, reads, halt, exactVerdict.trans ?_⟩
  have pos : numberedButterflyPosition h (oldPosition v u) = u.val :=
    Equiv.apply_symm_apply _ _
  rw [← paddedButterflyPhysicalNetwork_tensor hh hd pre cap cmp control alu P start haltOne
    (oldPosition v u) (eval.oldAssignment v hidden edgeBits u), pos]

omit ports in
/-- The product over the original owner fiber is the indicator of the physical output
verdicts in its supplied owner order. Only the per-owner machine verdict is needed. -/
theorem orderedOldFactors_eq_indicator {owners : ℕ}
    (ownerOrder : {u // place u = v} ≃ Fin owners) (output : Fin owners → List Bool)
    (sound : ∀ i, output i = encNat 1 ↔
      (N).tensor (ownerOrder.symm i).val (eval.oldAssignment v hidden edgeBits (ownerOrder.symm i))
        = 1) :
    letI := Fintype.ofFinite {u // place u = v}
    (∏ u : {u // place u = v}, (N).tensor u.val (eval.oldAssignment v hidden edgeBits u)) =
      if (List.ofFn fun i => decide (output i = encNat 1)).all id then 1 else 0 := by
  classical
  have detects : ((List.ofFn fun i => decide (output i = encNat 1)).all id = true) ↔
      ∀ u : {u // place u = v},
        (N).tensor u.val (eval.oldAssignment v hidden edgeBits u) = 1 := by
    rw [List.all_eq_true]
    constructor
    · intro hall u
      have verdict := hall _ (List.mem_ofFn.mpr ⟨ownerOrder u, rfl⟩)
      change decide (output (ownerOrder u) = encNat 1) = true at verdict
      have accepted := (sound (ownerOrder u)).mp (of_decide_eq_true verdict)
      simpa only [Equiv.symm_apply_apply] using accepted
    · intro all b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact decide_eq_true ((sound i).mpr (all (ownerOrder.symm i)))
  rw [paddedButterfly_oldProduct_eq_indicator hh hd pre cap cmp control alu P start
    eval v hidden edgeBits]
  simp only [detects]
  split_ifs <;> rfl


/-- The ordered original owner checks are actual completed private executions on one
retained tape. Cursor zero uses the prepared bucket request and every other cursor uses
the framed scalar relay processor. Their output conjunction gives the old tensor factor. -/
theorem orderedOldFactors_run {owners bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold n R recordCap fieldGain privateWidth : ℕ}
    (bucket : VerifiesPreparedBucket (K := K) hh hd cmp control alu P advice cover start
      bucketThreshold bucketMachine eval ports)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n R h low t k w recordCap fieldGain)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (bounded : eval.BoundsFieldWidths fieldGain) (hCount : count ≤ recordCap)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (ownerOrder : {u // place u = v} ≃ Fin owners) (base : ℕ) (mem : ℕ → ℕ)
    (gathered : readTape Layout base mem = Packed)
    (ready : ∀ u : {u // place u = v}, u.val.1.val ≠ 0 →
      ∀ fields : Fin 4 → BitString (inputPortSize h low 115 k w),
        (∀ i j, fields i j = OldBits u (packetArc (oldPosition v u) i) (portIndex.symm j)) →
        RelayBudget n privateWidth h low k w (relayWords (oldPosition v u) fields)) :
    ∃ output : Fin owners → List Bool,
      (∀ i, let u := ownerOrder.symm i
        (∃ (ticks : ℕ) (frame : RawFrame × List Bool), u.val.1.val = 0 ∧
          frame.2 = List.ofFn (readTape Layout base mem) ∧
          let z := bucketMachine.runFrom
            (bucketMachine.initCfg (requestEncoding (2 * w + 16, ticks, frame))) (n ^ 20)
          z.Halted ∧ z.output = output i) ∨
        (∃ cut : Fin 4 → SixPartyLayout.NativeMotifInput.Slice (Layout).extent
            (inputPortSize h low 115 k w), u.val.1.val ≠ 0 ∧
          (∀ j b, (cut j).read (readTape Layout base mem) b =
            OldBits u (packetArc (oldPosition v u) j) (portIndex.symm b)) ∧
          let words := relayWords (oldPosition v u)
            (fun j => (cut j).read (readTape Layout base mem))
          let z := relayMachine.runFrom
            (relayMachine.initCfg (RelayScan.requestEncoding
              (privateWidth, 55 * inputPortSize h low 115 k w + 58, words))) (n ^ 20)
          z.Halted ∧ z.output = output i)) ∧
      letI := Fintype.ofFinite {u // place u = v}
      (∏ u : {u // place u = v}, (N).tensor u.val (eval.oldAssignment v hidden edgeBits u)) =
        if (List.ofFn fun i => decide (output i = encNat 1)).all id then 1 else 0 := by
  classical
  have oneOwner (i : Fin owners) :
      ∃ output : List Bool, let u := ownerOrder.symm i
        ((∃ (ticks : ℕ) (frame : RawFrame × List Bool), u.val.1.val = 0 ∧
          frame.2 = List.ofFn (readTape Layout base mem) ∧
          let z := bucketMachine.runFrom
            (bucketMachine.initCfg (requestEncoding (2 * w + 16, ticks, frame))) (n ^ 20)
          z.Halted ∧ z.output = output) ∨
        (∃ cut : Fin 4 → SixPartyLayout.NativeMotifInput.Slice (Layout).extent
            (inputPortSize h low 115 k w), u.val.1.val ≠ 0 ∧
          (∀ j b, (cut j).read (readTape Layout base mem) b =
            OldBits u (packetArc (oldPosition v u) j) (portIndex.symm b)) ∧
          let words := relayWords (oldPosition v u)
            (fun j => (cut j).read (readTape Layout base mem))
          let z := relayMachine.runFrom
            (relayMachine.initCfg (RelayScan.requestEncoding
              (privateWidth, 55 * inputPortSize h low 115 k w + 58, words))) (n ^ 20)
          z.Halted ∧ z.output = output)) ∧
        (output = encNat 1 ↔ (N).tensor u.val (eval.oldAssignment v hidden edgeBits u) = 1) := by
    let u := ownerOrder.symm i
    by_cases cursor : u.val.1.val = 0
    · obtain ⟨ticks, frame, tape, halt, result⟩ := bucketRetained_accepts
        hh hd cmp control alu advice cover start eval ports v hidden edgeBits order
        bucketMachine bucket profile bucketReady bounded hCount dense u cursor base mem gathered
      exact ⟨_, Or.inl ⟨ticks, frame, cursor, tape, halt, rfl⟩, result⟩
    · obtain ⟨cut, reads, halt, result⟩ := relayRetained_accepts
        hh hd cmp control alu advice cover start eval ports v hidden edgeBits order
        relayMachine relay relayReady u cursor base mem gathered (ready u cursor)
      exact ⟨_, Or.inr ⟨cut, cursor, reads, halt, rfl⟩, result⟩
  choose output runs exactOutput using oneOwner
  exact ⟨output, runs, orderedOldFactors_eq_indicator hh hd cmp control alu advice cover start
    eval v hidden edgeBits ownerOrder output exactOutput⟩


end Prepared
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
