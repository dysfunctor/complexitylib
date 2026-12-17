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
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyNumbering
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork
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



end Prepared
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
