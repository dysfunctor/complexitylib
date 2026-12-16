/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRetainedTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedAbsorbedTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedAbsorbedTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedRetainedCopy

/-!
# Produce the canonical supply payload before the selected native gather

A fixed native pass allocates the supply fields, copies the private projection
of the selected recursive words and scatters the actual child subdivisions
into the retained intervals. Both kinds of payload readback hold in one memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedSupplyPayload

open Geometry SixPartyLayout NativeMotifInput WordRAM PlacementTable
open NativePreparedPartyBanks

/-- Fixed absolute offset, absorbed source copy and ranked retained slot scatter. -/
def code : Code .exact 34 :=
  NativeOrdered.followedBy NativePreparedOffsets.code
    (NativeOrdered.followedBy ArrayCopy.exactProgram NativePreparedRetainedCopy.code)

/-- Start the three native banks with the public table layout and original private memory. -/
def initial (T : NativePreparedRetainedCopy.Arrays)
    (widths raw base motifs retained extent : ℕ) (mem : ℕ → ℕ) : Data 34 :=
  let offsets := NativePreparedOffsets.initialAt widths T.supply (motifs * 8) base mem
  let copy : Data 7 := ⟨![raw, base, extent, 0, 0, 0, 0], mem⟩
  let retained := NativePreparedRetainedCopy.initial T retained mem
  NativeOrdered.banks offsets (NativeOrdered.banks copy retained.regs).regs

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Counts" => cutCounts (2 ^ j) out step.layout
local notation "Retained" => Motifs * (∑ c, Counts c)
local notation "Padding" => (Nodes * 2 ^ r) * (out - physicalDegree (2 ^ j) out step.layout)
local notation "Slots" => Retained + Padding
local notation "Arcs" => Nodes * out * 2 ^ r
local notation "tape" => step.supplyTape N term
local notation "child" => step.outputNumbering.network term.network

/-- Put both new outputs above all original metadata and raw bits. -/
structure Before (T : NativePreparedRetainedCopy.Arrays)
    (widths raw base motifs slots arcs extent : ℕ) : Prop where
  widths : widths + motifs * 8 ≤ T.supply
  privateData : raw + extent ≤ T.supply
  slotRows : T.slots + slots * 6 ≤ T.supply
  departures : T.departures + slots ≤ T.supply
  childTable : T.child + arcs ≤ T.supply
  supply : T.supply + motifs * 8 ≤ base

/-- Preserving the child pointer table and the words it addresses preserves the reads
and the original endpoint bound, even when the table follows the data. -/
theorem childImage_of_prefix {pointers limit cutoff : ℕ} {mem next : ℕ → ℕ}
    {bits : (a : Arc Nodes out r) → BitString ((child).width a)}
    (source : step.RawChildImage N term bits pointers mem)
    (ends : ∀ a : Arc Nodes out r,
      mem (pointers + (arcNumber Nodes out r a).val) + (child).width a ≤ limit)
    (table : pointers + Arcs ≤ cutoff) (data : limit ≤ cutoff)
    (frame : ∀ addr < cutoff, next addr = mem addr) :
    step.RawChildImage N term bits pointers next ∧ ∀ a : Arc Nodes out r,
      next (pointers + (arcNumber Nodes out r a).val) + (child).width a ≤ limit := by
  have ptr (a : Arc Nodes out r) :
      next (pointers + (arcNumber Nodes out r a).val) =
        mem (pointers + (arcNumber Nodes out r a).val) :=
    frame _ ((Nat.add_lt_add_left (arcNumber Nodes out r a).isLt _).trans_le table)
  constructor
  · intro a i
    rw [ptr]
    exact (frame _ ((Nat.add_lt_add_left i.isLt _).trans_le ((ends a).trans data))).trans
      (source a i)
  · intro a
    rw [ptr]
    exact ends a

/-- Generate both raw supply payload predicates from the original child bits and the private
projection of the same recursive assignment, with exact intervals and an explicit clock. -/
theorem exec {w widths raw base U : ℕ} (T : NativePreparedRetainedCopy.Arrays)
    (hidden : step.LevelHiddenAssignment N term)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem : ℕ → ℕ)
    (before : Before T widths raw base Motifs Slots Arcs (tape).extent)
    (widthImage : ∀ (i : Fin Motifs) (e : Supply),
      mem (widths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e)
    (slots : ∀ (i : Fin Slots) (c : Fin 6),
      mem (T.slots + i.val * 6 + c.val) =
        NativeSlotRecord.fields step term.width (step.slotRow i) c)
    (departures : ∀ i : Fin Slots,
      mem (T.departures + i.val) = (arcNumber Nodes out r (step.sourceDart i)).val)
    (privateImage : step.AbsorbedInputImage N term hidden raw mem)
    (childRead : step.RawChildImage N term bits T.child mem)
    (childData : ∀ a : Arc Nodes out r,
      mem (T.child + (arcNumber Nodes out r a).val) + (child).width a ≤ T.supply)
    (bound : ∀ a, (child).width a ≤ U)
    (one : Fits w 1) (countFit : Fits w Retained)
    (room : Fits w (base + (tape).extent)) :
    ∃ y, ExecWithin w code (initial T widths raw base Motifs Retained (tape).extent mem) y
      ((8 * (Motifs * 8) + 2) + (7 * (tape).extent + 4) + (Retained * (7 * U + 26) + 2)) ∧
      (∀ m e, y.mem (step.supplyPointerAddress T.supply m e) =
        supplyAddress step N term base m e) ∧
      RetainedPayload step N term bits base y.mem ∧
      (∀ v : Fin (Nodes * 2 ^ r), AbsorbedPayload step N term v
        (hidden ((positionNumber Nodes r).symm v)) base y.mem) ∧
      ∀ a, (a < T.supply ∨ T.supply + Motifs * 8 ≤ a) →
        (a < base ∨ base + (tape).extent ≤ a) → y.mem a = mem a := by
  have ptrRoom : Fits w (T.supply + Motifs * 8) :=
    room.of_le (before.supply.trans (Nat.le_add_right ..))
  obtain ⟨p, alloc, _, ptr, pFrame⟩ := step.supplyOffsets_exec N term mem widthImage before.widths
    ptrRoom room
  have src : step.AbsorbedInputImage N term hidden raw p.mem := by
    intro i
    exact (pFrame _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le before.privateData))).trans
      (privateImage i)
  have supplyBefore : T.supply ≤ base := (Nat.le_add_right ..).trans before.supply
  obtain ⟨a, copy, privateAt, aFrame⟩ := step.absorbedPayload_exec N term hidden p.mem src
    (before.privateData.trans supplyBefore) one room
  have prefixFrame (i : ℕ) (h : i < T.supply) : a.mem i = mem i :=
    (aFrame _ (.inl (h.trans_le supplyBefore))).trans (pFrame i (.inl h))
  have pointerBefore (m : step.geometry.Motif) (e : Supply) :
      step.supplyPointerAddress T.supply m e < base := by
    have mi := (step.motifAt.symm m).isLt
    have ci := (NativeAdmission.supplyOrder.symm e).isLt
    have ends := before.supply
    unfold supplyPointerAddress
    omega
  have inputs : step.RetainedInputs N term T base a.mem := by
    refine ⟨?_, ?_, fun m e => (aFrame _ (.inl (pointerBefore m e))).trans (ptr m e)⟩
    · intro i c
      refine (prefixFrame _ ?_).trans (slots i c)
      have ii := i.isLt
      have cc := c.isLt
      have ends := before.slotRows
      omega
    · intro i
      exact (prefixFrame _ ((Nat.add_lt_add_left i.isLt _).trans_le before.departures)).trans
        (departures i)
  obtain ⟨values, ends⟩ := childImage_of_prefix step N term childRead childData before.childTable
    le_rfl prefixFrame
  have slotBefore : NativePreparedRetainedCopy.Before T Retained Arcs Motifs base := by
    have hslots := before.slotRows
    have hdeps := before.departures
    refine ⟨by omega, by omega, before.childTable.trans supplyBefore, before.supply⟩
  obtain ⟨s, scatter, kept, absorbedFrame, sFrame⟩ := step.retainedPayload_exec N term T bits
    a.mem inputs values (fun e => (ends e).trans supplyBefore) slotBefore bound one countFit room
  obtain ⟨last, write, sameMem⟩ := NativeOrdered.followedBy_exec copy scatter
  obtain ⟨y, run, outputMem⟩ := NativeOrdered.followedBy_exec alloc write
  refine ⟨y, run.mono (by omega), ?_⟩
  rw [outputMem, sameMem]
  refine ⟨?_, kept, ?_, fun i hp hs => (sFrame i hs).trans ((aFrame i hs).trans (pFrame i hp))⟩
  · intro m e
    exact (sFrame _ (.inl (pointerBefore m e))).trans (inputs.supply m e)
  · intro v a e b
    rw [absorbedFrame _ _ e.property.1 b]
    exact privateAt v a e b

end NativePreparedSupplyPayload
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
