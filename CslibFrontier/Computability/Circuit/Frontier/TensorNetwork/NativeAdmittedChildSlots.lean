/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable

/-!
# Constructing slot records from the graph and an admitted shrinking payload

The program starts with the old graph, old widths, public grid shapes and guessed
words. For each represented child of the weighted expansion it verifies the payload,
chooses the layout and materializes every cut and width, preserving the motif identifiers.
The resulting rows lie below the child ranking workspace, so later numbering and
routing passes preserve all five parts of the admission record.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- Registers of graph admission, layout selection and physical slot construction. -/
abbrev Registers (k : ℕ) := NativeOrdered.Registers k + 23 + 53 + 10 + 3 + 78

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- Public addresses and dimensions of one shrinking run. -/
structure Arena where
  motifs : ℕ
  desc : ℕ
  slots : ℕ
  count : ℕ
  rankBase : ℕ
  widths : ℕ
  routes : ℕ

/-- Lay out admission, cuts, ranking, and the consecutive output tapes. -/
@[expose] def arena (n j r out base : ℕ) : Arena :=
  let src := arcCount n j r
  let bundles := bundleCount n j r
  let motifs := bundles * (3 * quarter (2 ^ j))
  let desc := base + 2 * src + bundles + 2 * src + src + src
  let slots := desc + motifs * 4 + motifs * 8 + 16
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let v := nodes * 2 ^ r
  let count := nodes * out * 2 ^ r
  let rankBase := slots + count * 6
  let first := NativeChildDartTable.dartBase rankBase v count
  let second := NativeChildDartTable.dartBase (first + count) v count
  let widths := second + count
  ⟨motifs, desc, slots, count, rankBase, widths, widths + count⟩

/-- All admission and slot records precede the child ranking workspace. -/
theorem descriptors_before_rankBase (n j r out base : ℕ) :
    let a := arena n j r out base
    a.desc + a.motifs * 4 ≤ a.rankBase := by
  dsimp only [arena]
  omega

/-- Ranking takes place above the previously allocated graph. -/
theorem base_before_rankBase (n j r out base : ℕ) :
    base ≤ (arena n j r out base).rankBase := by
  dsimp only [arena]
  omega

/-- Both dart tables lie between the start of ranking and the output routes. -/
theorem rankBase_before_routes (n j r out base : ℕ) :
    (arena n j r out base).rankBase ≤ (arena n j r out base).routes := by
  dsimp only [arena, NativeChildDartTable.dartBase, NativeChildRankProducer.rankBase]
  omega

/-- Shrinking records retained for later reconstruction of the local contraction. -/
structure Rows {K : Type} {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    (a : Arena) (width : step.geometry.Motif → Supply → ℕ)
    (network : A.Network K) (mem : ℕ → ℕ) : Prop where
  cuts : ∀ slot (col : Fin 6), mem (a.slots + (step.slotRow.symm slot).val * 6 + col.val) =
    NativeSlotRecord.fields step width slot col
  motif : ∀ i, mem (a.desc + i.val * 4 + 2) =
    (arcNumber n _ _ (step.motifArc (step.motifAt i))).val
  supply : ∀ i (col : Fin 8), mem (a.desc + a.motifs * 4 + i.val * 8 + col.val) =
    width (step.motifAt i) (supplyOrder col)
  demand : NativeGraphAdmission.DemandImage
    (fun i : Fin (bundleCount n j r * (3 * quarter (2 ^ j))) =>
      (relativeBundleOrder step.geometry).demandAt (step.inputNetwork network).width
        (step.motifAt i))
    a.desc mem
  pieces : NativePieceTable.PieceImage step network a.desc mem

variable {K : Type} {n j r out base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {step : ShrinkVertexStep A B}
    {width : step.geometry.Motif → Supply → ℕ} {network : A.Network K}
    {old newMem : ℕ → ℕ}

/-- Read a cut by its physical index in the slot table. -/
theorem Rows.slot {a : Arena} (rows : Rows step a width network old) :
    ∀ i (col : Fin 6), old (a.slots + Fin.val i * 6 + col.val) =
      NativeSlotRecord.fields step width (step.slotRow i) col := by
  intro i col
  simpa only [Equiv.symm_apply_apply] using rows.cuts (step.slotRow i) col

/-- Writes starting at the ranking workspace leave the admitted rows intact. -/
theorem Rows.of_frame (rows : Rows step (arena n j r out base) width network old)
    (frame : ∀ addr < (arena n j r out base).rankBase, newMem addr = old addr) :
    Rows step (arena n j r out base) width network newMem := by
  set a := arena n j r out base
  have size := step.slotRow_count
  change _ = a.count at size
  have slots : a.slots + a.count * 6 = a.rankBase := rfl
  have supplyEnd : a.desc + a.motifs * 4 + a.motifs * 8 ≤ a.slots := Nat.le_add_right ..
  have descriptor (addr : ℕ) (h : addr < a.desc + a.motifs * 4) : newMem addr = old addr :=
    frame addr (by omega)
  refine ⟨fun s col => ?_, fun k => ?_, fun k col => ?_,
    rows.demand.congr_prefix descriptor, rows.pieces.congr_prefix descriptor⟩
  · have h := (step.slotRow.symm s).isLt.trans_le size.le
    have hc := col.isLt
    exact (frame _ (by omega)).trans (rows.cuts s col)
  · have h : k.val < a.motifs := k.isLt
    exact (frame _ (by omega)).trans (rows.motif k)
  · have h : k.val < a.motifs := k.isLt
    have hc := col.isLt
    exact (frame _ (by omega)).trans (rows.supply k col)

/-- The same rows survive any computation that preserves the completed output tapes. -/
theorem Rows.of_tape_frame (rows : Rows step (arena n j r out base) width network old)
    (frame : let a := arena n j r out base
             ∀ addr < a.routes + a.count, newMem addr = old addr) :
    Rows step (arena n j r out base) width network newMem :=
  rows.of_frame fun k hk =>
    frame k (hk.trans_le ((rankBase_before_routes ..).trans (Nat.le_add_right ..)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
