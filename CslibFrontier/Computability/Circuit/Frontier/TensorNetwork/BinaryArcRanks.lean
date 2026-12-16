/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcGrouping

/-!
# Ranks of physical arcs in the selected bundle order

The native bundle list has bounded length at fixed degree. Compare its entries
by thickness class and then by source-relative identifier. Counting earlier
keys gives the thick or CD index used by the actual weighted term.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry PlacementTable

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Q" => quarter (2 ^ j)
local notation "Bundles" => Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)

/-- Concatenating the increasing heavy and motif enumerations gives every arc at this key. -/
def orderedBundle (b : Bundles) :
    Fin (Q + 3 * Q) ≃ {u // step.arcGroup u = bundleNumber n j r b} :=
  let O := relativeBundleOrder step.geometry
  let group := Sum.elim step.geometry.heavyBundle step.geometry.assignedBundle
  let fiber : {u // step.arcGroup u = bundleNumber n j r b} ≃ {e // group e = b} :=
    Equiv.subtypeEquiv step.splitClass.symm (fun _ => (bundleNumber n j r).injective.eq_iff)
  finSumFinEquiv.symm.trans (((O.heavy b).sumCongr (O.motif b)).trans
    (Equiv.subtypeSum.symm.trans fiber.symm))

/-- Both parts of the numbered bundle use the same physical dart enumeration. -/
theorem orderedBundle_val (b : Bundles) (x : Fin Q ⊕ Fin (3 * Q)) :
    (step.orderedBundle b (finSumFinEquiv x)).val =
      step.splitClass (x.map (fun i => ((relativeBundleOrder step.geometry).heavy b i).val)
        (fun i => ((relativeBundleOrder step.geometry).motif b i).val)) := by
  rw [orderedBundle, Equiv.trans_apply, Equiv.symm_apply_apply]
  generalize relativeBundleOrder step.geometry = order
  cases x <;> rfl

/-- First key range for heavy wires and second key range for CD occurrences. -/
def comparisonWord (arcs : ℕ) (heavy : Bool) (relative : ℕ) :=
  if heavy then relative else arcs + relative

/-- Actual comparison of two stored words and the class read from the endpoint colors. -/
def recordComparison (bundle : Fin (bundleCount n j r)) (u : Fin (arcCount n j r)) :=
  let (a, lane) := (arcNumber n _ _).symm u
  comparisonWord (arcCount n j r) (step.arcRecord a lane).1 (relativeTicket j r u bundle)

private theorem comparison_heavy (b : Bundles) (e : step.geometry.Heavy) :
    step.recordComparison (bundleNumber n j r b) (step.splitClass (.inl e)) =
      (relativeArcNumber n j r (bundleLane b) e.val).val := by
  obtain ⟨⟨a, coords⟩, he⟩ := e
  let lane := (readShrinkLane j r).symm coords
  have back : readShrinkLane j r lane = coords := (readShrinkLane j r).apply_symm_apply _
  have heavy : step.geometry.thick (splitDart a lane) = true ∧
      step.geometry.thick (step.geometry.move (splitDart a lane)) = true := by
    simpa only [splitDart, back] using he
  have hs := congrArg Prod.fst ((step.arcRecord_spec a lane).1 heavy)
  change step.recordComparison _ (arcNumber n _ _ (a, lane)) = _
  simp only [recordComparison, Equiv.symm_apply_apply, hs, comparisonWord, ↓reduceIte]
  rw [relativeTicket_eq, back]

private theorem comparison_motif (b : Bundles) (e : step.geometry.Motif) :
    step.recordComparison (bundleNumber n j r b) (step.splitClass (.inr e)) =
      arcCount n j r + (relativeArcNumber n j r (bundleLane b) e.val).val := by
  obtain ⟨⟨a, coords⟩, he⟩ := e
  let lane := (readShrinkLane j r).symm coords
  have back : readShrinkLane j r lane = coords := (readShrinkLane j r).apply_symm_apply _
  have motif : step.geometry.thick (splitDart a lane) = false ∨
      step.geometry.thick (step.geometry.move (splitDart a lane)) = false := by
    simpa only [splitDart, back] using he
  have hs := congrArg Prod.fst ((step.arcRecord_spec a lane).2 motif)
  change step.recordComparison _ (arcNumber n _ _ (a, lane)) = _
  simp only [recordComparison, Equiv.symm_apply_apply, hs, comparisonWord, Bool.false_eq_true,
    ↓reduceIte]
  rw [relativeTicket_eq, back]

private theorem comparison_left (b : Bundles) (i : Fin Q) :
    step.recordComparison (bundleNumber n j r b)
      ((step.orderedBundle b (finSumFinEquiv (.inl i))).val) =
      (heavyKey step.geometry b ((relativeBundleOrder step.geometry).heavy b i)).val := by
  rw [step.orderedBundle_val, Sum.map_inl, step.comparison_heavy]
  rfl

private theorem comparison_right (b : Bundles) (i : Fin (3 * Q)) :
    step.recordComparison (bundleNumber n j r b)
      ((step.orderedBundle b (finSumFinEquiv (.inr i))).val) =
      arcCount n j r +
        (motifKey step.geometry b ((relativeBundleOrder step.geometry).motif b i)).val := by
  rw [step.orderedBundle_val, Sum.map_inr, step.comparison_motif]
  rfl

/-- The selected weighted order is strictly increasing in the keys computed from the tables. -/
theorem orderedBundle_strict (b : Bundles) :
    StrictMono (fun i => step.recordComparison (bundleNumber n j r b)
      ((step.orderedBundle b i).val)) := by
  intro i h before
  change step.recordComparison _ _ < step.recordComparison _ _
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
  · obtain ⟨h | h, rfl⟩ := finSumFinEquiv.surjective h
    · rw [step.comparison_left b i, step.comparison_left b h]
      exact (relativeHeavy_strict step.geometry b) (a := i) (b := h) before
    · rw [step.comparison_left b i, step.comparison_right b h]
      exact Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)
  · obtain ⟨h | h, rfl⟩ := finSumFinEquiv.surjective h
    · change Q + i.val < h.val at before
      omega
    · rw [step.comparison_right b i, step.comparison_right b h]
      change Q + i.val < Q + h.val at before
      exact Nat.add_lt_add_left ((relativeMotif_strict step.geometry b) (a := i) (b := h)
        (Nat.lt_of_add_lt_add_left before)) _

/-- Counting smaller keys across the entire native slice recovers the physical offset. -/
theorem card_smaller_in_slice (b : Bundles) (i : Fin (Q + 3 * Q)) :
    let v := bundleNumber n j r b
    let item := sourceAt step.arcGroup step.card_arcGroup v
    let key := step.recordComparison v
    Nat.card {h : Fin (4 * Q) // key (item h).val < key ((step.orderedBundle b i).val)} =
      i.val := by
  intro v item key
  let order := step.orderedBundle b
  let toSorted := item.trans order.symm
  let e : {h : Fin (4 * Q) // key (item h).val < key (order i).val} ≃
      {t : Fin (Q + 3 * Q) // t.val < i.val} := Equiv.subtypeEquiv toSorted (fun h => by
    change key (item h).val < key (order i).val ↔ order.symm (item h) < i
    rw [← (step.orderedBundle_strict b).lt_iff_lt]
    change key (item h).val < key (order i).val ↔ key (order (order.symm (item h))).val < _
    rw [order.apply_symm_apply])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin_lt_of_le i.isLt.le]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
