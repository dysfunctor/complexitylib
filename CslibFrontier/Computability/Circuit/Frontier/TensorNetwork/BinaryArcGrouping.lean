/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcBundles
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder

/-!
# Fixed-stride lists of directed arcs per physical shrinking bundle

The geometric classification partitions all actual arcs into thick–thick and
CD fibers. Together these give four quarter-bundles at every key. One stable
counting sort can therefore gather the actual arc identifiers in fixed-stride
lists before ordering the two bounded sublists relative to their source lane.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Algorithms.WordRAM WordRAM WordRAM.Realization DataStructure

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Total number of old numbered darts. -/
abbrev arcCount (n j r : ℕ) := n * 2 ^ j * 2 ^ shrinkBits j r
/-- Total number of physical bundle keys. -/
abbrev bundleCount (n j r : ℕ) := n * 2 ^ j * 2 ^ tagBits (2 ^ j) * 2 ^ r

/-- Source-relative comparison key from the two integers stored by the native bundle sorter. -/
def relativeTicket (j r arc bundle : ℕ) : ℕ :=
  let c := 2 * 2 ^ j + 1
  let k := tagBits (2 ^ j)
  let width := 2 ^ shrinkBits j r
  let word := arc % width
  relativeWord j r (arc / width) (window word 0 c) (window word c j)
    (window word (c + j) k) (window word (c + j + k) r) (bundle % 2 ^ r)

/-- The stored bundle key and original arc ordinal suffice to compare physical wires. -/
theorem relativeTicket_eq (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j)) (a : Fin n × Fin (2 ^ j)) (x : BitString (shrinkBits j r)) :
    relativeTicket j r (arcNumber _ _ _ (a, x)) (bundleNumber n j r b) =
      relativeArcNumber n j r (bundleLane b) (a, readShrinkLane j r x) := by
  obtain ⟨edge, tag, lane⟩ := b
  have arc : (arcNumber _ _ _ (a, x)).val =
      (BitString.equivFin _ x).val + 2 ^ shrinkBits j r * (finProdFinEquiv a).val := rfl
  have bundle : (bundleNumber n j r (edge, tag, lane)).val % 2 ^ r =
      (BitString.equivFin _ lane).val := by
    change ((BitString.equivFin _ lane).val + 2 ^ r * _) % 2 ^ r = _
    simp [Nat.mod_eq_of_lt (BitString.equivFin _ lane).isLt]
  obtain ⟨_, slot, t, rest⟩ := bundle_coordinates x 0
  have h := relativeArcNumber_word lane a (readShrinkLane j r x).1
    (readShrinkLane j r x).2.1 (readShrinkLane j r x).2.2.1 (readShrinkLane j r x).2.2.2
  simp only [bundleLane]
  rw [h, relativeTicket, arc, bundle]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (BitString.equivFin _ x).isLt,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (BitString.equivFin _ x).isLt,
    Nat.zero_add]
  rw [← slot, ← t, ← rest, ← mask_window]
  rfl

/-- Each old arc occurs in exactly one class. -/
def splitClass :
    step.geometry.Heavy ⊕ step.geometry.Motif ≃ Fin (n * 2 ^ j * 2 ^ shrinkBits j r) :=
  let G := step.geometry
  let part (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :=
    G.thick e = true ∧ G.thick (G.move e) = true
  let rest := Equiv.subtypeEquivRight (p := fun e => G.thick e = false ∨ G.thick (G.move e) = false)
    (q := fun e => ¬part e) (fun e => by
      unfold part
      cases G.thick e <;> cases G.thick (G.move e) <;> decide)
  let unsplit := (Equiv.refl _).prodCongr (readShrinkLane j r).symm
  (((Equiv.refl _).sumCongr rest).trans (Equiv.sumCompl part)).trans
    (unsplit.trans (arcNumber _ _ _))

/-- The common bundle key of the two classes. -/
def arcGroup (i : Fin (n * 2 ^ j * 2 ^ shrinkBits j r)) :
    Fin (n * 2 ^ j * 2 ^ tagBits (2 ^ j) * 2 ^ r) :=
  bundleNumber _ _ _ (Sum.elim step.geometry.heavyBundle step.geometry.assignedBundle
    (step.splitClass.symm i))

private theorem group_inl (a : step.geometry.Heavy) :
    step.arcGroup (step.splitClass (.inl a)) =
      bundleNumber _ _ _ (step.geometry.heavyBundle a) := by
  simp only [arcGroup, Equiv.symm_apply_apply, Sum.elim_inl]

private theorem group_inr (a : step.geometry.Motif) :
    step.arcGroup (step.splitClass (.inr a)) =
      bundleNumber _ _ _ (step.geometry.assignedBundle a) := by
  simp only [arcGroup, Equiv.symm_apply_apply, Sum.elim_inr]

/-- The physical word query gives the actual sorting key for every input arc. -/
theorem arcRecord_group (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r)) :
    (step.arcRecord a b).2 = (step.arcGroup (arcNumber n _ _ (a, b))).val := by
  let G := step.geometry
  let e := splitDart a b
  obtain ⟨heavy, motif⟩ := step.arcRecord_spec a b
  by_cases h : G.thick e = true ∧ G.thick (G.move e) = true
  · let arc : G.Heavy := ⟨e, h⟩
    have raw : step.splitClass (.inl arc) = arcNumber n _ _ (a, b) := by
      change arcNumber _ _ _ (a, (readShrinkLane j r).symm (readShrinkLane j r b)) = _
      rw [Equiv.symm_apply_apply]
    rw [← raw, step.group_inl]
    exact congrArg Prod.snd (heavy h)
  · have hm : G.thick e = false ∨ G.thick (G.move e) = false := by
      cases hs : G.thick e <;> cases hd : G.thick (G.move e) <;> simp_all
    let arc : G.Motif := ⟨e, hm⟩
    have raw : step.splitClass (.inr arc) = arcNumber n _ _ (a, b) := by
      change arcNumber _ _ _ (a, (readShrinkLane j r).symm (readShrinkLane j r b)) = _
      rw [Equiv.symm_apply_apply]
    rw [← raw, step.group_inr]
    exact congrArg Prod.snd (motif hm)

/-- Exactly one thick–thick quarter and three CD quarters are emitted at each key. -/
theorem card_arcGroup (v : Fin (n * 2 ^ j * 2 ^ tagBits (2 ^ j) * 2 ^ r)) :
    Nat.card {i // step.arcGroup i = v} = 4 * quarter (2 ^ j) := by
  let b := (bundleNumber n j r).symm v
  let group : step.geometry.Heavy ⊕ step.geometry.Motif → _ :=
    Sum.elim step.geometry.heavyBundle step.geometry.assignedBundle
  let fiber : {i // step.arcGroup i = v} ≃ {e // group e = b} :=
    Equiv.subtypeEquiv step.splitClass.symm (fun _ => (bundleNumber n j r).eq_symm_apply.symm)
  rw [Nat.card_congr fiber, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  change Nat.card {a // step.geometry.heavyBundle a = b} +
      Nat.card {a // step.geometry.assignedBundle a = b} = _
  rw [step.geometry.card_heavyBundle, step.geometry.card_assignedBundle]
  change quarter (2 ^ j) + 3 * quarter (2 ^ j) = 4 * quarter (2 ^ j)
  omega

/-- Gather all actual arc numbers at their physical bundle in a single stable sort. -/
theorem sortArcGroups {w base : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (input : HoldsRecords 2 base (PlacementTable.rows step.arcGroup) s.mem)
    (allocated : base + 2 * arcCount n j r ≤ s.frontier)
    (fits : Fits w (s.frontier + bundleCount n j r + 2 * arcCount n j r)) :
    let arcs := arcCount n j r
    let bundles := bundleCount n j r
    let size := 4 * quarter (2 ^ j)
    Memory.FramedTriple w s (countingSortProg ⟨bundles, arcs, 2, 0, base⟩)
      (10 * arcs + 3 * bundles + 2) ∅ fun table t =>
        table.base = s.frontier + bundles ∧ table.Allocated t ∧
        t.frontier = s.frontier + bundles + 2 * arcs ∧ Memory.WellFormed w t ∧
        ∀ (v : Fin bundles) (k : Fin size),
          t.mem (table.base + 2 * (v.val * size + k.val) + 1) =
            (PlacementTable.sourceAt step.arcGroup step.card_arcGroup v k).val.val :=
  PlacementTable.sort_spec step.arcGroup hwf step.card_arcGroup input allocated fits

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
