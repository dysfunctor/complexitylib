/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkRoleSites
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkBundleDemand
public import Mathlib.Data.Finset.Sort

/-!
# The paired demands recover all original shrinking wires

Within each physical bundle, sort its thick wires and its CD occurrences by their
old arc identifiers. The same order is used at both ends of every thick bundle.
For CD, swap the exterior fields if the old arc arrives at its designated thin end.

## Main definitions

* The `BundleOrder` structure indexes thick wires and CD occurrences. Its `abArc` and `cdArc`
  maps identify the original darts. `exterior` extracts their bit strings.

## Main results

* `BundleOrder.prod_arcs` reindexes products over the original wires.
* `BundleOrder.demand_kernel` recovers the matching kernel from the paired demands.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout PortRefresh

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d) [AddGroup T]

/-- Number of thick–thick wires in one physical bundle. -/
abbrev quarter (d : ℕ) := 2 ^ (2 * d + 1) * d / 4

/-- An old wire that is bundled with the thick wires at the same base arc, tag and lane. -/
abbrev Heavy := {e : Dart X T L d // G.thick e = true ∧ G.thick (G.move e) = true}

/-- Bundle key of a thick–thick arc, in original outgoing order. -/
@[expose] def heavyBundle (e : G.Heavy) : Bundle X T L d := (atThickBundle e.val).1

omit [AddGroup T] in
/-- Every physical thick bundle contains exactly one quarter of the consumed lanes. -/
theorem card_heavyBundle (b : Bundle X T L d) :
    Nat.card {e : G.Heavy // G.heavyBundle e = b} = quarter d := by
  unfold heavyBundle
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun e => (atThickBundle e).1 = b))]
  exact card_thickFiber G.base G.color G.proper G.mask G.slots G.tags G.rest b

/-- Ordered physical wires of every bundle. Slots refer to the same original arcs
regardless of widths, exterior values, and choice of layout. -/
structure BundleOrder where
  /-- Common arc order used on A and B. -/
  heavy (b : Bundle X T L d) : Fin (quarter d) ≃ {e : G.Heavy // G.heavyBundle e = b}
  /-- CD arc order used for the balanced pieces. -/
  motif (b : Bundle X T L d) : Fin (3 * quarter d) ≃ {m : G.Motif // G.assignedBundle m = b}

/-- Sort each of the two fibers by its physical arc identifier. -/
@[expose] def bundleOrder [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T]
    [DecidableEq L] [LinearOrder (Dart X T L d)] : G.BundleOrder where
  heavy b := (Fintype.orderIsoFinOfCardEq _ (by
    simpa only [← Nat.card_eq_fintype_card] using G.card_heavyBundle b)).toEquiv
  motif b := (Fintype.orderIsoFinOfCardEq _ (by
    simpa only [← Nat.card_eq_fintype_card] using G.card_assignedBundle b)).toEquiv

private theorem quarter_pos (hd : 0 < d) : 0 < quarter d := by
  have h : 2 ^ 2 ≤ 2 ^ (2 * d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.le_mul_of_pos_right (2 ^ (2 * d + 1)) hd
  unfold quarter
  omega

namespace BundleOrder

variable {G} (O : G.BundleOrder)

/-- Original outgoing dart of a numbered thick–thick wire. -/
@[expose] def abArc (b : Bundle X T L d) (j : Fin (quarter d)) : Dart X T L d :=
  let ⟨arc, _⟩ := O.heavy b j
  arc.val

/-- Original outgoing dart of the CD wire paired to an AB piece. -/
@[expose] def cdArc (b : Bundle X T L d) (i : Fin (3 * quarter d)) : Dart X T L d :=
  let ⟨arc, _⟩ := O.motif b i
  arc.val

/-- Recover the product over all old arcs by traversing the two disjoint bundle lists. -/
theorem prod_arcs [Fintype X] [Fintype T] [Fintype L] {R : Type*} [CommMonoid R]
    (f : Dart X T L d → R) :
    (∏ b, (∏ j, f (O.abArc b j)) * ∏ i, f (O.cdArc b i)) = ∏ e, f e := by
  classical
  let p (e : Dart X T L d) := G.thick e = true ∧ G.thick (G.move e) = true
  let eqv : G.Motif ≃ {e // ¬p e} := Equiv.subtypeEquivRight fun e => by
    dsimp only [p]
    cases G.thick e <;> cases G.thick (G.move e) <;> decide
  rw [Finset.prod_mul_distrib, ← Fintype.prod_subtype_mul_prod_subtype p f]
  congr 1
  · rw [← Fintype.prod_fiberwise G.heavyBundle (fun e => f e.val)]
    exact Finset.prod_congr rfl fun b _ => (O.heavy b).prod_comp (fun e => f e.val.val)
  · rw [← eqv.prod_comp (fun e => f e.val)]
    change _ = ∏ m : G.Motif, f m.val
    rw [← Fintype.prod_fiberwise G.assignedBundle (fun m => f m.val)]
    exact Finset.prod_congr rfl fun b _ => (O.motif b).prod_comp (fun m => f m.val.val)

variable (w : Dart X T L d → ℕ)

/-- Widths of the AB piece and the corresponding entire CD wire. -/
@[expose] def demandWidths (b : Bundle X T L d) (i : Fin (3 * quarter d)) :=
  pairWidth (w ∘ O.abArc b) (w ∘ O.cdArc b) i

/-- Old half-wire fields in outgoing arc order, with incoming values indexed at their
physical destination. C is the thin end even when the old arc points from D to C. -/
@[expose] def exterior (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z)))
    (b : Bundle X T L d) (i : Fin (3 * quarter d)) : TargetFields (O.demandWidths w b i) :=
  let incoming (e : Dart X T L d) : BitString (w e) := G.move.symm_apply_apply e ▸ dst (G.move e)
  let ab := O.abArc b
  let cd := O.cdArc b
  pairFields (w ∘ ab) (w ∘ cd) (by have := quarter_pos b.1.2.pos; omega)
    (fun j => src (ab j)) (fun j => incoming (ab j))
    (fun j => if G.thick (cd j) then incoming (cd j) else src (cd j))
    (fun j => if G.thick (cd j) then src (cd j) else incoming (cd j)) i

/-- Exact old wire tensor on arbitrary physical half-wire fields and widths, including
zero widths. Each paired six-party demand uses the fields of its own old endpoints. -/
theorem demand_kernel [Fintype X] [Fintype T] [Fintype L] {R : Type*} [CommMonoidWithZero R]
    (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z))) :
    (∏ b, ∏ i, demandKernel (R := R) (O.demandWidths w b i) (O.exterior w src dst b i)) =
      ∏ e, tie (src e) (G.move.symm_apply_apply e ▸ dst (G.move e)) := by
  classical
  let incoming (e : Dart X T L d) : BitString (w e) := G.move.symm_apply_apply e ▸ dst (G.move e)
  change _ = ∏ e, tie (src e) (incoming e)
  rw [← O.prod_arcs (fun e => tie (R := R) (src e) (incoming e))]
  apply Finset.prod_congr rfl
  intro b _
  unfold exterior demandWidths
  rw [pair_kernel]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases G.thick (O.cdArc b i) <;> simp [tie, eq_comm, incoming]

end BundleOrder

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
