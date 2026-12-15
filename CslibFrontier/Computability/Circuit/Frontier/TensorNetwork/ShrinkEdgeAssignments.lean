/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTensorContraction

/-!
# Shared edge assignments in the shrinking input

The outgoing and incoming arguments of every old vertex can be enumerated by
two independent assignments to the original darts. Their wire equalities leave
one shared assignment. The resulting expression uses the same contraction
convention as the physical output of a shrinking step.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open Finset

variable {X T L : Type} {d : ℕ} {G : Geometry X T L d}
    (w : Dart X T L d → ℕ)

/-- Give each vertex the outgoing fields indexed at their source, and the incoming
fields indexed in destination-slot order. -/
def endpointAssignments :
    (((e : Dart X T L d) → BitString (w e)) ×
      ((e : Dart X T L d) → BitString (w (G.move.symm e)))) ≃
      ((u : OldPosition X T L d) → G.OldArgs w u) where
  toFun pair u := (fun i => pair.1 (incidentDart u i), fun i => pair.2 (incidentDart u i))
  invFun x := (srcField x, dstField x)
  left_inv := by rintro ⟨s, t⟩; rfl
  right_inv x := rfl

/-- Enumerate both ends by the same outgoing identifiers, using the actual rotation
to index incoming strings of possibly unequal widths. -/
def pairedAssignments :
    (((e : Dart X T L d) → BitString (w e)) × ((e : Dart X T L d) → BitString (w e))) ≃
      ((u : OldPosition X T L d) → G.OldArgs w u) :=
  ((Equiv.refl _).prodCongr (Equiv.piCongrLeft' (fun e => BitString (w e)) G.move)).trans
    (endpointAssignments w)

/-- The incident values at one vertex on a shared global edge assignment. -/
def edgeArgs (bits : (e : Dart X T L d) → BitString (w e)) (u : OldPosition X T L d) :
    G.OldArgs w u :=
  (fun i => bits (incidentDart u i), fun i => bits (G.move.symm (incidentDart u i)))

variable [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    {K : Type} [CommSemiring K]

/-- The original tensor network sums once over its actual edge strings, including
when widths vary by lane or are zero. -/
theorem oldNetwork_eq_edges (original : (u : OldPosition X T L d) → G.OldArgs w u → K) :
    oldNetwork w original =
      ∑ bits : (e : Dart X T L d) → BitString (w e), ∏ u, original u (edgeArgs w bits u) := by
  classical
  let fields := (e : Dart X T L d) → BitString (w e)
  let : Fintype fields := inferInstanceAs (Fintype ((e : Dart X T L d) → BitString (w e)))
  let assign : fields × fields ≃ ((u : OldPosition X T L d) → G.OldArgs w u) :=
    pairedAssignments (G := G) w
  let weight (x : (u : OldPosition X T L d) → G.OldArgs w u) := ∏ u, original u (x u)
  let ends (x : (u : OldPosition X T L d) → G.OldArgs w u) :=
    (srcField x, (Equiv.piCongrLeft' (fun e => BitString (w e)) G.move).symm (dstField x))
  have inv (q : fields × fields) : ends (assign q) = q := assign.symm_apply_apply q
  unfold oldNetwork
  rw [← assign.sum_comp]
  change (∑ q : fields × fields, weight (assign q) *
    ∏ e, PortRefresh.tie ((ends (assign q)).1 e) ((ends (assign q)).2 e)) = _
  simp_rw [inv, PortRefresh.prod_tie]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  have diagonal : weight (assign (b, b)) = ∏ u, original u (edgeArgs w b u) := rfl
  simpa [mul_ite] using diagonal

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
