/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.Topology.Ultralimit
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Equiv

/-!
# Rescalings and ultralimits of complete CAT(0) spaces

Two of the closure properties of the classes of Hadamard spaces in
[OpenAI2026HamiltonianPermanent, Sections 6 and 7] preserve the CAT(0) property:

* the *rescaling* `Cslib.CAT0.Rescaled c Y` of a metric space by `c > 0`, with distance `c d`
  (`Cslib.CAT0.Rescaled.completeCAT0Space`): the CN inequality is homogeneous of degree two;
* the pointed *ultralimit* of complete CAT(0) spaces along a non-principal ultrafilter
  (`Cslib.Ultralimit.completeCAT0Space`): the midpoints of the terms are a midpoint in the limit,
  and the CN inequality passes to the limit.

## Main definitions

* `Cslib.CAT0.Rescaled`: a metric space with distances multiplied by `c > 0`.

## Main results

* `Cslib.CAT0.Rescaled.completeCAT0Space`, `Cslib.Ultralimit.completeCAT0Space`.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*,
  II.3.10][BridsonHaefliger1999]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Sections 6 and
  7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology

namespace Cslib

namespace CAT0

/-! ### Rescaling -/

/-- The space `Y` with distances multiplied by `c` (a metric space for `c > 0`). -/
@[expose] def Rescaled (_c : ℝ) (Y : Type*) : Type _ := Y

namespace Rescaled

variable {c : ℝ} {Y : Type*}

/-- A point of `Y` as a point of the rescaled space. -/
@[expose] def of (y : Y) : Rescaled c Y := y

/-- The point of `Y` underlying a point of the rescaled space. -/
@[expose] def val (y : Rescaled c Y) : Y := y

@[simp] theorem val_of (y : Y) : (of y : Rescaled c Y).val = y := rfl

@[simp] theorem of_val (y : Rescaled c Y) : of y.val = y := rfl

variable [MetricSpace Y] [Fact (0 < c)]

noncomputable instance : MetricSpace (Rescaled c Y) where
  dist x y := c * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp only [dist_comm x.val]
  dist_triangle x y z := by
    have hc : 0 < c := Fact.out
    nlinarith [dist_triangle x.val y.val z.val]
  eq_of_dist_eq_zero {x y} h := by
    have hc : 0 < c := Fact.out
    exact (dist_eq_zero (x := x.val) (y := y.val)).1 ((mul_eq_zero.1 h).resolve_left hc.ne')

theorem dist_of (x y : Y) : dist (of x : Rescaled c Y) (of y) = c * dist x y := rfl

theorem dist_eq (x y : Rescaled c Y) : dist x y = c * dist x.val y.val := rfl

/-- The identity is a uniform equivalence between `Y` and its rescaling. -/
noncomputable def uniformEquiv : Y ≃ᵤ Rescaled c Y :=
  have hc : 0 < c := Fact.out
  { toEquiv := ⟨of, val, fun _ => rfl, fun _ => rfl⟩
    uniformContinuous_toFun :=
      (LipschitzWith.of_dist_le_mul (K := ⟨c, hc.le⟩) fun x y =>
        le_of_eq (dist_of (c := c) x y)).uniformContinuous
    uniformContinuous_invFun :=
      (LipschitzWith.of_dist_le_mul (K := ⟨c⁻¹, (inv_pos.2 hc).le⟩) fun x y => by
        change dist x.val y.val ≤ c⁻¹ * (c * dist x.val y.val)
        rw [inv_mul_cancel_left₀ hc.ne']).uniformContinuous }

instance [CompleteSpace Y] : CompleteSpace (Rescaled c Y) :=
  (uniformEquiv (c := c) (Y := Y)).completeSpace_iff.1 ‹_›

/-- **Rescaling preserves the CAT(0) property.** -/
instance completeCAT0Space [CompleteCAT0Space Y] : CompleteCAT0Space (Rescaled c Y) where
  exists_mid x v := by
    have hc : 0 < c := Fact.out
    refine ⟨of (mid x.val v.val), fun z => ?_⟩
    have h := dist_mid_sq_le x.val v.val z.val
    simp only [dist_eq, val_of]
    nlinarith [sq_nonneg c]

/-- The midpoint in the rescaling is the midpoint in `Y`. -/
theorem mid_of [CompleteCAT0Space Y] (a b : Y) :
    mid (of a : Rescaled c Y) (of b) = of (mid a b) := by
  have hc : 0 < c := Fact.out
  symm
  refine (isPointAt_mid (of a : Rescaled c Y) (of b)).eq_of_dist ?_ ?_
  · rw [dist_of, dist_of, dist_mid_left]; ring
  · rw [dist_of, dist_of, dist_mid_right]; ring

end Rescaled

end CAT0

namespace Ultralimit

open CAT0

variable {ι : Type*} {X : ι → Type*} [∀ k, MetricSpace (X k)] {ω : Ultrafilter ι} {o : ∀ k, X k}

/-- The midpoints of the terms of two bounded sequences. -/
@[expose] noncomputable def midSeq [∀ k, CompleteCAT0Space (X k)] (x v : Seq ω o) : Seq ω o :=
  ⟨fun k => mid (x.val k) (v.val k), by
    obtain ⟨Cx, hx⟩ := x.property
    obtain ⟨Cv, hv⟩ := v.property
    refine ⟨Cx + (Cx + Cv), fun k => ?_⟩
    have h1 := dist_triangle (o k) (x.val k) (mid (x.val k) (v.val k))
    rw [dist_mid_left] at h1
    linarith [dist_triangle_left (x.val k) (v.val k) (o k), hx k, hv k,
      dist_nonneg (x := o k) (y := x.val k), dist_nonneg (x := o k) (y := v.val k)]⟩

private theorem of_completeSpace [∀ k, CompleteCAT0Space (X k)]
    (hc : CompleteSpace (Ultralimit ω o)) :
    CompleteCAT0Space (Ultralimit ω o) where
  toCompleteSpace := hc
  exists_mid x v := by
    obtain ⟨x, rfl⟩ := mk_surjective x
    obtain ⟨v, rfl⟩ := mk_surjective v
    refine ⟨mk (midSeq x v), fun z => ?_⟩
    obtain ⟨z, rfl⟩ := mk_surjective z
    refine le_of_tendsto_of_tendsto' ((tendsto_dist_mk z _).pow 2)
      ((((tendsto_dist_mk z x).pow 2).const_mul _).add (((tendsto_dist_mk z v).pow 2).const_mul _)
        |>.sub (((tendsto_dist_mk x v).pow 2).const_mul _)) fun k => ?_
    exact isPointAt_mid (x.val k) (v.val k) (z.val k)

/-- **Ultralimits of complete CAT(0) spaces** along a non-principal ultrafilter are complete
CAT(0) spaces. -/
theorem completeCAT0Space {X : ℕ → Type*} [∀ k, MetricSpace (X k)] {ω : Ultrafilter ℕ}
    {o : ∀ k, X k} [∀ k, CompleteCAT0Space (X k)] (hω : (ω : Filter ℕ) ≤ atTop) :
    CompleteCAT0Space (Ultralimit ω o) :=
  of_completeSpace (completeSpace hω)

/-- The pointed ultralimit of complete CAT(0) spaces over any ultrafilter is complete CAT(0). -/
theorem completeCAT0Space_of_complete [∀ k, CompleteCAT0Space (X k)] :
    CompleteCAT0Space (Ultralimit ω o) :=
  of_completeSpace completeSpace_of_complete

/-- **The midpoint in an ultralimit** is the ultralimit of the midpoints. -/
theorem mid_mk [∀ k, CompleteCAT0Space (X k)] [CompleteCAT0Space (Ultralimit ω o)]
    (x v : Seq ω o) : mid (mk x) (mk v) = mk (midSeq x v) := by
  symm
  refine (isPointAt_mid (mk x) (mk v)).eq_of_dist ?_ ?_
  · refine tendsto_nhds_unique (tendsto_dist_mk x (midSeq x v)) ?_
    have := (tendsto_dist_mk x v).const_mul (1 / 2)
    refine this.congr fun k => ?_
    change 1 / 2 * dist (x.val k) (v.val k) = dist (x.val k) (mid (x.val k) (v.val k))
    rw [dist_mid_left]; ring
  · refine tendsto_nhds_unique (tendsto_dist_mk (midSeq x v) v) ?_
    have := (tendsto_dist_mk x v).const_mul (1 - 1 / 2)
    refine this.congr fun k => ?_
    change (1 - 1 / 2) * dist (x.val k) (v.val k) = dist (mid (x.val k) (v.val k)) (v.val k)
    rw [dist_mid_right]; ring

end Ultralimit

end Cslib
