/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Angle
public import CslibFrontier.Foundations.Geometry.CAT0.Ultralimit
public import CslibFrontier.Foundations.Geometry.CAT0.Convexity
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Tangent cones of complete CAT(0) spaces

The tangent cone of a complete CAT(0) space `Y` at `o`, realized as in
[OpenAI2026HamiltonianPermanent, Section 7.4] inside the pointed ultralimit `Blow o` of the
rescalings of `Y` by `k + 1` at `o` along a non-principal ultrafilter. A direction `y` and a length
`α ≥ 0` give the point `pt o y α`, the ultralimit of the rays at distance `α / (k + 1)` towards `y`.
By the angle limits of `Cslib.CAT0.tendsto_cosRay`, these points obey the law of cosines of the
Alexandrov angle (`Cslib.CAT0.Tangent.dist_pt_sq`).

The *logarithm* `log o y = pt o y |o y|` keeps the distance to `o` as the norm
(`Cslib.CAT0.Tangent.dist_tip_log`) and does not increase distances
(`Cslib.CAT0.Tangent.dist_log_le`), by the convexity of the distance at a common point.

## Main definitions

* `Cslib.CAT0.Tangent.Blow`: the blow-up of `Y` at `o`.
* `Cslib.CAT0.Tangent.pt`: the point of a direction and a length.
* `Cslib.CAT0.Tangent.log`: the logarithm map.
* `Cslib.CAT0.Tangent.tangentCone`: the cone and its logarithm.

## Main results

* `Cslib.CAT0.sum_mul_cos₀_le_of_isBarycenter`: the first-variation angle inequality at a
  barycenter.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, II.3.18 and
  II.3.19][BridsonHaefliger1999]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology Set

namespace Cslib

namespace CAT0

namespace Tangent

scoped instance fact_succ (k : ℕ) : Fact (0 < (k : ℝ) + 1) := ⟨by positivity⟩

/-- The non-principal ultrafilter of the blow-ups. -/
noncomputable abbrev ω : Ultrafilter ℕ := hyperfilter ℕ

universe u

variable {Y : Type u} [MetricSpace Y] [CompleteCAT0Space Y]

/-- The rescaling of `Y` by `k + 1`. -/
abbrev Scaled (Y : Type u) (k : ℕ) : Type u := Rescaled ((k : ℝ) + 1) Y

/-- The *blow-up* of `Y` at `o`: the pointed ultralimit of the rescalings of `Y` by `k + 1`. -/
abbrev Blow (o : Y) : Type u := Ultralimit (X := Scaled Y) ω fun _ => Rescaled.of o

/-- The tip of the blow-up. -/
noncomputable abbrev tip (o : Y) : Blow o := Ultralimit.base ω fun _ => Rescaled.of o

theorem completeCAT0Space_blow (o : Y) : CompleteCAT0Space (Blow o) :=
  Ultralimit.completeCAT0Space Nat.hyperfilter_le_atTop

/-- The sequence of the rays at distance `α / (k + 1)` towards `y` is bounded in the blow-up. -/
private theorem pt_bound (o y : Y) (α : ℝ) :
    ∃ C, ∀ k, dist ((fun _ => Rescaled.of o : ∀ k, Scaled Y k) k)
      (Rescaled.of (ray o y (max α 0 / ((k : ℝ) + 1)))) ≤ C := by
  refine ⟨max α 0, fun k => ?_⟩
  rw [Rescaled.dist_of]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := dist_ray_le o y (div_nonneg (le_max_right α 0) hk.le)
  calc ((k : ℝ) + 1) * dist o (ray o y (max α 0 / ((k : ℝ) + 1)))
      ≤ ((k : ℝ) + 1) * (max α 0 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left h hk.le
    _ = max α 0 := mul_div_cancel₀ _ hk.ne'

/-- The point of the blow-up of direction `y` and length `α`. -/
noncomputable def pt (o y : Y) (α : ℝ) : Blow o :=
  Ultralimit.mk ⟨fun k => Rescaled.of (ray o y (max α 0 / ((k : ℝ) + 1))), pt_bound o y α⟩

open Classical in
/-- The norm of `pt o y α`: `α`, or `0` in the direction of `o`. -/
@[expose] noncomputable def nr (o y : Y) (α : ℝ) : ℝ := if y = o then 0 else α

theorem pt_eq_tip (o y : Y) {α : ℝ} (h : y = o ∨ α ≤ 0) : pt o y α = tip o := by
  unfold pt tip Ultralimit.base
  congr 1
  refine Subtype.ext (funext fun k => ?_)
  change Rescaled.of (ray o y (max α 0 / ((k : ℝ) + 1))) = Rescaled.of o
  rcases h with rfl | h
  · rw [ray_self]
  · rw [max_eq_right h, zero_div, ray_zero]

private theorem tendsto_div_succ {α : ℝ} (hα : 0 < α) :
    Tendsto (fun k : ℕ => α / ((k : ℝ) + 1)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun k => div_pos hα (by positivity))
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul α
  simp only [mul_zero] at h
  refine h.congr fun k => ?_
  ring

/-- Eventually, `α / (k + 1)` is at most `r > 0`. -/
private theorem eventually_div_succ_le {α r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, max α 0 / ((k : ℝ) + 1) ≤ r := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (max α 0)
  simp only [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hr)] with k hk
  rw [mul_one_div] at hk
  exact hk.le

/-- **The norm in the blow-up**: `pt o y α` is at distance `α` from the tip, or `0` in the
direction of `o`. -/
theorem dist_tip_pt (o y : Y) {α : ℝ} (hα : 0 ≤ α) : dist (tip o) (pt o y α) = nr o y α := by
  by_cases hy : y = o
  · rw [pt_eq_tip o y (Or.inl hy), dist_self, nr, ite_eq_left hy]
  rw [nr, ite_eq_right hy]
  have hdy : 0 < dist o y := dist_pos.2 (Ne.symm hy)
  unfold pt tip Ultralimit.base
  refine tendsto_nhds_unique (Ultralimit.tendsto_dist_mk _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_div_succ_le (α := α) hdy)] with k hk
  change α = ((k : ℝ) + 1) * dist o (ray o y (max α 0 / ((k : ℝ) + 1)))
  rw [max_eq_left hα] at hk ⊢
  rw [dist_ray o y (div_nonneg hα (by positivity)) hk, mul_div_cancel₀ _ (by positivity)]

/-- **The law of cosines in the blow-up**, in the generic case. -/
private theorem tendsto_dist_ray {o y z : Y} (hy : y ≠ o) (hz : z ≠ o) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * dist (ray o y (α / ((k : ℝ) + 1)))
      (ray o z (β / ((k : ℝ) + 1)))) atTop
      (𝓝 (√(α ^ 2 + β ^ 2 - 2 * α * β * cos₀ o y z))) := by
  have hdy : 0 < dist o y := dist_pos.2 (Ne.symm hy)
  have hdz : 0 < dist o z := dist_pos.2 (Ne.symm hz)
  have hcos := tendsto_cosRay hy hz (tendsto_div_succ hα) (tendsto_div_succ hβ)
  have hsq : Tendsto (fun k : ℕ => (((k : ℝ) + 1) * dist (ray o y (α / ((k : ℝ) + 1)))
      (ray o z (β / ((k : ℝ) + 1)))) ^ 2) atTop
      (𝓝 (α ^ 2 + β ^ 2 - 2 * α * β * cos₀ o y z)) := by
    refine (((tendsto_const_nhds (x := α ^ 2 + β ^ 2)).sub
      (hcos.const_mul (2 * α * β)))).congr' ?_
    have hy' := eventually_div_succ_le (α := α) hdy
    have hz' := eventually_div_succ_le (α := β) hdz
    filter_upwards [hy', hz'] with k hky hkz
    rw [max_eq_left hα.le] at hky
    rw [max_eq_left hβ.le] at hkz
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [mul_pow, dist_ray_ray_sq o y z (div_pos hα hk) hky (div_pos hβ hk) hkz]
    field_simp
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsq
  refine hsqrt.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_sq (by positivity)]

private theorem cos₀_bound {o y z : Y} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ α ^ 2 + β ^ 2 - 2 * α * β * cos₀ o y z := by
  have h := cos₀_le_one o y z
  nlinarith [mul_nonneg hα hβ, sq_nonneg (α - β)]

/-- **The law of cosines in the blow-up**: the squared distance of `pt o y α` and `pt o z β` is
`|a|² + |b|² - 2 |a| |b| cos∠(y, z)` for their norms `|a|, |b|`. -/
theorem dist_pt_sq (o y z : Y) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    dist (pt o y α) (pt o z β) ^ 2 =
      nr o y α ^ 2 + nr o z β ^ 2 - 2 * nr o y α * nr o z β * cos₀ o y z := by
  by_cases hya : y = o ∨ α ≤ 0
  · have hn : nr o y α = 0 := by
      rcases hya with h | h
      · rw [nr, ite_eq_left h]
      · unfold nr; split_ifs <;> linarith
    rw [pt_eq_tip o y hya, dist_tip_pt o z hβ, hn]
    ring
  by_cases hzb : z = o ∨ β ≤ 0
  · have hn : nr o z β = 0 := by
      rcases hzb with h | h
      · rw [nr, ite_eq_left h]
      · unfold nr; split_ifs <;> linarith
    rw [pt_eq_tip o z hzb, dist_comm, dist_tip_pt o y hα, hn]
    ring
  push Not at hya hzb
  rw [nr, ite_eq_right hya.1, nr, ite_eq_right hzb.1]
  have hlim := tendsto_dist_ray hya.1 hzb.1 hya.2 hzb.2
  have hdist : dist (pt o y α) (pt o z β) = √(α ^ 2 + β ^ 2 - 2 * α * β * cos₀ o y z) := by
    unfold pt
    refine tendsto_nhds_unique (Ultralimit.tendsto_dist_mk _ _)
      ((hlim.mono_left Nat.hyperfilter_le_atTop).congr fun k => ?_)
    change ((k : ℝ) + 1) * dist (ray o y (α / ((k : ℝ) + 1))) (ray o z (β / ((k : ℝ) + 1))) =
      ((k : ℝ) + 1) * dist (ray o y (max α 0 / ((k : ℝ) + 1)))
        (ray o z (max β 0 / ((k : ℝ) + 1)))
    rw [max_eq_left hya.2.le, max_eq_left hzb.2.le]
  rw [hdist, Real.sq_sqrt (cos₀_bound hya.2.le hzb.2.le)]

/-! ### The logarithm -/

/-- The *logarithm* of `y` at `o`: the point of direction `y` and length `|o y|`. -/
@[expose] noncomputable def log (o y : Y) : Blow o := pt o y (dist o y)

omit [CompleteCAT0Space Y] in
private theorem nr_dist (o y : Y) : nr o y (dist o y) = dist o y := by
  unfold nr
  split_ifs with h
  · rw [h, dist_self]
  · rfl

/-- **The logarithm keeps the distance to `o`.** -/
theorem dist_tip_log (o y : Y) : dist (tip o) (log o y) = dist o y := by
  rw [log, dist_tip_pt o y dist_nonneg, nr_dist]

/-- **The logarithm does not increase distances**, by convexity of the distance at `o`. -/
theorem dist_log_le (o y y' : Y) : dist (log o y) (log o y') ≤ dist y y' := by
  unfold log pt
  refine le_of_tendsto (Ultralimit.tendsto_dist_mk _ _) (Eventually.of_forall fun k => ?_)
  change ((k : ℝ) + 1) * dist (ray o y (max (dist o y) 0 / ((k : ℝ) + 1)))
    (ray o y' (max (dist o y') 0 / ((k : ℝ) + 1))) ≤ dist y y'
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  rw [max_eq_left dist_nonneg, max_eq_left dist_nonneg, ray_div o y hk, ray_div o y' hk]
  have h := dist_geod_geod_le o y y' (t := 1 / ((k : ℝ) + 1)) (by positivity)
    ((div_le_one (by positivity)).2 hk)
  calc ((k : ℝ) + 1) * dist (geod o y (1 / ((k : ℝ) + 1))) (geod o y' (1 / ((k : ℝ) + 1)))
      ≤ ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) * dist y y') :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = dist y y' := by field_simp

/-! ### The cone -/

/-- The points of the blow-up given by a direction and a length. -/
@[expose] def cone (o : Y) : Set (Blow o) := {w | ∃ y α, 0 ≤ α ∧ w = pt o y α}

/-- The *tangent cone* at `o`: the closure of the points of directions and lengths in the
blow-up. -/
abbrev Space (o : Y) : Type u := closure (cone o)

private theorem pt_mem_cone (o y : Y) {α : ℝ} (hα : 0 ≤ α) : pt o y α ∈ cone o := ⟨y, α, hα, rfl⟩

private theorem tip_mem_cone (o : Y) : tip o ∈ cone o := by
  rw [← pt_eq_tip o o (Or.inl rfl) (α := 0)]
  exact pt_mem_cone o o le_rfl

omit [MetricSpace Y] [CompleteCAT0Space Y] in
private theorem nr_nonneg (o y : Y) {α : ℝ} (hα : 0 ≤ α) : 0 ≤ nr o y α := by
  unfold nr; split_ifs <;> linarith

omit [MetricSpace Y] [CompleteCAT0Space Y] in
private theorem nr_mul (o y : Y) {τ α : ℝ} : nr o y (τ * α) = τ * nr o y α := by
  unfold nr; split_ifs <;> ring

/-- **Dilations of the cone are homotheties**: `|pt y (τ α), pt z (τ β)| = τ |pt y α, pt z β|`. -/
private theorem dist_pt_mul (o y z : Y) {τ α β : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    dist (pt o y (τ * α)) (pt o z (τ * β)) = τ * dist (pt o y α) (pt o z β) := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hτ dist_nonneg) two_ne_zero).1 ?_
  rw [dist_pt_sq o y z (mul_nonneg hτ hα) (mul_nonneg hτ hβ), mul_pow,
    dist_pt_sq o y z hα hβ, nr_mul, nr_mul]
  ring

/-- A chosen direction of a point of the cone. -/
private noncomputable def dirOf {o : Y} (w : cone o) : Y := w.property.choose

/-- A chosen length of a point of the cone. -/
private noncomputable def lenOf {o : Y} (w : cone o) : ℝ := w.property.choose_spec.choose

private theorem lenOf_nonneg {o : Y} (w : cone o) : 0 ≤ lenOf w :=
  w.property.choose_spec.choose_spec.1

private theorem eq_pt_of {o : Y} (w : cone o) : (w : Blow o) = pt o (dirOf w) (lenOf w) :=
  w.property.choose_spec.choose_spec.2

/-- The dilation of a point of the cone by `τ ≥ 0` (by `0` for `τ < 0`). -/
private noncomputable def dilCone {o : Y} (τ : ℝ) (w : cone o) : Space o :=
  ⟨pt o (dirOf w) (max τ 0 * lenOf w),
    subset_closure (pt_mem_cone o _ (mul_nonneg (le_max_right τ 0) (lenOf_nonneg w)))⟩

private theorem dist_dilCone {o : Y} (τ : ℝ) (w w' : cone o) :
    dist (dilCone τ w) (dilCone τ w') = max τ 0 * dist w w' := by
  rw [Subtype.dist_eq, Subtype.dist_eq, eq_pt_of w, eq_pt_of w']
  exact dist_pt_mul o _ _ (le_max_right τ 0) (lenOf_nonneg w) (lenOf_nonneg w')

private theorem uniformContinuous_dilCone {o : Y} (τ : ℝ) :
    UniformContinuous (dilCone (o := o) τ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨max τ 0, le_max_right τ 0⟩) fun w w' =>
    (dist_dilCone τ w w').le).uniformContinuous

/-- The points of the cone in the tangent cone. -/
private noncomputable abbrev incl (o : Y) : cone o → Space o := inclusion subset_closure

private theorem isUniformInducing_incl (o : Y) : IsUniformInducing (incl o) :=
  (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing

private theorem denseRange_incl (o : Y) : DenseRange (incl o) :=
  (denseRange_inclusion_iff subset_closure).2 subset_rfl

instance completeSpace_space (o : Y) : CompleteSpace (Space o) :=
  haveI := completeCAT0Space_blow o
  isClosed_closure.completeSpace_coe

/-- The dilation of the tangent cone, extended from the cone by continuity. -/
private noncomputable def dilate {o : Y} (τ : ℝ) : Space o → Space o :=
  ((isUniformInducing_incl o).isDenseInducing (denseRange_incl o)).extend (dilCone τ)

private theorem dilate_incl {o : Y} (τ : ℝ) (w : cone o) : dilate τ (incl o w) = dilCone τ w :=
  uniformly_extend_of_ind (isUniformInducing_incl o) (denseRange_incl o)
    (uniformContinuous_dilCone τ) w

private theorem continuous_dilate {o : Y} (τ : ℝ) : Continuous (dilate (o := o) τ) :=
  (uniformContinuous_uniformly_extend (isUniformInducing_incl o) (denseRange_incl o)
    (uniformContinuous_dilCone τ)).continuous

/-- The tip of the tangent cone. -/
private noncomputable def tipS (o : Y) : Space o := ⟨tip o, subset_closure (tip_mem_cone o)⟩

private theorem continuous_pairing (o : Y) :
    Continuous fun q : Space o × Space o => pairing (tipS o) q.1 q.2 := by
  unfold pairing
  fun_prop

/-- **The cone law** on the tangent cone. -/
private theorem dist_dilate_sq (o : Y) {τ : ℝ} (hτ : 0 ≤ τ) (x z : Space o) :
    dist x (dilate τ z) ^ 2 =
      dist (tipS o) x ^ 2 - 2 * τ * pairing (tipS o) x z + τ ^ 2 * dist (tipS o) z ^ 2 := by
  refine (denseRange_incl o).induction_on₂ (p := fun x z => dist x (dilate τ z) ^ 2 =
      dist (tipS o) x ^ 2 - 2 * τ * pairing (tipS o) x z + τ ^ 2 * dist (tipS o) z ^ 2)
    (isClosed_eq (by
      have := continuous_dilate (o := o) τ
      fun_prop) (by
      have := continuous_pairing o
      fun_prop)) (fun w w' => ?_) x z
  simp only [dilate_incl]
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, pairing, Subtype.dist_eq,
    Subtype.dist_eq, Subtype.dist_eq]
  change dist (w : Blow o) (pt o (dirOf w') (max τ 0 * lenOf w')) ^ 2 =
    dist (tip o) w ^ 2 - 2 * τ * ((dist (tip o) w ^ 2 + dist (tip o) w' ^ 2 -
      dist (w : Blow o) w' ^ 2) / 2) + τ ^ 2 * dist (tip o) w' ^ 2
  rw [max_eq_left hτ, eq_pt_of w, eq_pt_of w', dist_pt_sq o _ _ (lenOf_nonneg w)
    (mul_nonneg hτ (lenOf_nonneg w')), dist_tip_pt o _ (lenOf_nonneg w),
    dist_tip_pt o _ (lenOf_nonneg w'), dist_pt_sq o _ _ (lenOf_nonneg w) (lenOf_nonneg w'),
    nr_mul]
  ring

/-- The tangent cone as a Euclidean cone. -/
noncomputable def euclideanCone (o : Y) : EuclideanCone (Space o) where
  tip := tipS o
  dilate := dilate
  dist_dilate_sq _ hτ x z := dist_dilate_sq o hτ x z

/-- The logarithm into the tangent cone. -/
noncomputable def logS (o y : Y) : Space o :=
  ⟨log o y, subset_closure (pt_mem_cone o y dist_nonneg)⟩

theorem dist_tipS_logS (o y : Y) : dist (euclideanCone o).tip (logS o y) = dist o y :=
  dist_tip_log o y

theorem dist_logS_le (o y y' : Y) : dist (logS o y) (logS o y') ≤ dist y y' :=
  dist_log_le o y y'

/-! ### Centered logarithms -/

/-- The pairing at `o` of a ray and a point through their comparison cosine. -/
private theorem pairing_ray_eq (o y z : Y) {t : ℝ} (ht : 0 < t) :
    pairing o (ray o y t) z = t * dist o z * cosRay o y z t (dist o z) := by
  rcases (dist_nonneg (x := o) (y := z)).lt_or_eq with hpos | h0
  · rw [cosRay, ray_dist]
    field_simp
  · have hz : z = o := (dist_eq_zero.1 h0.symm).symm
    subst hz
    rw [dist_self, pairing]
    simp [dist_comm]

/-- **First variation at a barycenter**: if `hbary : IsBarycenter π x p`, then for every direction
`a ≠ p`, `∑ v, π v * dist p (x v) * cos₀ p a (x v) ≤ 0`. -/
theorem _root_.Cslib.CAT0.sum_mul_cos₀_le_of_isBarycenter {ι : Type*} [Fintype ι] {π : ι → ℝ}
    {x : ι → Y} {p : Y} (hbary : IsBarycenter π x p) {a : Y} (ha : a ≠ p) :
    ∑ v : ι, π v * dist p (x v) * cos₀ p a (x v) ≤ 0 := by
  have hda : 0 < dist p a := dist_pos.2 ha.symm
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∑ v : ι, π v * dist p (x v) * cosRay p a (x v) t (dist p (x v)) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hda] with t ht
    have hb' := hbary (ray p a t)
    have hdt : dist (ray p a t) p = t := by
      rw [dist_comm]
      exact dist_ray p a ht.1.le ht.2.le
    rw [hdt] at hb'
    have hp (v : ι) : dist (ray p a t) (x v) ^ 2 =
        t ^ 2 + dist p (x v) ^ 2 -
          2 * t * (dist p (x v) * cosRay p a (x v) t (dist p (x v))) := by
      have h1 := pairing_ray_eq p a (x v) ht.1
      rw [pairing, dist_ray p a ht.1.le ht.2.le] at h1
      linarith
    have hexp : ∑ v : ι, π v * dist (ray p a t) (x v) ^ 2 =
        (∑ v : ι, π v) * t ^ 2 + (∑ v : ι, π v * dist p (x v) ^ 2) -
          2 * t * ∑ v : ι, π v * dist p (x v) * cosRay p a (x v) t (dist p (x v)) := by
      simp_rw [hp]
      have hterm (v : ι) : π v * (t ^ 2 + dist p (x v) ^ 2 -
          2 * t * (dist p (x v) * cosRay p a (x v) t (dist p (x v)))) =
          π v * t ^ 2 + π v * dist p (x v) ^ 2 -
          2 * t * (π v * dist p (x v) * cosRay p a (x v) t (dist p (x v))) := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
    rw [hexp] at hb'
    have h2t : 0 < 2 * t := by linarith [ht.1]
    nlinarith
  have hlim : Tendsto (fun t => ∑ v : ι, π v * dist p (x v) * cosRay p a (x v) t (dist p (x v)))
      (𝓝[>] 0) (𝓝 (∑ v : ι, π v * dist p (x v) * cos₀ p a (x v))) := by
    refine tendsto_finsetSum _ fun v _ => ?_
    by_cases hv : x v = p
    · simp only [hv, dist_self, mul_zero, zero_mul]
      exact tendsto_const_nhds
    · exact (tendsto_cosRay_dist ha hv).const_mul (π v * dist p (x v))
  exact le_of_tendsto hlim hev

/-- **The logarithms of points with barycenter `o` are centered** in the tangent cone. -/
theorem centered_logS (o : Y) {n : ℕ} (v : Fin n → Y) (hb : IsBarycenter (fun _ => (1 : ℝ)) v o) :
    (euclideanCone o).Centered (logS o ∘ v) := by
  intro w
  refine (denseRange_incl o).induction_on (p := fun w =>
      ∑ i, pairing (euclideanCone o).tip w ((logS o ∘ v) i) ≤ 0) w
    (isClosed_le (by
      have := continuous_pairing o
      change Continuous fun w : Space o => ∑ i, pairing (tipS o) w (logS o (v i))
      fun_prop) continuous_const) fun w' => ?_
  change ∑ i, pairing (tipS o) (incl o w') (logS o (v i)) ≤ 0
  have hpair : ∀ i, pairing (tipS o) (incl o w') (logS o (v i)) =
      nr o (dirOf w') (lenOf w') * (dist o (v i) * cos₀ o (dirOf w') (v i)) := by
    intro i
    rw [pairing, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
    change (dist (tip o) w' ^ 2 + dist (tip o) (log o (v i)) ^ 2 -
      dist (w' : Blow o) (log o (v i)) ^ 2) / 2 = _
    rw [eq_pt_of w', log, dist_tip_pt o _ (lenOf_nonneg w'), dist_tip_pt o _ dist_nonneg,
      dist_pt_sq o _ _ (lenOf_nonneg w') dist_nonneg, nr_dist]
    ring
  simp only [hpair, ← Finset.mul_sum]
  by_cases hy : dirOf w' = o
  · rw [nr, ite_eq_left hy, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (nr_nonneg o _ (lenOf_nonneg w'))
      (by simpa only [one_mul] using sum_mul_cos₀_le_of_isBarycenter hb hy)

/-- The tangent cone and logarithm of a complete CAT(0) space at `o`. -/
@[expose] noncomputable def tangentCone (o : Y) : TangentCone Y o where
  C := Space o
  cone := euclideanCone o
  log := logS o
  dist_tip_log := dist_tipS_logS o
  dist_log_le := dist_logS_le o
  centered v hb := centered_logS o v hb

/-! ### Convexity -/

private theorem ray_mul_dist (o w : Y) {l : ℝ} (_hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ray o w (l * dist o w) = geod o w l := by
  rcases (dist_nonneg (x := o) (y := w)).lt_or_eq with hpos | h0
  · rw [ray_eq_geod (dist_pos.1 hpos) (mul_le_of_le_one_left hpos.le hl1),
      mul_div_cancel_right₀ _ hpos.ne']
  · have hw : w = o := (dist_eq_zero.1 h0.symm).symm
    subst hw
    rw [ray_self, geod_self]

private theorem ray_eq_geod_ray (o y : Y) {r l : ℝ} (hr : 0 ≤ r) (hc : y = o ∨ r ≤ dist o y)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : ray o y (l * r) = geod o (ray o y r) l := by
  rcases hc with rfl | hc
  · rw [ray_self, ray_self, geod_self]
  · exact (geod_ray o y hr hc hl0 hl1).symm

/-- The pointwise estimate behind the convexity of the tangent cone: with `λ = (K + 1)/(k + 1)`,
the midpoint of the rays at step `k` is close to the contraction of the midpoint of the rays at
step `K`. -/
private theorem sq_dist_mid_le (o y y' : Y) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {K k : ℕ} (hKk : K ≤ k)
    (hc : y = o ∨ α / ((K : ℝ) + 1) ≤ dist o y)
    (hc' : y' = o ∨ β / ((K : ℝ) + 1) ≤ dist o y') :
    (((k : ℝ) + 1) * dist (mid (ray o y (α / ((k : ℝ) + 1))) (ray o y' (β / ((k : ℝ) + 1))))
      (ray o (mid (ray o y (α / ((K : ℝ) + 1))) (ray o y' (β / ((K : ℝ) + 1))))
        (((K : ℝ) + 1) * dist o (mid (ray o y (α / ((K : ℝ) + 1)))
          (ray o y' (β / ((K : ℝ) + 1)))) / ((k : ℝ) + 1)))) ^ 2 ≤
      ((((K : ℝ) + 1) * dist (ray o y (α / ((K : ℝ) + 1))) (ray o y' (β / ((K : ℝ) + 1)))) ^ 2 -
        (((k : ℝ) + 1) * dist (ray o y (α / ((k : ℝ) + 1))) (ray o y' (β / ((k : ℝ) + 1)))) ^ 2)
        / 4 := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set l := ((K : ℝ) + 1) / ((k : ℝ) + 1) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := (div_le_one hk).2 (by exact_mod_cast Nat.succ_le_succ hKk)
  set PK := ray o y (α / ((K : ℝ) + 1))
  set PK' := ray o y' (β / ((K : ℝ) + 1))
  set w := mid PK PK'
  have hP : ray o y (α / ((k : ℝ) + 1)) = geod o PK l := by
    rw [← ray_eq_geod_ray o y (div_nonneg hα hK.le) hc hl0 hl1, hl]
    congr 1
    field_simp
  have hP' : ray o y' (β / ((k : ℝ) + 1)) = geod o PK' l := by
    rw [← ray_eq_geod_ray o y' (div_nonneg hβ hK.le) hc' hl0 hl1, hl]
    congr 1
    field_simp
  have hq : ray o w (((K : ℝ) + 1) * dist o w / ((k : ℝ) + 1)) = geod o w l := by
    rw [← ray_mul_dist o w hl0 hl1, hl]
    congr 1
    field_simp
  rw [hP, hP', hq]
  -- The CN inequality at the contracted midpoint.
  have hcn := dist_mid_sq_le (geod o PK l) (geod o PK' l) (geod o w l)
  have h1 : dist (geod o w l) (geod o PK l) ≤ l * (dist PK PK' / 2) := by
    have := dist_geod_geod_le o w PK hl0 hl1
    rwa [dist_comm w PK, dist_mid_left] at this
  have h2 : dist (geod o w l) (geod o PK' l) ≤ l * (dist PK PK' / 2) := by
    have := dist_geod_geod_le o w PK' hl0 hl1
    rwa [dist_mid_right] at this
  have h1' := pow_le_pow_left₀ dist_nonneg h1 2
  have h2' := pow_le_pow_left₀ dist_nonneg h2 2
  have hlk : l * ((k : ℝ) + 1) = (K : ℝ) + 1 := by rw [hl]; field_simp
  rw [dist_comm (mid _ _) (geod o w l), mul_pow, mul_pow, mul_pow]
  have hkey : dist (geod o w l) (mid (geod o PK l) (geod o PK' l)) ^ 2 ≤
      l ^ 2 * dist PK PK' ^ 2 / 4 - dist (geod o PK l) (geod o PK' l) ^ 2 / 4 := by
    nlinarith
  have hk2 : 0 ≤ ((k : ℝ) + 1) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hkey hk2
  have hl2 : ((k : ℝ) + 1) ^ 2 * (l ^ 2 * dist PK PK' ^ 2 / 4) =
      ((K : ℝ) + 1) ^ 2 * dist PK PK' ^ 2 / 4 := by
    rw [← hlk]; ring
  nlinarith

omit [CompleteCAT0Space Y] in
/-- Eventually the ray at distance `α / (K + 1)` towards `y` stays within `|o y|`. -/
private theorem eventually_cond (o y : Y) {α : ℝ} (hα : 0 ≤ α) :
    ∀ᶠ K : ℕ in atTop, y = o ∨ α / ((K : ℝ) + 1) ≤ dist o y := by
  by_cases hy : y = o
  · exact Eventually.of_forall fun _ => Or.inl hy
  · filter_upwards [eventually_div_succ_le (α := α) (dist_pos.2 (Ne.symm hy))] with K hK
    rw [max_eq_left hα] at hK
    exact Or.inr hK

/-- **The midpoint of two points of the cone lies in the tangent cone.** -/
private theorem mid_mem_closure_cone (o : Y) [CompleteCAT0Space (Blow o)] {x z : Blow o}
    (hx : x ∈ cone o) (hz : z ∈ cone o) : mid x z ∈ closure (cone o) := by
  obtain ⟨y, α, hα, rfl⟩ := hx
  obtain ⟨y', β, hβ, rfl⟩ := hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  set L := dist (pt o y α) (pt o y' β)
  -- The scaled distances at step `K` converge to `L` along the ultrafilter.
  set g : ℕ → ℝ := fun K => ((K : ℝ) + 1) *
    dist (ray o y (α / ((K : ℝ) + 1))) (ray o y' (β / ((K : ℝ) + 1)))
  have hg : Tendsto g ω (𝓝 L) := by
    have h := Ultralimit.tendsto_dist_mk (X := Scaled Y) (ω := ω) (o := fun _ => Rescaled.of o)
      ⟨fun k : ℕ => Rescaled.of (ray o y (max α 0 / ((k : ℝ) + 1))), pt_bound o y α⟩
      ⟨fun k : ℕ => Rescaled.of (ray o y' (max β 0 / ((k : ℝ) + 1))), pt_bound o y' β⟩
    refine h.congr fun k => ?_
    change ((k : ℝ) + 1) * dist (ray o y (max α 0 / ((k : ℝ) + 1)))
      (ray o y' (max β 0 / ((k : ℝ) + 1))) = g k
    rw [max_eq_left hα, max_eq_left hβ]
  have hcondK : ∀ᶠ K : ℕ in atTop, (y = o ∨ α / ((K : ℝ) + 1) ≤ dist o y) ∧
      (y' = o ∨ β / ((K : ℝ) + 1) ≤ dist o y') := by
    exact (eventually_cond o y hα).and (eventually_cond o y' hβ)
  have hgK : ∀ᶠ K in (ω : Filter ℕ), g K ^ 2 < L ^ 2 + 4 * ε ^ 2 :=
    (hg.pow 2).eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity)))
  have hcondω : ∀ᶠ K : ℕ in (ω : Filter ℕ), (y = o ∨ α / ((K : ℝ) + 1) ≤ dist o y) ∧
      (y' = o ∨ β / ((K : ℝ) + 1) ≤ dist o y') := Nat.hyperfilter_le_atTop hcondK
  obtain ⟨K, ⟨hKy, hKy'⟩, hKg⟩ := (hcondω.and hgK).exists
  set w := mid (ray o y (α / ((K : ℝ) + 1))) (ray o y' (β / ((K : ℝ) + 1)))
  set r := ((K : ℝ) + 1) * dist o w
  refine ⟨pt o w r, pt_mem_cone o w (by positivity), ?_⟩
  have hmid : mid (pt o y α) (pt o y' β) = Ultralimit.mk (Ultralimit.midSeq
      ⟨fun k : ℕ => Rescaled.of (ray o y (max α 0 / ((k : ℝ) + 1))), pt_bound o y α⟩
      ⟨fun k : ℕ => Rescaled.of (ray o y' (max β 0 / ((k : ℝ) + 1))), pt_bound o y' β⟩) :=
    Ultralimit.mid_mk _ _
  rw [hmid]
  have hsq : dist (Ultralimit.mk (Ultralimit.midSeq
      ⟨fun k : ℕ => Rescaled.of (ray o y (max α 0 / ((k : ℝ) + 1))), pt_bound o y α⟩
      ⟨fun k : ℕ => Rescaled.of (ray o y' (max β 0 / ((k : ℝ) + 1))), pt_bound o y' β⟩))
      (pt o w r) ^ 2 ≤ (g K ^ 2 - L ^ 2) / 4 := by
    refine le_of_tendsto_of_tendsto ((Ultralimit.tendsto_dist_mk _ _).pow 2)
      (((tendsto_const_nhds (x := g K ^ 2)).sub (hg.pow 2)).div_const 4) ?_
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop K)] with k hk
    change (dist (mid (Rescaled.of (ray o y (max α 0 / ((k : ℝ) + 1))) : Scaled Y k)
      (Rescaled.of (ray o y' (max β 0 / ((k : ℝ) + 1)))))
      (Rescaled.of (ray o w (max r 0 / ((k : ℝ) + 1))))) ^ 2 ≤ (g K ^ 2 - g k ^ 2) / 4
    rw [Rescaled.mid_of, Rescaled.dist_of, max_eq_left hα, max_eq_left hβ,
      max_eq_left (by positivity : (0 : ℝ) ≤ r)]
    exact sq_dist_mid_le o y y' hα hβ hk hKy hKy'
  have hlt : dist (Ultralimit.mk (Ultralimit.midSeq
      ⟨fun k : ℕ => Rescaled.of (ray o y (max α 0 / ((k : ℝ) + 1))), pt_bound o y α⟩
      ⟨fun k : ℕ => Rescaled.of (ray o y' (max β 0 / ((k : ℝ) + 1))), pt_bound o y' β⟩))
      (pt o w r) ^ 2 < ε ^ 2 := by
    linarith
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 hlt

/-- **The tangent cone is convex** in the blow-up: it contains the midpoints of its points. -/
theorem mid_mem_space (o : Y) [CompleteCAT0Space (Blow o)] {x z : Blow o}
    (hx : x ∈ closure (cone o)) (hz : z ∈ closure (cone o)) : mid x z ∈ closure (cone o) := by
  have h := map_mem_closure₂ continuous_mid hx hz fun a ha b hb => mid_mem_closure_cone o ha hb
  rwa [closure_closure] at h

end Tangent

end CAT0

end Cslib
