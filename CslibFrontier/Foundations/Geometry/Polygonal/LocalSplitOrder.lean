/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder -- shake: keep
public import CslibFrontier.Foundations.Geometry.Polygonal.Germs
public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Circular order for moving local fan centers

Moving the center anywhere inside a circle preserves the literal circular order of its
distinct boundary ports. The proof uses local real representatives and convex connectedness
of the ball. The cut of the turn can be anywhere; no principal-argument branch or
rational-coordinate hypothesis is imposed. No ambient map or PL transport is assumed.

From any point strictly inside a real planar ball, the segments to distinct points on its
boundary meet only at that interior point. In particular their outgoing arguments are
distinct. Neither the interior point nor the circle is required to have rational coordinates.

An affine real coordinate separates two such fans and their connector when each block lies
strictly beyond its own fan center. These are direct statements about all real parameters;
they do not assert that a given circular block has such separating data.

Nonhorizontal vectors have real angular representatives strictly inside one turn.
Within either open half-plane their order is the sign of the real planar determinant.
The cut is auxiliary; the resulting circular order is the existing order on `Real.Angle`.
-/

public section

namespace Cslib.Polygonal

private theorem lineMap_mem_ball {z a b : ℂ} {ρ t : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hb : b ∈ Metric.closedBall z ρ)
    (ht : t ∈ Set.Ico 0 1) : AffineMap.lineMap a b t ∈ Metric.ball z ρ := by
  have hρ : ρ ≠ 0 := ((dist_nonneg : 0 ≤ dist a z).trans_lt (Metric.mem_ball.mp ha)).ne'
  rw [← interior_closedBall z hρ] at ha ⊢
  exact AffineMap.lineMap_apply_module a b t ▸
    (convex_closedBall z ρ).combo_interior_self_mem_interior
      ha hb (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- A spoke from an interior point meets the cut circle only at its boundary end.
The parameter is an arbitrary real number in the full unit interval. -/
theorem lineMap_sphere_parameter {z a b : ℂ} {ρ t : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hb : b ∈ Metric.sphere z ρ)
    (ht : t ∈ Set.Icc 0 1) (hp : AffineMap.lineMap a b t ∈ Metric.sphere z ρ) :
    t = 1 := by_contra fun hne =>
  (lineMap_mem_ball ha (Metric.sphere_subset_closedBall hb)
    ⟨ht.1, ht.2.lt_of_ne hne⟩).ne (Metric.mem_sphere.mp hp)

/-- Two different boundary ports of a round ball have spokes meeting only at their
common interior center. No bound on the angular span of the ports is needed. -/
theorem fan_contact {z a p q : ℂ} {ρ s t : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hp : p ∈ Metric.sphere z ρ)
    (hq : q ∈ Metric.sphere z ρ) (hpq : p ≠ q)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : AffineMap.lineMap a p s = AffineMap.lineMap a q t) : s = 0 ∧ t = 0 := by
  wlog hst : s ≤ t generalizing p q s t
  · exact (this hq hp hpq.symm ht hs heq.symm (le_of_not_ge hst)).symm
  have ht0 : t = 0 := by_contra fun ht0 => by
    have htpos : 0 < t := (hs.1.trans hst).lt_of_ne' ht0
    have hparam : AffineMap.lineMap a p (s / t) = q := by
      rw [AffineMap.lineMap_apply_module', div_eq_inv_mul, mul_smul,
        show s • (p - a) = t • (q - a) by
          simpa only [AffineMap.lineMap_apply_module', add_left_inj] using heq,
        inv_smul_smul₀ htpos.ne', sub_add_cancel]
    rw [lineMap_sphere_parameter ha hp ⟨div_nonneg hs.1 htpos.le, (div_le_one htpos).mpr hst⟩
      (hparam ▸ hq), AffineMap.lineMap_apply_one] at hparam
    exact hpq hparam
  exact ⟨le_antisymm (hst.trans ht0.le) hs.1, ht0⟩

/-- Distinct round-boundary ports have distinct actual arguments when seen from any
interior point. This is the geometric injectivity needed after moving a fan center. -/
theorem arg_sub_injective_on_sphere {z a p q : ℂ} {ρ : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hp : p ∈ Metric.sphere z ρ)
    (hq : q ∈ Metric.sphere z ρ)
    (heq : ((p - a).arg : Real.Angle) = ((q - a).arg : Real.Angle)) : p = q := by_contra fun hpq =>
  have hne {w : ℂ} (hw : w ∈ Metric.sphere z ρ) : w - a ≠ 0 := fun h =>
    ha.ne (Metric.mem_sphere.mp (sub_eq_zero.mp h ▸ hw))
  let ⟨_, hs, _, ht, hst⟩ := exists_small_smul_eq_of_arg_eq (hne hp) (hne hq)
    (Complex.arg_coe_angle_eq_iff.mp heq) zero_lt_one
  hs.1.ne' (fan_contact ha hp hq hpq ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩
    (by simpa only [AffineMap.lineMap_apply_module', add_left_inj] using hst)).1

/-- An affine separating coordinate keeps a spoke beyond its fan center. -/
theorem fan_coordinate_le (f : ℂ →ᵃ[ℝ] ℝ) {a p : ℂ} (hp : f a < f p)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : f a ≤ f (AffineMap.lineMap a p t) := by
  rw [f.apply_lineMap, AffineMap.lineMap_apply_module']
  exact le_add_of_nonneg_left (mul_nonneg ht.1 (sub_pos.mpr hp).le)

/-- Oppositely separated spokes cannot meet, for any real segment parameters. -/
theorem split_spokes_ne (f : ℂ →ᵃ[ℝ] ℝ) {a b p q : ℂ}
    (hab : f b < f a) (hp : f a < f p) (hq : f q < f b)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    AffineMap.lineMap a p s ≠ AffineMap.lineMap b q t := fun heq => by
  linarith [heq ▸ fan_coordinate_le f hp hs,
    show -f b ≤ -f (AffineMap.lineMap b q t) from fan_coordinate_le (-f) (by simpa using hq) ht]

/-- A spoke beyond one connector end meets the connector only at that end. -/
theorem split_connector_contact (f : ℂ →ᵃ[ℝ] ℝ) {a b p : ℂ}
    (hab : f b < f a) (hp : f a < f p)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : AffineMap.lineMap a p s = AffineMap.lineMap a b t) : s = 0 ∧ t = 0 := by
  have hcoord : s * (f p - f a) = t * (f b - f a) := by
    simpa only [AffineMap.lineMap_apply_module', smul_eq_mul, add_left_inj] using
      (f.apply_lineMap a p s).symm.trans ((congrArg f heq).trans (f.apply_lineMap a b t))
  have hs0 : s * (f p - f a) = 0 := le_antisymm
    (hcoord.le.trans (mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_neg.mpr hab).le))
    (mul_nonneg hs.1 (sub_pos.mpr hp).le)
  exact ⟨(mul_eq_zero.mp hs0).resolve_right (sub_pos.mpr hp).ne',
    (mul_eq_zero.mp (hcoord.symm.trans hs0)).resolve_right (sub_neg.mpr hab).ne⟩

end Cslib.Polygonal

/-! ### Circular order for moving local fan centers -/

namespace Cslib.Polygonal

private theorem eventually_real_order {X : Type*} [TopologicalSpace X] {x : X}
    {f g : X → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hne : f x ≠ g x) :
    ∀ᶠ y in nhds x, f y ≠ g y ∧ (f y < g y ↔ f x < g x) :=
  (lt_or_gt_of_ne hne).elim
    (fun hlt => (hf.eventually_lt hg hlt).mono fun _ hy => ⟨hy.ne, iff_of_true hy hlt⟩)
    (fun hgt => (hg.eventually_lt hf hgt).mono fun _ hy =>
      ⟨hy.ne', iff_of_false hy.not_gt hgt.not_gt⟩)

/-- Strict order of three distinct continuously varying angles is stable in a
neighborhood. The proof chooses its own common argument cut and includes principal-branch
crossings; pairwise distinctness is required only at the point under consideration. -/
theorem eventually_sbtw_angle_iff {X : Type*} [TopologicalSpace X] {x : X}
    {f g h : X → Real.Angle} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hh : ContinuousAt h x) (hfg : f x ≠ g x) (hgh : g x ≠ h x) (hfh : f x ≠ h x) :
    ∀ᶠ y in nhds x, sbtw (f y) (g y) (h y) ↔ sbtw (f x) (g x) (h x) := by
  let m := min (f x).toReal (min (g x).toReal (h x).toReal)
  set cut := (-Real.pi + m) / 2 with hcut_eq
  have hm : -Real.pi < m := lt_min (Real.Angle.neg_pi_lt_toReal _)
    (lt_min (Real.Angle.neg_pi_lt_toReal _) (Real.Angle.neg_pi_lt_toReal _))
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let lift : Real.Angle → ℝ := fun θ => (AddCircle.equivIco (2 * Real.pi) cut θ).val
  have hlift (θ : Real.Angle) : ((lift θ : ℝ) : Real.Angle) = θ := AddCircle.coe_equivIco
  have hprep {u : X → Real.Angle} (hu : ContinuousAt u x) (hle : m ≤ (u x).toReal) :
      ContinuousAt (lift ∘ u) x ∧ cut < lift (u x) := by
    have hmem : (u x).toReal ∈ Set.Ioo cut (cut + 2 * Real.pi) :=
      ⟨by linarith [hcut_eq, hm], by linarith [hcut_eq, hm, Real.Angle.toReal_le_pi (u x)]⟩
    have hat : lift (u x) = (u x).toReal :=
      (congrArg lift (Real.Angle.coe_toReal (u x)).symm).trans
        (AddCircle.equivIco_coe_of_mem ⟨hmem.1.le, hmem.2⟩)
    exact ⟨(continuousAt_subtypeVal.comp (AddCircle.continuousAt_equivIco (2 * Real.pi) cut
      fun heq => hmem.1.ne' <| (congrArg Real.Angle.toReal heq).trans <|
        Real.Angle.toReal_coe_eq_self_iff.mpr
          ⟨by linarith [hcut_eq, hm], hmem.1.le.trans (Real.Angle.toReal_le_pi _)⟩)).comp hu,
      hat ▸ hmem.1⟩
  obtain ⟨hF, hFl⟩ := hprep hf (min_le_left _ _)
  obtain ⟨hG, hGl⟩ := hprep hg ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hH, hHl⟩ := hprep hh ((min_le_right _ _).trans (min_le_right _ _))
  have hinj {θ θ' : Real.Angle} (heq : lift θ = lift θ') : θ = θ' :=
    (hlift _).symm.trans ((congrArg (fun r : ℝ => (r : Real.Angle)) heq).trans (hlift _))
  have hhi (θ : Real.Angle) := (AddCircle.equivIco (2 * Real.pi) cut θ).property.2
  filter_upwards [eventually_real_order hF hG (mt hinj hfg),
    eventually_real_order hG hH (mt hinj hgh), eventually_real_order hH hF (mt hinj hfh.symm),
    continuousAt_const.eventually_lt hF hFl, continuousAt_const.eventually_lt hG hGl,
    continuousAt_const.eventually_lt hH hHl] with y hfg' hgh' hhf' hfl hgl hhl
  dsimp only [Function.comp_apply] at hfg' hgh' hhf' hfl hgl hhl
  rw [← hlift (f y), ← hlift (g y), ← hlift (h y), ← hlift (f x), ← hlift (g x), ← hlift (h x),
    sbtw_angle_iff_cyclic_lt ⟨hfl, hhi _⟩ ⟨hgl, hhi _⟩ ⟨hhl, hhi _⟩ hfg'.1 hgh'.1 hhf'.1.symm,
    sbtw_angle_iff_cyclic_lt ⟨hFl, hhi _⟩ ⟨hGl, hhi _⟩ ⟨hHl, hhi _⟩
      (mt hinj hfg) (mt hinj hgh) (mt hinj hfh), hfg'.2, hgh'.2, hhf'.2]

/-- Moving a fan center anywhere inside its cut circle preserves the literal circular
order of three distinct boundary ports. This includes all argument branches and makes no
semicircle assumption about the ports. It concerns finite straight spokes, not an ambient
homeomorphism or a topological drawing theorem. -/
theorem sbtw_arg_sub_iff_of_mem_ball {z a b p q r : ℂ} {ρ : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hb : b ∈ Metric.ball z ρ)
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ)
    (hr : r ∈ Metric.sphere z ρ) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    sbtw ((p - a).arg : Real.Angle) ((q - a).arg : Real.Angle) ((r - a).arg : Real.Angle) ↔
      sbtw ((p - b).arg : Real.Angle) ((q - b).arg : Real.Angle)
        ((r - b).arg : Real.Angle) := by
  let X := {x : ℂ // x ∈ Metric.ball z ρ}
  let dir (w : ℂ) (x : X) : Real.Angle := (w - x.val).arg
  have hdir (w : ℂ) (hw : w ∈ Metric.sphere z ρ) (x : X) : ContinuousAt (dir w) x :=
    (Complex.continuousAt_arg_coe_angle fun h : w - x.val = 0 =>
      Set.disjoint_left.mp Metric.sphere_disjoint_ball hw
        ((sub_eq_zero.mp h).symm ▸ x.property)).comp (f := fun y : X => w - y.val)
      (continuousAt_const.sub continuousAt_subtypeVal)
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball z ρ).isPreconnected
  exact Iff.of_eq (((IsLocallyConstant.iff_eventually_eq _).mpr fun x =>
    (eventually_sbtw_angle_iff (hdir p hp x) (hdir q hq x) (hdir r hr x)
      (mt (arg_sub_injective_on_sphere x.property hp hq) hpq)
      (mt (arg_sub_injective_on_sphere x.property hq hr) hqr)
      (mt (arg_sub_injective_on_sphere x.property hp hr) hpr)).mono fun _ => propext)
    |>.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩)

end Cslib.Polygonal

/-! ### Ordering nonhorizontal rays from the positive horizontal cut -/

namespace Cslib.Polygonal

/-- Argument measured counterclockwise from the positive real ray in `[0,2π)`.
For a nonhorizontal vector it lies strictly between the endpoints. -/
@[expose] noncomputable def turnArg (z : ℂ) : ℝ :=
  if z.im < 0 then z.arg + 2 * Real.pi else z.arg

/-- Nonhorizontal vectors avoid the argument cut and its half-turn. -/
theorem arg_mem_half_turn {z : ℂ} (hz : z.im ≠ 0) :
    if z.im < 0 then z.arg ∈ Set.Ioo (-Real.pi) 0
    else z.arg ∈ Set.Ioo 0 Real.pi := by
  split_ifs with h
  · exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_neg_iff.mpr h⟩
  · exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (not_lt.mp h))
      fun h0 => hz (Complex.arg_eq_zero_iff.mp h0.symm).2, Complex.arg_lt_pi_iff.mpr (.inr hz)⟩

/-- The real representative of a nonhorizontal ray lies inside one full turn. -/
theorem turnArg_mem {z : ℂ} (hz : z.im ≠ 0) :
    turnArg z ∈ Set.Ioo 0 (2 * Real.pi) := by
  have h := arg_mem_half_turn hz
  unfold turnArg
  split_ifs at h ⊢ <;> constructor <;> linarith [h.1, h.2, Real.pi_pos]

/-- Changing the cut does not change the actual direction as a circular angle. -/
@[simp] theorem turnArg_coe_angle (z : ℂ) :
    (turnArg z : Real.Angle) = z.arg := by
  unfold turnArg
  split_ifs <;> simp [Real.Angle.coe_add]

/-- In either open half-plane, argument comparison is the determinant sign. -/
theorem arg_lt_arg_iff_det_pos {u v : ℂ} (hu : u.im ≠ 0) (hv : v.im ≠ 0)
    (hsame : u.im < 0 ↔ v.im < 0) :
    u.arg < v.arg ↔ 0 < u.re * v.im - u.im * v.re := by
  have hne {z : ℂ} (hz : z.im ≠ 0) : z ≠ 0 := fun h => hz (congrArg Complex.im h)
  have hsub : u.arg - v.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hua := arg_mem_half_turn hu
    have hva := arg_mem_half_turn hv
    simp only [← hsame] at hva
    split_ifs at hua hva <;> constructor <;> linarith [hua.1, hua.2, hva.1, hva.2]
  have hdiv : (u / v).arg = u.arg - v.arg := by
    simpa only [Complex.arg_coe_angle_toReal_eq_arg, ← Real.Angle.coe_sub,
      Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hsub] using
      congrArg Real.Angle.toReal (Complex.arg_div_coe_angle (hne hu) (hne hv))
  rw [← sub_lt_zero, ← hdiv, Complex.arg_neg_iff, Complex.div_im, ← sub_div,
    div_lt_iff₀ (Complex.normSq_pos.mpr (hne hv)), zero_mul, sub_lt_zero, sub_pos]

/-- Comparison from the positive horizontal cut: upper rays precede lower rays,
and within either half-plane the determinant gives the order. -/
theorem turnArg_lt_iff {u v : ℂ} (hu : u.im ≠ 0) (hv : v.im ≠ 0) :
    turnArg u < turnArg v ↔
      (0 < u.im ∧ v.im < 0) ∨
        ((u.im < 0 ↔ v.im < 0) ∧ 0 < u.re * v.im - u.im * v.re) := by
  have hua := arg_mem_half_turn hu
  have hva := arg_mem_half_turn hv
  by_cases hun : u.im < 0 <;> by_cases hvn : v.im < 0 <;>
    simp only [turnArg, hun, hvn, ↓reduceIte] at hua hva ⊢
  · simpa [not_lt_of_ge hun.le] using arg_lt_arg_iff_det_pos hu hv (iff_of_true hun hvn)
  · simp [not_lt_of_ge hun.le, show ¬u.arg + 2 * Real.pi < v.arg by linarith only [hua.1, hva.2]]
  · simp [lt_of_le_of_ne (not_lt.mp hun) hu.symm,
      show u.arg < v.arg + 2 * Real.pi by linarith only [hua.2, hva.1]]
  · simpa using arg_lt_arg_iff_det_pos hu hv (iff_of_false hun hvn)

open Classical in
/-- Prefix sums of an even labeling differ by the intervening ray label across an
empty counterclockwise sector. The wrap around the horizontal cut cancels by evenness. -/
theorem sum_angularPrefix_adjacent {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (x : ι → Bool)
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (2 * Real.pi)) (hinj : Function.Injective θ)
    (heven : (∑ i, x i) = 0) (k l : ι) (hkl : k ≠ l)
    (hgap : ∀ e, e ≠ k → e ≠ l → ¬sbtw (θ k : Real.Angle) (θ e : Real.Angle)
      (θ l : Real.Angle)) :
    (∑ e, x e * decide (θ e < θ k)) + (∑ e, x e * decide (θ e < θ l)) = x k := by
  classical
  have hθkl : θ k ≠ θ l := fun h => hkl (hinj h)
  have hbit (e : ι) :
      decide (θ e < θ k) + decide (θ e < θ l) = (if e = k then 1 else 0) + decide (θ l < θ k) := by
    rcases eq_or_ne e k with rfl | hek
    · rcases lt_or_gt_of_ne hθkl with h | h <;>
        simp [h, not_lt.mpr h.le, Bool.add_eq_xor, Bool.one_eq_true]
    rcases eq_or_ne e l with rfl | hel
    · simp [hek, Bool.zero_eq_false, Bool.add_eq_xor]
    have hn := hgap e hek hel
    rw [sbtw_angle_iff_cyclic_lt (cut := 0) (by simpa only [zero_add] using hθ k)
      (by simpa only [zero_add] using hθ e) (by simpa only [zero_add] using hθ l)
      (hinj.ne hek).symm (hinj.ne hel) hθkl] at hn
    simp only [hek, ↓reduceIte, Bool.add_eq_xor, Bool.zero_eq_false]
    grind
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, hbit, mul_add]
  simp [Finset.sum_add_distrib, ← Finset.sum_mul, heven, mul_ite]

/-- Circular angle order is unchanged by a common rotation. -/
theorem sbtw_angle_add_right_iff (a b c t : Real.Angle) :
    sbtw (a + t) (b + t) (c + t) ↔ sbtw a b c := by
  simp only [sbtw_iff_not_btw]
  change ¬((QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 ((b + t) - (c + t)) : ℝ) ≤
      QuotientAddGroup.equivIocMod Real.two_pi_pos 0 ((a + t) - (c + t))) ↔ _
  simp only [add_sub_add_right_eq_sub]
  rfl

/-- Multiplication by a nonzero complex number preserves literal circular ray order. -/
theorem sbtw_arg_mul_iff (u a b c : ℂ) (hu : u ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    sbtw ((u * a).arg : Real.Angle) ((u * b).arg : Real.Angle)
      ((u * c).arg : Real.Angle) ↔
    sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) := by
  rw [Complex.arg_mul_coe_angle hu ha, Complex.arg_mul_coe_angle hu hb,
    Complex.arg_mul_coe_angle hu hc]
  simpa only [add_comm] using sbtw_angle_add_right_iff
    (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) (u.arg : Real.Angle)

end Cslib.Polygonal
