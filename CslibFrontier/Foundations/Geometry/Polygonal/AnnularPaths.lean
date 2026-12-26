/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Path
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
import CslibFrontier.Foundations.Geometry.StripCrossing
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath

/-!
# Disjoint paths between concentric circles

Two clockwise enumerations of distinct ports determine matched continuous paths through
the annulus. The distance from the center grows linearly, while the arguments interpolate
between compatible real lifts. These paths supply continuous routing for a later polygonal
construction. On the closed unit interval they also have Lipschitz bounds for estimating
chord lengths. Conversely, disjoint paths that stay strictly in the annulus between
their endpoints preserve cyclic order. This gives a stable order of last contacts
with sufficiently small circles for paths meeting at a common origin.

Matching clockwise lists of inner and outer ports give simple polygonal spokes with the
prescribed initial directions. The spokes meet only at their common center and reach the
outer circle only at their assigned endpoints. The proof joins straight inner rays to a
common fine sampling of the continuous annular paths. This is original finite geometry.
-/

public section

namespace Cslib.Polygonal

open AffineMap
open scoped NNReal

private theorem norm_mul_circle_exp_of_angle {x : ℂ} {a : ℝ}
    (ha : (a : Real.Angle) = x.arg) : (‖x‖ : ℂ) * (Circle.exp a : ℂ) = x := by
  rw [show Circle.exp a = Circle.exp x.arg from congrArg Real.Angle.toCircle ha, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I x

private theorem lipschitzWith_coe_circle_exp :
    LipschitzWith 1 (fun t : ℝ => (Circle.exp t : ℂ)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, Circle.coe_exp] using
      Complex.norm_exp_ofReal_mul_I_sub_le x y

/-- Match two clockwise lists of ports by continuous paths in their concentric annulus.
The direction order is specified using the last entry as a cut, as in
`Cslib.Polygonal.exists_reverse_ordered_angle_lift`. Each path's radius interpolates
linearly, and the paths are Lipschitz and jointly injective in the port index and time
on `[0,1]`. The Lipschitz bound is for each separate path. -/
theorem exists_annular_paths (n : ℕ) (z : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p q : Fin (n + 1) → ℂ) (hp : ∀ i, ‖p i - z‖ = r) (hq : ∀ i, ‖q i - z‖ = R)
    (hp' : Function.Injective (fun i => ((p i - z).arg : Real.Angle)))
    (hq' : Function.Injective (fun i => ((q i - z).arg : Real.Angle)))
    (hpo : ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → i ≠ j →
      (sbtw ((p (Fin.last n) - z).arg : Real.Angle) ((p i - z).arg : Real.Angle)
        ((p j - z).arg : Real.Angle) ↔ j.val < i.val))
    (hqo : ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → i ≠ j →
      (sbtw ((q (Fin.last n) - z).arg : Real.Angle) ((q i - z).arg : Real.Angle)
        ((q j - z).arg : Real.Angle) ↔ j.val < i.val)) :
    ∃ γ : Fin (n + 1) → ℝ → ℂ, (∀ i, Continuous (γ i)) ∧
      (∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (γ i) (Set.Icc 0 1)) ∧
      (∀ i, γ i 0 = p i) ∧ (∀ i, γ i 1 = q i) ∧
      (∀ i t, t ∈ Set.Icc 0 1 → ‖γ i t - z‖ = lineMap r R t) ∧
      Set.InjOn (fun x : Fin (n + 1) × ℝ => γ x.1 x.2) {x | x.2 ∈ Set.Icc 0 1} := by
  obtain ⟨a, P, hP, hPcoe, hPlt⟩ :=
    exists_reverse_ordered_angle_lift n (fun i => ((p i - z).arg : Real.Angle)) hp' hpo
  obtain ⟨b, Q, hQ, hQcoe, hQlt⟩ :=
    exists_reverse_ordered_angle_lift n (fun i => ((q i - z).arg : Real.Angle)) hq' hqo
  let angle (i : Fin (n + 1)) : ℝ → ℝ := lineMap (P ((p i - z).arg : Real.Angle))
    (Q ((q i - z).arg : Real.Angle))
  let γ (i : Fin (n + 1)) (t : ℝ) : ℂ := z + (lineMap r R t : ℂ) * (Circle.exp (angle i t) : ℂ)
  have hradOrder : StrictMono (lineMap r R : ℝ → ℝ) :=
    fun _ _ => (lineMap_lt_lineMap_iff_of_lt' hrR).mpr
  have hrad {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 < lineMap r R t :=
    hr.trans_le (by simpa only [lineMap_apply_zero] using hradOrder.monotone ht.1)
  have hnorm (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ‖γ i t - z‖ = lineMap r R t := by
    simp [γ, Real.norm_of_nonneg (hrad ht).le]
  refine ⟨γ, fun _ => continuous_const.add ((Complex.continuous_ofReal.comp lineMap_continuous).mul
      (continuous_subtypeVal.comp (Circle.exp.continuous.comp lineMap_continuous))),
    fun i => ?_,
    fun i => by simp only [γ, angle, lineMap_apply_zero, ← hp i,
      norm_mul_circle_exp_of_angle (hPcoe _), add_sub_cancel],
    fun i => by simp only [γ, angle, lineMap_apply_one, ← hq i,
      norm_mul_circle_exp_of_angle (hQcoe _), add_sub_cancel], hnorm, ?_⟩
  · refine ⟨nnDist r R + R.toNNReal * nnDist (P ((p i - z).arg : Real.Angle))
        (Q ((q i - z).arg : Real.Angle)), LipschitzOnWith.of_dist_le_mul fun s _ t ht => ?_⟩
    rw [dist_eq_norm, show γ i s - γ i t =
        ((lineMap r R s - lineMap r R t : ℝ) : ℂ) * Circle.exp (angle i s) +
        (lineMap r R t : ℂ) * (Circle.exp (angle i s) - Circle.exp (angle i t)) by
        simp only [γ, Complex.ofReal_sub]
        ring, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (hr.trans hrR).le, add_mul,
      mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add
      (by simpa only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, ← dist_eq_norm] using
        (lipschitzWith_lineMap (𝕜 := ℝ) r R).dist_le_mul s t) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrad ht).le]
    exact mul_le_mul (by simpa only [lineMap_apply_one] using hradOrder.monotone ht.2)
      (by simpa only [one_mul, Function.comp_apply, dist_eq_norm] using
        (lipschitzWith_coe_circle_exp.comp (lipschitzWith_lineMap (𝕜 := ℝ) _ _)).dist_le_mul s t)
      (norm_nonneg _) (hr.trans hrR).le
  · rintro ⟨i, s⟩ (hs : s ∈ Set.Icc 0 1) ⟨j, t⟩ (ht : t ∈ Set.Icc 0 1) (he : γ i s = γ j t)
    obtain rfl : s = t := hradOrder.injective <|
      (hnorm i s hs).symm.trans ((congrArg (fun x : ℂ => ‖x - z‖) he).trans (hnorm j t ht))
    have hin (k : Fin (n + 1)) :
        angle k s ∈ Set.Ico (lineMap a b s) (lineMap a b s + 2 * Real.pi) :=
      ⟨(lineMap_strict_mono_endpoints (hP k).1 (hQ k).1 hs.1 hs.2).le,
        (lineMap_strict_mono_endpoints (hP k).2 (hQ k).2 hs.1 hs.2).trans_eq <| by
          simp only [lineMap_apply_ring]
          ring⟩
    have hanti : StrictAnti (fun k => angle k s) := fun _ _ h =>
      lineMap_strict_mono_endpoints ((hPlt _ _).mpr h) ((hQlt _ _).mpr h) hs.1 hs.2
    exact Prod.ext (hanti.injective (Circle.exp_injOn_Ico (by linarith) (hin i) (hin j) <|
      Subtype.ext (mul_left_cancel₀ (by exact_mod_cast (hrad hs).ne') (add_left_cancel he)))) rfl

private theorem exists_logLift_from_angle {a b : ℂ} (p : Path a b)
    (hp : ∀ t, p t ≠ 0) {θ : ℝ} (hθ : (θ : Real.Angle) = a.arg) :
    ∃ f : C(unitInterval, ℂ), (f 0).im = θ ∧ ∀ t, Complex.exp (f t) = p t := by
  let v : ℂ := (Real.log ‖a‖ : ℂ) + (θ : ℂ) * Complex.I
  have hv : Complex.exp v = a := by
    rw [Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr fun h => hp 0 (p.source.trans h)), ← Circle.coe_exp]
    exact norm_mul_circle_exp_of_angle hθ
  let P : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩
  have hzero : P 0 = ⟨Complex.exp v, Complex.exp_ne_zero _⟩ := Subtype.ext (p.source.trans hv.symm)
  exact ⟨Complex.isCoveringMap_exp.liftPath P v hzero,
    by simp [Complex.isCoveringMap_exp.liftPath_zero, v],
    fun t => congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts P v hzero) t)⟩

private theorem im_lt_at_end_of_disjoint_annular_lifts {a b c d : ℂ} {r R : ℝ}
    (p : Path a b) (q : Path c d)
    (ha : ‖a‖ = r) (hb : ‖b‖ = R) (hc : ‖c‖ = r) (hd : ‖d‖ = R) (hrR : r < R)
    (hp : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖p t‖ ∈ Set.Ioo r R)
    (hq : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖q t‖ ∈ Set.Ioo r R)
    (hdisj : ∀ s t, p s ≠ q t) (f g : C(unitInterval, ℂ))
    (hf : ∀ t, Complex.exp (f t) = p t) (hg : ∀ t, Complex.exp (g t) = q t)
    (hstart : (f 0).im < (g 0).im) : (f 1).im < (g 1).im := by
  let mkP {a' b' : ℂ} (A : Path a' b') (f' : C(unitInterval, ℂ))
      (ha' : ‖a'‖ = r) (hb' : ‖b'‖ = R) : Path ((f' 0).im, r) ((f' 1).im, R) :=
    ⟨⟨fun t => ((f' t).im, ‖A t‖), (Complex.continuous_im.comp f'.continuous).prodMk
      A.continuous.norm⟩, Prod.ext rfl ((congrArg norm A.source).trans ha'),
      Prod.ext rfl ((congrArg norm A.target).trans hb')⟩
  let P := mkP p f ha hb
  let Q := mkP q g hc hd
  have hrange {x y : ℝ} (A : Path (x, r) (y, R))
      (hi : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → (A t).2 ∈ Set.Ioo r R) (t : unitInterval) :
      (A t).2 ∈ Set.Icc r R :=
    if h0 : t = 0 then h0 ▸ (congrArg Prod.snd A.source).symm ▸ Set.left_mem_Icc.mpr hrR.le
    else if h1 : t = 1 then h1 ▸ (congrArg Prod.snd A.target).symm ▸ Set.right_mem_Icc.mpr hrR.le
    else Set.Ioo_subset_Icc_self (hi t h0 h1)
  have hneq (s t : unitInterval) (he : P s = Q t) : False :=
    hdisj s t <| (hf s).symm.trans <| (congrArg Complex.exp (Complex.ext
      (Real.exp_injective (by
        simpa only [← Complex.norm_exp, hf, hg] using
          (show ‖p s‖ = ‖q t‖ from congrArg Prod.snd he)))
      (congrArg Prod.fst he))).trans (hg t)
  exact lt_of_le_of_ne (le_of_not_gt fun h =>
    let ⟨s, t, he⟩ := exists_eq_of_paths_crossing_strip P Q rfl rfl (hrange P hp) (hrange Q hq)
      (fun t he => (by_contra fun h0 =>
        if h1 : t = 1 then hrR.ne ((congrArg Prod.snd P.target).symm.trans (h1 ▸ he)).symm
        else (hp t h0 h1).1.ne he.symm : t = 0) ▸ P.source)
      (fun t he => (by_contra fun h1 =>
        if h0 : t = 0 then hrR.ne ((congrArg Prod.snd P.source).symm.trans (h0 ▸ he))
        else (hp t h0 h1).2.ne he : t = 1) ▸ P.target) hstart h
    hneq s t he) fun h => hneq 1 1 (by rw [P.target, Q.target, h])

private theorem sbtw_arg_end_of_disjoint_annular_paths {a b : Fin 3 → ℂ} {r R : ℝ}
    (p : ∀ i, Path (a i) (b i)) (hr : 0 < r) (hrR : r < R)
    (ha : ∀ i, ‖a i‖ = r) (hb : ∀ i, ‖b i‖ = R)
    (hp : ∀ i (t : unitInterval), t ≠ 0 → t ≠ 1 → ‖p i t‖ ∈ Set.Ioo r R)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, p i s ≠ p j t)
    (hstart : sbtw ((a 0).arg : Real.Angle) ((a 1).arg : Real.Angle)
      ((a 2).arg : Real.Angle)) :
    sbtw ((b 0).arg : Real.Angle) ((b 1).arg : Real.Angle) ((b 2).arg : Real.Angle) := by
  let α := (a 0).arg
  let β := toIcoMod Real.two_pi_pos α (a 1).arg
  let γ := toIcoMod Real.two_pi_pos α (a 2).arg
  have hβ := toIcoMod_mem_Ico Real.two_pi_pos α (a 1).arg
  have hγ := toIcoMod_mem_Ico Real.two_pi_pos α (a 2).arg
  have horder : sbtw (α : Real.Angle) (β : Real.Angle) (γ : Real.Angle) := by
    simpa only [α, β, γ, Real.Angle.coe_toIcoMod] using hstart
  have hαβ : α < β := hβ.1.lt_of_ne fun he => sbtw_irrefl_left (he ▸ horder)
  have hβγ : β < γ := (sbtw_angle_cut_iff_lt ⟨hαβ, hβ.2⟩
    ⟨hγ.1.lt_of_ne fun he => sbtw_irrefl_left_right (he ▸ horder), hγ.2⟩).mp horder
  let θ : Fin 3 → ℝ := ![α, β, γ]
  choose f hf₀ hf using fun i => exists_logLift_from_angle (p i) (θ := θ i) (fun t =>
    norm_pos_iff.mp <| if h₀ : t = 0 then by simpa only [h₀, (p i).source, ha i] using hr
      else if h₁ : t = 1 then by simpa only [h₁, (p i).target, hb i] using hr.trans hrR
      else hr.trans (hp i t h₀ h₁).1)
    (by fin_cases i <;> simp [θ, α, β, γ, Real.Angle.coe_toIcoMod])
  have step (i j : Fin 3) (hij : i ≠ j) := im_lt_at_end_of_disjoint_annular_lifts (p i) (p j)
    (ha i) (hb i) (ha j) (hb j) hrR (hp i) (hp j) (hdisj i j hij) (f i)
  have harg (i : Fin 3) : ((f i 1).im : Real.Angle) = (b i).arg := by
    rw [← (p i).target, ← hf i 1, Complex.arg_exp, Real.Angle.coe_toIocMod]
  simpa only [harg] using sbtw_angle_of_lt_of_span_lt
    (step 0 1 (by decide) (f 1) (hf 0) (hf 1) (by simpa [hf₀, θ] using hαβ))
    (step 1 2 (by decide) (f 2) (hf 1) (hf 2) (by simpa [hf₀, θ] using hβγ))
    (by
      simpa [sub_lt_iff_lt_add'] using step 2 0 (by decide)
        ⟨fun t => f 0 t + (((2 * Real.pi : ℝ) : ℂ) * Complex.I),
          (f 0).continuous.add continuous_const⟩
        (hf 2) (fun t => by simp [Complex.exp_add, Complex.exp_two_pi_mul_I, hf])
        (by simpa [hf₀, θ] using hγ.2))

/-- Three disjoint paths running through a concentric annulus preserve the strict
counterclockwise order of their endpoints. The annulus is centered at the origin
and the interior of each path stays strictly between its boundary circles. -/
theorem sbtw_arg_ends_iff_of_disjoint_annular_paths {a b : Fin 3 → ℂ} {r R : ℝ}
    (p : ∀ i, Path (a i) (b i)) (hr : 0 < r) (hrR : r < R)
    (ha : ∀ i, ‖a i‖ = r) (hb : ∀ i, ‖b i‖ = R)
    (hp : ∀ i (t : unitInterval), t ≠ 0 → t ≠ 1 → ‖p i t‖ ∈ Set.Ioo r R)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, p i s ≠ p j t) :
    sbtw ((a 0).arg : Real.Angle) ((a 1).arg : Real.Angle) ((a 2).arg : Real.Angle) ↔
      sbtw ((b 0).arg : Real.Angle) ((b 1).arg : Real.Angle) ((b 2).arg : Real.Angle) :=
  ⟨sbtw_arg_end_of_disjoint_annular_paths p hr hrR ha hb hp hdisj, fun h => by_contra fun hn =>
    have hinj : Function.Injective (fun i => ((a i).arg : Real.Angle)) := fun i j he =>
      by_contra fun hij => hdisj i j hij 0 0 <| by
        rw [(p i).source, (p j).source, ← norm_mul_circle_exp_of_angle (a := (a i).arg) rfl,
          ← norm_mul_circle_exp_of_angle (a := (a j).arg) rfl, ha i, ha j,
          Complex.arg_coe_angle_eq_iff.mp he]
    h.not_sbtw <| sbtw_arg_end_of_disjoint_annular_paths (fun i => p i.rev) hr hrR
      (fun i => ha i.rev) (fun i => hb i.rev) (fun i => hp i.rev)
      (fun i j hij => hdisj i.rev j.rev (Fin.rev_involutive.injective.ne hij))
      (sbtw_iff_not_btw.mpr fun he => by
        rcases he.antisymm (btw_iff_not_sbtw.mpr hn) with h01 | h12 | h20 <;>
          exact absurd (hinj ‹_›) (by decide))⟩

/-- On three paths that meet only at their common source, the last contacts
with an inner circle have the same order as the first contacts with an outer
circle whenever the inner contacts precede the outer ones. -/
theorem sbtw_arg_last_contacts_iff_first_contacts {z : ℂ} {b : Fin 3 → ℂ} {r R : ℝ}
    (p : ∀ i, Path z (b i)) (hr : 0 < r) (hrR : r < R) (t v : Fin 3 → unitInterval)
    (htv : ∀ i, t i < v i)
    (ht : ∀ i, dist (p i (t i)) z = r) (hv : ∀ i, dist (p i (v i)) z = R)
    (hpost : ∀ i (u : unitInterval), t i < u → r < dist (p i u) z)
    (hpre : ∀ i (u : unitInterval), u < v i → dist (p i u) z < R)
    (hdisj : ∀ i j, i ≠ j → ∀ (s u : unitInterval), s ≠ 0 → u ≠ 0 → p i s ≠ p j u) :
    sbtw ((p 0 (t 0) - z).arg : Real.Angle) ((p 1 (t 1) - z).arg : Real.Angle)
      ((p 2 (t 2) - z).arg : Real.Angle) ↔
    sbtw ((p 0 (v 0) - z).arg : Real.Angle) ((p 1 (v 1) - z).arg : Real.Angle)
      ((p 2 (v 2) - z).arg : Real.Angle) := by
  have ht₀ (i : Fin 3) : t i ≠ 0 := fun he =>
    hr.ne' <| by simpa only [he, (p i).source, dist_self] using (ht i).symm
  refine sbtw_arg_ends_iff_of_disjoint_annular_paths
    (fun i => ((p i).subpath (t i) (v i)).map (continuous_id.sub (continuous_const (y := z))))
    hr hrR (fun i => (dist_eq_norm _ _).symm.trans (ht i))
    (fun i => (dist_eq_norm _ _).symm.trans (hv i))
    (fun i u hu₀ hu₁ => (dist_eq_norm (p i (Set.Icc.convexComb (t i) (v i) u)) z).symm ▸
      ⟨hpost i _ ((Set.Icc.convexComb_zero (t i) (v i)).symm.trans_lt
          (Set.Icc.strictMono_convexComb (htv i) (bot_lt_iff_ne_bot.mpr hu₀))),
        hpre i _ ((Set.Icc.strictMono_convexComb (htv i)
          (lt_top_iff_ne_top.mpr hu₁)).trans_eq (Set.Icc.convexComb_one (t i) (v i)))⟩)
    fun i j he s u h =>
      have hne (a : Fin 3) (x : unitInterval) : Set.Icc.convexComb (t a) (v a) x ≠ 0 := fun h0 =>
        ht₀ a (le_antisymm (h0 ▸ Set.Icc.le_convexComb (htv a).le x) (t a).property.1)
      hdisj i j he _ _ (hne i s) (hne j u) (sub_left_injective h)

/-- The strict angular order of the last contacts of three outgoing paths is
constant for sufficiently small circles. The reference points are their first
contacts with a fixed outer circle. The paths can return across that circle later. -/
theorem exists_stable_sbtw_last_contacts {b : Fin 3 → ℂ} {R : ℝ}
    (p : ∀ i, Path 0 (b i)) (hR : 0 < R) (hfar : ∀ i, R < ‖b i‖)
    (hnz : ∀ i (t : unitInterval), t ≠ 0 → p i t ≠ 0)
    (hdisj : ∀ i j, i ≠ j → ∀ (s t : unitInterval), s ≠ 0 → t ≠ 0 → p i s ≠ p j t) :
    ∃ (δ : ℝ) (v : Fin 3 → unitInterval), 0 < δ ∧ (∀ i, ‖p i (v i)‖ = R) ∧
      ∀ {r : ℝ}, 0 < r → r < δ → ∀ t : Fin 3 → unitInterval,
        (∀ i, ‖p i (t i)‖ = r) →
        (∀ i (u : unitInterval), t i < u → r < ‖p i u‖) →
        (sbtw ((p 0 (t 0)).arg : Real.Angle) ((p 1 (t 1)).arg : Real.Angle)
          ((p 2 (t 2)).arg : Real.Angle) ↔
        sbtw ((p 0 (v 0)).arg : Real.Angle) ((p 1 (v 1)).arg : Real.Angle)
          ((p 2 (v 2)).arg : Real.Angle)) := by
  choose v hv₀ hv hpre using fun i => (p i).exists_first_sphere_contact (c := (0 : ℂ))
    (by simpa only [dist_self] using hR) (by simpa only [dist_zero_right] using (hfar i).le)
  have htail (i : Fin 3) : ∃ m : ℝ, 0 < m ∧ ∀ u : unitInterval, v i ≤ u → m ≤ ‖p i u‖ :=
    let ⟨w, hw, hmin⟩ := (isCompact_Icc (a := v i) (b := (1 : unitInterval))).exists_isMinOn
      ⟨v i, ⟨le_rfl, (v i).property.2⟩⟩ (p i).continuous.norm.continuousOn
    ⟨‖p i w‖, norm_pos_iff.mpr (hnz i w fun h =>
      hv₀ i (le_antisymm (h ▸ hw.1) (v i).property.1)), fun u hu => hmin ⟨hu, u.property.2⟩⟩
  choose m hm₀ hm using htail
  let δ := Finset.univ.inf' Finset.univ_nonempty m
  refine ⟨δ, v, (Finset.lt_inf'_iff _).mpr fun i _ => hm₀ i,
    fun i => (dist_zero_right _).symm.trans (hv i), fun {r} hr hrδ t ht hpost => by
      simpa only [sub_zero] using sbtw_arg_last_contacts_iff_first_contacts p hr
        (hrδ.trans_le ((Finset.inf'_le m (Finset.mem_univ 0)).trans ((hm 0 (v 0) le_rfl).trans_eq
          ((dist_zero_right _).symm.trans (hv 0)))))
        t v (fun i => lt_of_not_ge fun h =>
          (hrδ.trans_le ((Finset.inf'_le m (Finset.mem_univ i)).trans (hm i (t i) h))).ne' (ht i))
        (fun i => (dist_zero_right _).trans (ht i)) hv
        (fun i u hu => (hpost i u hu).trans_eq (dist_zero_right _).symm) hpre hdisj⟩

end Cslib.Polygonal

/-! ### Polygonal spokes through an annulus -/

namespace Cslib.Polygonal

open AffineMap Set

/-- Connect the center to matching outer ports along prescribed inner rays. Each route is
simple, meets the complement of the open outer disk only at its finish, and shares only
its start with any other route in the family. -/
theorem exists_annular_spokes (n : ℕ) (z : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p q : Fin (n + 1) → ℂ) (hp : ∀ i, ‖p i - z‖ = r) (hq : ∀ i, ‖q i - z‖ = R)
    (hp' : Function.Injective (fun i => ((p i - z).arg : Real.Angle)))
    (hq' : Function.Injective (fun i => ((q i - z).arg : Real.Angle)))
    (hpo : ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → i ≠ j →
      (sbtw ((p (Fin.last n) - z).arg : Real.Angle) ((p i - z).arg : Real.Angle)
        ((p j - z).arg : Real.Angle) ↔ j.val < i.val))
    (hqo : ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → i ≠ j →
      (sbtw ((q (Fin.last n) - z).arg : Real.Angle) ((q i - z).arg : Real.Angle)
        ((q j - z).arg : Real.Angle) ↔ j.val < i.val)) :
    ∃ T : Fin (n + 1) → Route,
      (∀ i, (T i).start = z ∧ (T i).finish = q i ∧ (T i).germ false = p i - z ∧
        (T i).IsSimple ∧ (T i).support \ Metric.ball z R = {q i}) ∧
      Pairwise (fun i j => (T i).support ∩ (T j).support = {z}) := by
  obtain ⟨γ, hcont, hlip, hstart, hfinish, hnorm, hinj⟩ :=
    exists_annular_paths n z hr hrR p q hp hq hp' hq' hpo hqo
  obtain ⟨m, hchord, hpair⟩ := ((Filter.eventually_all.mpr fun i =>
    (hlip i).elim fun _ hK => Route.eventually_sampled_outward (γ i) z hK hr hrR (hnorm i)).and
    (Route.eventually_pairwise_disjoint_sampled γ (fun i => (hcont i).continuousOn)
      fun i j hij => Set.disjoint_left.mpr fun _ ⟨s, hs, hx⟩ ⟨t, ht, heq⟩ =>
        hij (congrArg Prod.fst (hinj hs ht (hx.trans heq.symm) : (i, s) = (j, t))))).exists
  let P (i : Fin (n + 1)) := Route.sampled (γ i) m
  have hPs (i) : (P i).start = p i := (Route.sampled_start (γ i) m).trans (hstart i)
  have hPf (i) : (P i).finish = q i := (Route.sampled_finish (γ i) m).trans (hfinish i)
  have hport (i) : p i ∈ Metric.sphere z r := by simpa [Metric.mem_sphere, dist_eq_norm] using hp i
  have hpinj : Function.Injective p :=
    @Function.Injective.of_comp _ _ _ (fun x : ℂ => ((x - z).arg : Real.Angle)) p hp'
  have hseg (i) {x : ℂ} (hx : x ∈ segment ℝ z (p i)) : ‖x - z‖ ≤ r := dist_eq_norm x z ▸
    (convex_closedBall z r).segment_subset (Metric.mem_closedBall_self hr.le)
      (Metric.sphere_subset_closedBall (hport i)) hx
  have hout (i) := (P i).norm_eval_lt_iff_position_lt_of_outward z (hchord i)
  have hmeet {i j k} {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (heq : lineMap z (p j) s = (P i).eval k t) : (s = 1 ∧ (P i).AtEnd k t false) ∧ p j = p i :=
    have h0 : (P i).AtEnd k t false := by_contra fun hn =>
      (heq ▸ hseg j (lineMap_mem_segment ℝ _ _ hs)).not_gt <| by
        simpa only [((P i).eval_zero 0).trans (hPs i), hp] using
          (hout i 0 k 0 t ⟨le_rfl, zero_le_one⟩ ht).mpr
            (by simpa [Route.position] using ((P i).position_mem k ht).1.lt_of_ne' hn)
    have hpi := ((P i).at_eq_start k ht h0).trans (hPs i)
    have hs1 := lineMap_sphere_parameter (Metric.mem_ball_self hr) (hport j) hs
      (by rw [heq, hpi, Metric.mem_sphere, dist_eq_norm, hp])
    ⟨⟨hs1, h0⟩, by simpa only [hs1, lineMap_apply_one] using heq.trans hpi⟩
  have hTs (i) := hPs i ▸ Route.support_prepend z (P i)
  have hray {i j} (hij : i ≠ j) {x} (hx : x ∈ (P i).support) (hs : x ∈ segment ℝ z (p j)) : False :=
    let ⟨_, _, ht, hk⟩ := ((P i).mem_support_iff x).mp hx
    let ⟨_, hs', he⟩ := segment_eq_image_lineMap ℝ z (p j) ▸ hs
    hij (hpinj (hmeet hs' ht (he.trans hk.symm)).2).symm
  refine ⟨fun i => Route.prepend z (P i), fun i => ⟨rfl,
    (Route.endpoint_prepend z (P i) true).trans (hPf i), by simp [Route.germ_prepend, hPs],
    ((P i).isSimple_of_outward z (hchord i)).prepend
      (fun h => hr.ne (by simpa [← hPs i, h] using hp i))
      fun _ _ _ hs ht heq => .inl (hmeet hs ht (hPs i ▸ heq)).1,
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨(hTs i).symm ▸ .inl (hPf i ▸ (P i).point_mem_support _),
        by simp [Metric.mem_ball, dist_eq_norm, hq]⟩, fun x ⟨hx, hxR⟩ =>
      have hxR : R ≤ ‖x - z‖ := not_lt.mp (dist_eq_norm x z ▸ hxR)
      (hTs i ▸ hx).elim (fun hp' => let ⟨k, _, ht, heq⟩ := ((P i).mem_support_iff x).mp hp'
        heq.symm.trans (((P i).at_eq_finish k ht (by_contra fun hn => (heq.symm ▸ hxR).not_gt <|
          by simpa only [((P i).eval_one (Fin.last _)).trans
              ((congrArg (P i).point (Fin.succ_last _)).trans (hPf i)), hq] using
            (hout i k (Fin.last _) _ 1 ht ⟨zero_le_one, le_rfl⟩).mpr (by
              simpa [Route.position, Route.segments] using
                ((P i).position_mem k ht).2.lt_of_ne hn))).trans (hPf i)))
        fun hs => (hrR.not_ge (hxR.trans (hseg i hs))).elim⟩⟩,
    fun i j hij => Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨(hTs i).symm ▸ .inr (left_mem_segment ℝ _ _),
        (hTs j).symm ▸ .inr (left_mem_segment ℝ _ _)⟩, fun x ⟨hi, hj⟩ => by
        rcases hTs i ▸ hi with hi | hi <;> rcases hTs j ▸ hj with hj | hj
        exacts [(Set.disjoint_left.mp (hpair hij) hi hj).elim, (hray hij hi hj).elim,
          (hray hij.symm hj hi).elim,
          let ⟨_, hs, heqs⟩ := segment_eq_image_lineMap ℝ z (p i) ▸ hi
          let ⟨_, ht, heqt⟩ := segment_eq_image_lineMap ℝ z (p j) ▸ hj
          by simpa only [(fan_contact (Metric.mem_ball_self hr) (hport i) (hport j)
            (hpinj.ne hij) hs ht (heqs.trans heqt.symm)).1, lineMap_apply_zero] using heqs.symm]⟩⟩

end Cslib.Polygonal
