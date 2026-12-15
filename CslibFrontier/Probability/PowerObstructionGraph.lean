/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.OrbitPlacement
public import CslibFrontier.Foundations.Geometry.CAT0.PowerObstruction
public import CslibFrontier.Foundations.Geometry.CAT0.Smoothing
import CslibFrontier.Foundations.Geometry.CAT0.GridLawIter
import CslibFrontier.Foundations.Analysis.PositiveLinearMap.RootMeanSquare

/-!
# The graph obstruction on power-realizable tables

**[OpenAI2026HamiltonianPermanent, Lemma 6.3].** Smoothing a placement of words by resampling
(`Cslib.CAT0.Smoothing.smooth`) does not increase the mean squares of its one-coordinate profiles
(`Cslib.CAT0.GridLaw.profE_energy_smooth_le`, `Cslib.CAT0.GridLaw.V_one_smooth_le`), bounds
their `(2 + η)`-th moments (`Cslib.CAT0.GridLaw.profE_moment_smooth_le`) and keeps most of the pair
variance (`Cslib.CAT0.GridLaw.sqrt_pv_univ_le_smooth`).

Combining these with the entropy argument on rotation orbits
(`Cslib.RotationOrbit.exists_large_ratio`), the energies of rotation-invariant lifts
(`Cslib.RotationOrbit.walkEnergy_eq_coordEnergy`) and the obstruction for placements
(`Cslib.CAT0.GridLaw.false_of_placements`) proves the graph obstruction used in Lemma 6.3
(`Cslib.CAT0.GridLaw.false_of_graphs`): in a family of Hadamard spaces without ports, no family
of connected `D`-regular multigraphs of unbounded order has a common comparison between pair
variance and mean squared arc length on all power-realizable and all Euclidean tables. The paper
obtains the Euclidean comparison by superposing expanders [HLW]; here it is a hypothesis on the
graphs.

## Main results

* `Cslib.CAT0.GridLaw.profE_energy_smooth_le`, `Cslib.CAT0.GridLaw.V_one_smooth_le`,
  `Cslib.CAT0.GridLaw.profE_moment_smooth_le`, `Cslib.CAT0.GridLaw.sqrt_pv_univ_le_smooth`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.Probability
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

open Cslib.RotationOrbit Cslib.CAT0.Smoothing

variable {p : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {M : HadamardClass} {Y : Type} [MetricSpace Y] [CompleteCAT0Space Y] (hY : M.Mem Y)
  {K K' : ℕ}

omit [DecidableEq A] [Nonempty A] in
/-- **Smoothing does not increase weighted mean squares of profiles.** -/
theorem profE_energy_smooth_le (hK' : 0 < K') (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b)
    (f : (Fin p → A) → Y) :
    (single hY (smooth K K' f)).profE (profEnergy w) ≤ (single hY f).profE (profEnergy w) := by
  rw [profE_single, profE_single]
  refine Finset.expect_le_expect fun i _ => ?_
  simp only [profEnergy, Finset.expect_sum_comm, ← Finset.mul_expect]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left
      (expect_dist_smooth_update_sq_le (K := K) (K' := K') (by omega) f i a b) (hw a b)

omit [DecidableEq A] [Nonempty A] in
/-- **Smoothing does not increase `V₁`.** -/
theorem V_one_smooth_le (hK' : 0 < K') (f : (Fin p → A) → Y) :
    (single hY (smooth K K' f)).V 1 ≤ (single hY f).V 1 := by
  rw [V_one_eq_profE, V_one_eq_profE, profE_single, profE_single]
  refine Finset.expect_le_expect fun i _ => ?_
  rw [Finset.expect_comm, Finset.expect_comm (s := univ) (t := univ)
    (f := fun x a => 𝔼 b, prof f i x a b ^ 2)]
  refine Finset.expect_le_expect fun a _ => ?_
  rw [Finset.expect_comm, Finset.expect_comm (s := univ) (t := univ)
    (f := fun x b => prof f i x a b ^ 2)]
  exact Finset.expect_le_expect fun b _ =>
    expect_dist_smooth_update_sq_le (K := K) (K' := K') (by omega) f i a b

omit [DecidableEq A] [Nonempty A] in
/-- **Moments of the smoothed profiles.** -/
theorem profE_moment_smooth_le (hK' : 0 < K') {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : keep A K K' ^ 2 * (1 + η * (2 + keep A K K' * ((Fintype.card A : ℝ) - 1))) ≤
      1 + η / 2) (f : (Fin p → A) → Y) :
    (single hY (smooth K K' f)).profE (profMoment (2 + η)) ≤
      𝔼 i, ∑ a, ∑ b, (𝔼 x, prof f i x a b ^ 2) ^ ((2 + η) / 2) := by
  rw [profE_single]
  refine Finset.expect_le_expect fun i _ => ?_
  simp only [profMoment, Finset.expect_sum_comm]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    expect_dist_smooth_update_rpow_le (K := K) (K' := K') (by omega) hη0 hη1 hη f i a b

omit [DecidableEq A] [Fintype A] [Nonempty A] in
theorem pv_univ_eq {Z : Type*} [MetricSpace Z] [Fintype A] (f : (Fin p → A) → Z) :
    pv f univ = 𝔼 x, 𝔼 y, dist (f x) (f y) ^ 2 := by
  unfold pv; simp [Finset.piecewise_univ]

omit [DecidableEq A] in
/-- **Smoothing keeps most of the pair variance of all coordinates.** -/
theorem sqrt_pv_univ_le_smooth (hK' : 0 < K') (f : (Fin p → A) → Y) :
    √(pv f univ) ≤ √(pv (smooth K K' f) univ) +
      2 * √((1 - keep A K K') * ∑ i, pv f {i}) := by
  rw [pv_univ_eq, pv_univ_eq]
  simp only [pv_singleton]
  let f' := smooth K K' f
  let Λ : ((Fin p → A) × (Fin p → A) → ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun F => 𝔼 x, 𝔼 y, F (x, y)
      map_add' := fun _ _ => by simp only [Pi.add_apply, Finset.expect_add_distrib]
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        ← Finset.mul_expect]
      monotone' := fun _ _ h =>
        Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ }
  have h := PositiveLinearMap.sqrt_map_dist_sq_le Λ (Y := fun _ => Y)
    (fun p => f p.1) (fun p => f p.2) (fun p => f' p.1) (fun p => f' p.2)
  have hdisp := Real.sqrt_le_sqrt
    ((Finset.expect_le_expect fun x _ =>
      dist_smooth_sq_le (K := K) (K' := K') (by omega) f (f x) x).trans
      (expect_dist_resample_sq_le (K := K) (K' := K') (by omega) f))
  refine h.trans (add_le_add_right ?_ _)
  have hΛ (F) : Λ F = 𝔼 x, 𝔼 y, F (x, y) := rfl
  simp only [hΛ, Finset.expect_const Finset.univ_nonempty, two_mul]
  exact add_le_add hdisp hdisp

/-! ### Rescaling -/

section Scale

variable {Z Z' : Type*} [MetricSpace Z] [MetricSpace Z'] {φ : Z → Z'} {c : ℝ}

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem pv_comp_scale [Fintype A] (hφ : ∀ a b, dist (φ a) (φ b) = c * dist a b)
    (f : (Fin p → A) → Z) (S : Finset (Fin p)) : pv (φ ∘ f) S = c ^ 2 * pv f S := by
  unfold pv
  simp only [Function.comp_apply, hφ, mul_pow, ← Finset.mul_expect]

omit [DecidableEq A] [Nonempty A] in
theorem coordEnergy_comp_scale {Dg : Type} [Fintype Dg] (G : RotationMap A Dg)
    (hφ : ∀ a b, dist (φ a) (φ b) = c * dist a b) (f : (Fin p → A) → Z) (i : Fin p) :
    coordEnergy G (φ ∘ f) i = c ^ 2 * coordEnergy G f i := by
  unfold coordEnergy
  simp only [Function.comp_apply, hφ, mul_pow, ← Finset.mul_expect]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem prof_comp_scale (hφ : ∀ a b, dist (φ a) (φ b) = c * dist a b)
    (f : (Fin p → A) → Z) (i : Fin p) (x : Fin p → A) (a b : A) :
    prof (φ ∘ f) i x a b = c * prof f i x a b := by
  simp only [prof, Function.comp_apply, hφ]

end Scale

omit [DecidableEq A] in
/-- Rescale an orbit placement with a strict energy gap so that every coordinate
has unit energy. The gap excludes the constant case, even before rescaling. -/
private theorem normalized_placement [NeZero p] {Dg : Type} [Fintype Dg] [Nonempty Dg]
    (G : RotationMap A Dg) (hG : G.toSimpleGraph.Connected) (hy : M.Mem Y)
    (g : Orbit p A → Y) {h : ℝ} (hg : p * h * walkEnergy G g < indepEnergy g) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : M.Mem Z) (f : (Fin p → A) → Z),
      (∀ i, coordEnergy G f i = 1) ∧ p * h < pv f univ := by
  set f : (Fin p → A) → Y := fun x => g (RotationOrbit.mk x)
  set E := walkEnergy G g
  have hE : ∀ i, coordEnergy G f i = E := fun i => (walkEnergy_eq_coordEnergy G g i).symm
  have hpvf : pv f univ = indepEnergy g := by rw [pv_univ_eq, indepEnergy_eq]
  rw [← hpvf] at hg
  -- Zero walk energy would make every coordinate constant.
  have hE0 : 0 < E := by
    have nonneg : 0 ≤ E := by unfold E walkEnergy; positivity
    refine nonneg.lt_of_ne fun hz => ?_
    rw [← hz, mul_zero] at hg
    refine hg.not_ge ((pv_le_sum_pv_singleton f univ).trans (Finset.sum_nonpos fun i _ => ?_))
    exact (pv_singleton_le G hG f i).trans (by rw [hE, ← hz, mul_zero])
  -- rescale to unit energy
  set c := 1 / √E
  have hc : 0 < c := by positivity
  have : Fact (0 < c) := ⟨hc⟩
  set Y' := Rescaled c (Y)
  have hY' : M.Mem Y' := M.rescale _ c hy
  set f' : (Fin p → A) → Y' := Rescaled.of ∘ f
  have hφ : ∀ a b : Y, dist (Rescaled.of a : Y') (Rescaled.of b) = c * dist a b :=
    fun a b => Rescaled.dist_of a b
  have hc2 : c ^ 2 * E = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hE0.le, div_mul_cancel₀ _ hE0.ne']
  refine ⟨Y', inferInstance, hY', f', ?_, ?_⟩
  · intro i
    rw [coordEnergy_comp_scale G hφ, hE, hc2]
  · rw [pv_comp_scale hφ]
    calc
      _ = c ^ 2 * (p * h * E) := by rw [mul_left_comm, hc2, mul_one]
      _ < _ := mul_lt_mul_of_pos_left hg (by positivity)

/-! ### Lemma 6.3 -/

/-- **Graph obstruction in Lemma 6.3** [OpenAI2026HamiltonianPermanent]. Let a family have no
ports. Then no family of connected `D`-regular multigraphs of unbounded order has a common
comparison `V ≤ b E` of the pair variance and the mean squared arc length on all power-realizable
tables and all Euclidean tables of its vertices. -/
theorem false_of_graphs {ι : Type*} (X : ι → Type) [∀ i, MetricSpace (X i)]
    (hmem : ∀ i, M.Mem (X i)) (hno : ¬RotationMap.HasPorts X) {Dg : Type} [Fintype Dg]
    [Nonempty Dg] {b : ℝ} (hb : 0 ≤ b)
    (fam : ∀ N : ℕ, ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (G : RotationMap A Dg), N ≤ Fintype.card A ∧ G.toSimpleGraph.Connected ∧
        (∀ ρ : A → A → ℝ, M.PowerRealizable ρ → (∀ a c, 0 ≤ ρ a c) →
          profVar ρ ≤ b * profEnergy (energyW G) ρ) ∧
        ∀ v : A → EuclideanSpace ℝ (A × A), profVar (fun a c => ‖v c - v a‖) ≤
          b * profEnergy (energyW G) fun a c => ‖v c - v a‖) :
    False := by
  have hcat : ∀ i, CompleteCAT0Space (X i) := fun i => M.cat0 _ (hmem i)
  set L := Real.logb 2 (Fintype.card Dg + 1)
  have hL1 : 1 ≤ L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    have : (1 : ℝ) ≤ Fintype.card Dg := by exact_mod_cast Fintype.card_pos
    linarith
  have hC₂ : (0 : ℝ) < C₂ := by norm_num
  set T₀ : ℝ := max (16 * C₂ * (2 + L)) ((b + 2) * (8 * C₂ * (1 + L) * 16))
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ T₀)
  obtain ⟨A, _, _, _, G, hNA, hG, hpow, heuc⟩ := fam N
  set n := (Fintype.card A : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  set ℓ := Real.logb 2 n
  have hℓ : T₀ ≤ ℓ := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact hN.trans (Nat.cast_le.mpr hNA)
  obtain ⟨hsize, hmargin⟩ := max_le_iff.mp hℓ
  set c₃ : ℝ := n ^ 3 * Fintype.card Dg
  have hc₃ : 0 < c₃ := by positivity
  set h₀ := ℓ / (8 * C₂ * (1 + L))
  have budget : b + 2 ≤ h₀ / 16 := by
    unfold h₀
    rw [div_div, le_div_iff₀ (by positivity)]
    exact hmargin
  have hh₀ : 0 < h₀ := by linarith only [budget, hb]
  -- the resampling parameters
  obtain ⟨K, hK⟩ := exists_nat_ge (16 * c₃ * n / h₀)
  set keep := keep A K 1
  have hkeep1 : keep < 1 := by
    simp only [keep, Smoothing.keep, Nat.cast_one, one_mul]
    rw [div_lt_one (by positivity)]
    linarith
  have hkeep0 : 0 ≤ keep := Smoothing.keep_nonneg K 1
  have h1keep : (1 - keep) * c₃ ≤ h₀ / 16 := by
    have e : 1 - keep = n / (K + n) := by
      simp only [keep, Smoothing.keep, Nat.cast_one, one_mul]
      field_simp; ring
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hh₀] at hK
    linarith only [hK, mul_nonneg hh₀.le (by positivity : 0 ≤ n)]
  set η := (1 - keep ^ 2) / (2 + keep * (n - 1))
  have hB : 1 ≤ 2 + keep * (n - 1) := by
    linarith only [mul_nonneg hkeep0 (sub_nonneg.mpr hn1)]
  have hη0 : 0 < η :=
    div_pos (sub_pos.mpr (pow_lt_one₀ hkeep0 hkeep1 (by decide))) (zero_lt_one.trans_le hB)
  have hη1 : η ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le hB)).mpr ((sub_le_self _ (sq_nonneg _)).trans hB)
  have hηc : keep ^ 2 * (1 + η * (2 + keep * (n - 1))) ≤ 1 + η / 2 := by
    have : η * (2 + keep * (n - 1)) = 1 - keep ^ 2 :=
      div_mul_cancel₀ _ (zero_lt_one.trans_le hB).ne'
    rw [this]
    linarith only [sq_nonneg (1 - keep ^ 2), hη0]
  set Mq : ℝ := n ^ 2 * c₃ ^ ((2 + η) / 2)
  have hMq : 0 ≤ Mq := by positivity
  set R := (Mq + 1) ^ (1 / η)
  have hR : 0 < R := by positivity
  have hRη : R ^ (2 + η - 2) = Mq + 1 := by
    rw [add_sub_cancel_left, ← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne',
      Real.rpow_one]
  have hp : b * 1 + 1 + Mq / R ^ (2 + η - 2) < h₀ / 4 / 4 := by
    rw [hRη]
    have : Mq / (Mq + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
    linarith only [this, budget]
  -- the placements
  refine false_of_placements (M := M) (energyW G) (energyW_nonneg G) (C₀ := b) (κ := 1)
    (R := R) (q := 2 + η) (h := h₀ / 4) (C := c₃) (E₀ := 1) (Mq := Mq) hb one_pos hR
    (by linarith) hc₃.le (by positivity) hp (fun p hp0 => ?_) (fun ρ hρ => hpow ρ hρ hρ.nonneg) heuc
  have : NeZero p := ⟨hp0.ne'⟩
  obtain ⟨k, g, hg⟩ := exists_large_ratio (p := p) G hno hsize
  rw [mul_div_assoc] at hg
  obtain ⟨Y', _, hY', f', hE', hpv'⟩ :=
    normalized_placement (h := h₀) G hG (hmem k) g hg
  have : CompleteCAT0Space Y' := M.cat0 _ hY'
  have singletons (i : Fin p) : pv f' {i} ≤ c₃ := by
    simpa only [hE', mul_one] using pv_singleton_le G hG f' i
  -- smooth
  refine ⟨Y', inferInstance, hY', Smoothing.smooth K 1 f', ?_, ?_, ?_, ?_⟩
  · -- the pair variance
    have hs := sqrt_pv_univ_le_smooth (K := K) one_pos f'
    have hd : (1 - keep) * ∑ i, pv f' {i} ≤ p * h₀ / 16 := by
      calc
        _ ≤ (1 - keep) * ∑ _ : Fin p, c₃ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => singletons i)
            (sub_nonneg.mpr hkeep1.le)
        _ = p * ((1 - keep) * c₃) := by simp [mul_left_comm]
        _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1keep (by positivity)
    have hsd : √((1 - keep) * ∑ i, pv f' {i}) ≤ √(p * h₀) / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt (by positivity)]
      norm_num
      exact hd
    rw [← Real.sqrt_le_sqrt_iff (pv_nonneg _ _), ← mul_div_assoc,
      Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [hs, Real.sqrt_le_sqrt hpv'.le, hsd]
  · -- `V₁`
    refine (V_one_smooth_le hY' one_pos f').trans ?_
    rw [V_one_eq_profE, profE_single]
    exact Finset.expect_le Finset.univ_nonempty fun i _ => by
      simpa only [pv_singleton_eq] using singletons i
  · -- the energy
    refine (profE_energy_smooth_le hY' one_pos (energyW G) (energyW_nonneg G) f').trans
      (le_of_eq ?_)
    rw [profE_energy_single G hY' f']
    simp only [hE', Finset.expect_const univ_nonempty]
  · -- the moments
    refine (profE_moment_smooth_le hY' one_pos hη0.le hη1 hηc f').trans ?_
    calc 𝔼 i, ∑ a, ∑ b, (𝔼 x, prof f' i x a b ^ 2) ^ ((2 + η) / 2)
        ≤ 𝔼 _i : Fin p, ∑ _a : A, ∑ _b : A, c₃ ^ ((2 + η) / 2) := by
          refine Finset.expect_le_expect fun i _ => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => Real.rpow_le_rpow
              (Finset.expect_nonneg fun _ _ => sq_nonneg _) ?_ (by linarith)
          simpa only [hE', mul_one] using expect_prof_sq_le G hG f' i a b
      _ = Mq := by
          rw [Finset.expect_const univ_nonempty]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Mq, n]
          ring

end Cslib.CAT0.GridLaw
