/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Probability.Divergence.Gaussian

/-!
# Gaussian noise makes trace laws pairwise close

Let a secret `s` determine the mean `m s j k` of sample `k` of trace `j`, for `N` traces of `d`
samples each, and let every sample carry independent Gaussian noise of variance `v`: the law of
the record is `Measure.pi fun j => Measure.pi fun k => gaussianReal (m s j k) v`, the trace model
of `CslibFrontier.Probability.Distinguishing`. If the noise variance is at least `σ² > 0` and the
mean records of any two secrets differ by at most `E` in squared Euclidean norm, summed over all
samples of all traces, then for every `0 < δ` these laws are `(E / σ² + log (1 / δ), δ)`-pairwise
close (`Cslib.Privacy.pairwiseClose_pi_gaussianReal`). With `N` traces whose means differ by at
most `a` per trace, `E = N a²`, and a uniform secret on `S` is guessed within `q` tries with
probability at most `q · exp (N a² / σ² + log (1 / δ)) / |S| + δ`
(`Cslib.Privacy.sum_inv_card_mul_measure_pi_gaussianReal_mem_le`).

The proof is the Rényi route of order 2 at the measure level.

* *One Gaussian:* the law `𝓝(m₀, v)` has density `f` with respect to `𝓝(m₁, v)`, obtained by
  exponential tilting (`Cslib.Probability.gaussianReal_tilted_mul`), and
  `∫ f² d𝓝(m₁, v) = exp ((m₀ - m₁)² / v)`, from the moment generating function. This is the
  Rényi divergence `D₂ = (m₀ - m₁)² / v` of [Mironov2017, §VI, Proposition 7] at order `α = 2`.
* *Products:* densities and their second moments multiply over independent coordinates
  (`MeasureTheory.Measure.pi_withDensity`, `MeasureTheory.lintegral_fintype_prod_eq_prod`), so the
  record's second moment is `exp (∑ j, ∑ k, (m s j k - m s' j k)² / v)`.
* *Conversion:* if `μ = ν.withDensity f` and `∫ f² dν ≤ exp D`, then
  `μ A ≤ exp (D + log (1 / δ)) · ν A + δ` for every set `A` and `0 < δ`
  (`Cslib.Privacy.measure_le_of_lintegral_sq_le`). This is the conversion from Rényi to
  approximate differential privacy [Mironov2017, §IV, Proposition 3] at order `α = 2`. Mironov
  proves it from the probability-preservation inequality, by Hölder's inequality
  [Mironov2017, Appendix, Proposition 10]; here the pointwise inequality `f ≤ r f² + 1 / r` with
  `r = δ / exp D` gives it in one step.

The analytic Gaussian mechanism [BalleWang2018, Theorem 8] calibrates the noise exactly through
the Gaussian distribution function and gives smaller `ε` for the same `δ`; it is not proved here.
Unlike the classical Gaussian-mechanism theorem [DworkRoth2014, Theorem A.1], the bound here
holds for every `ε` (no restriction to `ε < 1`).

Locators for [Mironov2017] are section and proposition numbers, checked against the CSF 2017
proceedings version (pp. 263–275), where Propositions 3, 7 and 10 are on pp. 267, 270 and 275.

## Main results

* `Cslib.Privacy.measure_le_of_lintegral_sq_le`: Rényi order 2 to `(ε, δ)`, for measures.
* `Cslib.Privacy.withDensity_pi_le_of_lintegral_sq_div_le`: Rényi order 2 to `(ε, δ)`, for
  products of explicit densities (nonnegative numerators, positive references).
* `Cslib.Privacy.pairwiseClose_pi_gaussianReal`: Gaussian trace laws are pairwise close.
* `Cslib.Privacy.sum_inv_card_mul_measure_pi_gaussianReal_mem_le`: the guessing bound for a
  uniform secret observed through `N` Gaussian traces.

## References

* [Mironov2017]
* [DworkRoth2014]
* [BalleWang2018]
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

public section

namespace Cslib.Privacy

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `x ≤ r x² + 1 / r` for `r > 0`, in `ℝ≥0∞`. -/
private theorem le_ofReal_mul_sq_add (x : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    x ≤ ENNReal.ofReal r * x ^ 2 + ENNReal.ofReal (1 / r) := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := sq_nonneg (r * x.toReal - 1)
  have : r * (r * x.toReal ^ 2 + 1 / r) = r ^ 2 * x.toReal ^ 2 + 1 := by field_simp
  nlinarith [ENNReal.toReal_nonneg (a := x)]

/-- **Rényi order 2 to approximate closeness, for measures.** If `μ` has density `f` with respect
to `ν` and `∫ f² dν ≤ exp D`, then `μ A ≤ exp (D + log (1 / δ)) · ν A + δ` for every set `A`
and every `0 < δ`: the case `α = 2` of [Mironov2017, §IV, Proposition 3]. -/
theorem measure_le_of_lintegral_sq_le {μ ν : Measure Ω} {f : Ω → ℝ≥0∞}
    (hμ : μ = ν.withDensity f) {D : ℝ} (hD : ∫⁻ x, f x ^ 2 ∂ν ≤ ENNReal.ofReal (exp D))
    {δ : ℝ} (hδ : 0 < δ) {A : Set Ω} :
    μ A ≤ ENNReal.ofReal (exp (D + log (1 / δ))) * ν A + ENNReal.ofReal δ := by
  obtain ⟨t, hAt, ht, hνt⟩ : ∃ t, A ⊆ t ∧ MeasurableSet t ∧ ν t = ν A :=
    ⟨_, subset_toMeasurable ν A, measurableSet_toMeasurable ν A, measure_toMeasurable A⟩
  set r := δ / exp D
  have hr : 0 < r := by positivity
  have hpt (x : Ω) : t.indicator f x ≤
      ENNReal.ofReal r * f x ^ 2 + ENNReal.ofReal (1 / r) * t.indicator 1 x := by
    by_cases hx : x ∈ t
    · simpa [hx] using le_ofReal_mul_sq_add (f x) hr
    · simp [hx]
  calc μ A ≤ μ t := measure_mono hAt
    _ = ∫⁻ x, t.indicator f x ∂ν := by rw [hμ, withDensity_apply _ ht, lintegral_indicator ht]
    _ ≤ ∫⁻ x, (ENNReal.ofReal r * f x ^ 2 + ENNReal.ofReal (1 / r) * t.indicator 1 x) ∂ν :=
        lintegral_mono hpt
    _ = ENNReal.ofReal r * ∫⁻ x, f x ^ 2 ∂ν + ENNReal.ofReal (1 / r) * ν A := by
        rw [lintegral_add_right _ ((measurable_one.indicator ht).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul _ (measurable_one.indicator ht), lintegral_indicator_one ht, hνt]
    _ ≤ ENNReal.ofReal r * ENNReal.ofReal (exp D) + ENNReal.ofReal (1 / r) * ν A := by gcongr
    _ = ENNReal.ofReal (exp (D + log (1 / δ))) * ν A + ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_mul hr.le, add_comm, exp_add, exp_log (by positivity)]
        congr 2
        · rw [one_div_div, mul_one_div]
        · exact div_mul_cancel₀ δ (exp_pos D).ne'

/-- `∏ q' · (∏ p / ∏ q')² = ∏ (p² / q')` in `ℝ≥0∞`, for `q' > 0`. -/
private theorem ofReal_prod_mul_ofReal_div_sq {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) :
    ENNReal.ofReal (∏ j, q j) * ENNReal.ofReal ((∏ j, p j) / ∏ j, q j) ^ 2 =
      ∏ j, ENNReal.ofReal (p j ^ 2 / q j) := by
  have hpos : 0 < ∏ j, q j := Finset.prod_pos fun j _ => hq j
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => div_nonneg (sq_nonneg _) (hq j).le,
    ← ENNReal.ofReal_pow (div_nonneg (Finset.prod_nonneg fun j _ => hp j) hpos.le),
    ← ENNReal.ofReal_mul hpos.le]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_pow]
  field_simp [hpos.ne']

/-- **Product laws from per-observation Rényi order-2 moments.** If finitely many independent
observations have nonnegative densities `q j` and positive reference densities `q' j` with every
`∫ (q j)² / q' j ≤ exp c`, then `P B ≤ exp (|ι| · c + log (1 / δ)) · P' B + δ`
(`measure_le_of_lintegral_sq_le`). -/
theorem withDensity_pi_le_of_lintegral_sq_div_le {Z ι : Type*} [MeasurableSpace Z] [Fintype ι]
    {ρ : Measure Z} [SigmaFinite ρ] {q q' : ι → Z → ℝ} (hq : ∀ j z, 0 ≤ q j z)
    (hq' : ∀ j z, 0 < q' j z) (hqm : ∀ j, Measurable (q j)) (hqm' : ∀ j, Measurable (q' j))
    {c : ℝ} (hc : ∀ j, ∫⁻ z, ENNReal.ofReal (q j z ^ 2 / q' j z) ∂ρ ≤ ENNReal.ofReal (exp c))
    {δ : ℝ} (hδ : 0 < δ) (B : Set (ι → Z)) :
    ((Measure.pi fun _ => ρ).withDensity fun y => ENNReal.ofReal (∏ j, q j (y j))) B ≤
      ENNReal.ofReal (exp (Fintype.card ι * c + log (1 / δ))) *
        ((Measure.pi fun _ => ρ).withDensity fun y => ENNReal.ofReal (∏ j, q' j (y j))) B +
      ENNReal.ofReal δ := by
  have hPm : Measurable fun y : ι → Z => ENNReal.ofReal (∏ j, q' j (y j)) :=
    (Finset.measurable_prod _ fun j _ => (hqm' j).comp (measurable_pi_apply j)).ennreal_ofReal
  have hhm : Measurable fun y : ι → Z =>
      ENNReal.ofReal ((∏ j, q j (y j)) / ∏ j, q' j (y j)) :=
    ((Finset.measurable_prod _ fun j _ => (hqm j).comp (measurable_pi_apply j)).div
      (Finset.measurable_prod _ fun j _ => (hqm' j).comp (measurable_pi_apply j))).ennreal_ofReal
  have hpos (y : ι → Z) : 0 < ∏ j, q' j (y j) := Finset.prod_pos fun j _ => hq' j (y j)
  refine measure_le_of_lintegral_sq_le (f := fun y =>
    ENNReal.ofReal ((∏ j, q j (y j)) / ∏ j, q' j (y j))) ?_ ?_ hδ
  · rw [← withDensity_mul _ hPm hhm]
    congr 1
    funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hpos y).le, mul_div_cancel₀ _ (hpos y).ne']
  rw [lintegral_withDensity_eq_lintegral_mul _ hPm (hhm.pow_const 2)]
  have hpt (y : ι → Z) :=
    ofReal_prod_mul_ofReal_div_sq (fun j => hq j (y j)) fun j => hq' j (y j)
  simp only [Pi.mul_apply]
  rw [lintegral_congr hpt, lintegral_fintype_prod_eq_prod
    (f := fun j z => ENNReal.ofReal (q j z ^ 2 / q' j z)) fun j =>
    (((hqm j).pow_const 2).div (hqm' j)).ennreal_ofReal]
  calc ∏ j, ∫⁻ z, ENNReal.ofReal (q j z ^ 2 / q' j z) ∂ρ
      ≤ ∏ _j : ι, ENNReal.ofReal (exp c) := Finset.prod_le_prod fun j _ => hc j
    _ = ENNReal.ofReal (exp (Fintype.card ι * c)) := by
        rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (exp_pos _).le,
          ← exp_natCast_mul]

/-- The law `𝓝(m₀, v)` has a density with respect to `𝓝(m₁, v)` whose second moment is
`exp ((m₀ - m₁)² / v)`. -/
private theorem exists_gaussianReal_eq_withDensity (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ gaussianReal m₀ v = (gaussianReal m₁ v).withDensity f ∧
      ∫⁻ x, f x ^ 2 ∂gaussianReal m₁ v = ENNReal.ofReal (exp ((m₀ - m₁) ^ 2 / v)) := by
  set t := (m₀ - m₁) / v
  have ht : (v : ℝ) * t = m₀ - m₁ := by
    simp only [t]
    field_simp
  have hmgf (u : ℝ) : ∫ x, exp (u * x) ∂gaussianReal m₁ v = exp (m₁ * u + v * u ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := m₁) (v := v)) u
  refine ⟨fun x => ENNReal.ofReal (exp (t * x) / exp (m₁ * t + v * t ^ 2 / 2)), by fun_prop, ?_, ?_⟩
  · have hT : gaussianReal m₀ v = (gaussianReal m₁ v).tilted (fun x => t * x) := by
      rw [Cslib.Probability.gaussianReal_tilted_mul _ _ hv]
      congr 1
      linarith
    rw [hT, Measure.tilted, hmgf]
  · have h1 (x : ℝ) : ENNReal.ofReal (exp (t * x) / exp (m₁ * t + v * t ^ 2 / 2)) ^ 2 =
        ENNReal.ofReal (exp (2 * t * x) / exp (m₁ * t + v * t ^ 2 / 2) ^ 2) := by
      rw [← ENNReal.ofReal_pow (div_nonneg (exp_pos _).le (exp_pos _).le), div_pow,
        sq (exp _), ← exp_add]
      ring_nf
    simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_mul_gaussianReal (μ := m₁) (v := v) (2 * t)).div_const _)
      (ae_of_all _ fun x => by positivity), integral_div, hmgf, sq (exp (m₁ * t + v * t ^ 2 / 2)),
      ← exp_add, ← exp_sub]
    congr 2
    rw [← ht]
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    field_simp
    ring

/-- Densities with prescribed second moments multiply over a finite product. -/
private theorem exists_pi_eq_withDensity {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : (i : ι) → Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {c : ι → ℝ}
    (h : ∀ i, ∃ f : X i → ℝ≥0∞, Measurable f ∧ μ i = (ν i).withDensity f ∧
      ∫⁻ x, f x ^ 2 ∂ν i = ENNReal.ofReal (exp (c i))) :
    ∃ f : ((i : ι) → X i) → ℝ≥0∞, Measurable f ∧
      Measure.pi μ = (Measure.pi ν).withDensity f ∧
      ∫⁻ x, f x ^ 2 ∂Measure.pi ν = ENNReal.ofReal (exp (∑ i, c i)) := by
  choose f hf hμ hc using h
  have : ∀ i, SigmaFinite ((ν i).withDensity (f i)) := fun i => hμ i ▸ inferInstance
  refine ⟨fun x => ∏ i, f i (x i),
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i), ?_, ?_⟩
  · rw [← Measure.pi_withDensity hf]
    exact congrArg Measure.pi (funext hμ)
  · simp_rw [← Finset.prod_pow]
    rw [lintegral_fintype_prod_eq_prod fun i => (hf i).pow_const 2, exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
    exact Finset.prod_congr rfl fun i _ => hc i

/-- **Gaussian trace laws are pairwise close.** Let secret `s` give `N` traces of `d` samples with
means `m s j k` and independent Gaussian noise of variance `v ≥ σsq > 0`. If the mean records of
any two secrets differ by at most `E` in squared Euclidean norm over all samples of all traces,
then for every `0 < δ` the laws of the records are `(E / σsq + log (1 / δ), δ)`-pairwise close. -/
theorem pairwiseClose_pi_gaussianReal {S : Type*} {N d : ℕ} (m : S → Fin N → Fin d → ℝ)
    {v : ℝ≥0} {σsq E : ℝ} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hm : ∀ s s', ∑ j, ∑ k, (m s j k - m s' j k) ^ 2 ≤ E) {δ : ℝ} (hδ : 0 < δ) :
    PairwiseClose (fun s => Measure.pi fun j => Measure.pi fun k => gaussianReal (m s j k) v)
      (E / σsq + log (1 / δ)) (ENNReal.ofReal δ) := by
  intro s s' A _
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp only [NNReal.coe_zero] at hv
    linarith
  obtain ⟨f, -, hμ, hc⟩ := exists_pi_eq_withDensity fun j =>
    exists_pi_eq_withDensity fun k => exists_gaussianReal_eq_withDensity (m s j k) (m s' j k) hv0
  refine measure_le_of_lintegral_sq_le hμ (hc.trans_le (ENNReal.ofReal_le_ofReal ?_)) hδ
  rw [exp_le_exp]
  have hE : 0 ≤ E := (by simp : (0 : ℝ) ≤ ∑ j, ∑ k, (m s j k - m s j k) ^ 2).trans (hm s s)
  calc ∑ j, ∑ k, (m s j k - m s' j k) ^ 2 / (v : ℝ)
      = (∑ j, ∑ k, (m s j k - m s' j k) ^ 2) / v := by simp_rw [Finset.sum_div]
    _ ≤ E / v := div_le_div_of_nonneg_right (hm s s') (by linarith)
    _ ≤ E / σsq := div_le_div_of_nonneg_left hE hσ hv

/-- **Guessing a uniform secret from Gaussian traces.** In the setting of
`pairwiseClose_pi_gaussianReal`, let the means of any two secrets differ by at most `a` per trace
in Euclidean norm, so that `N` traces fold into the squared distance `N a²`. A strategy with at most
`q` measurable candidates per record finds a uniform secret on `S` with probability at most
`q · exp (N a² / σsq + log (1 / δ)) / |S| + δ`. -/
theorem sum_inv_card_mul_measure_pi_gaussianReal_mem_le {S : Type*} [Fintype S] [Nonempty S]
    {N d : ℕ} (m : S → Fin N → Fin d → ℝ) {v : ℝ≥0} {σsq a : ℝ} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hm : ∀ s s' j, ∑ k, (m s j k - m s' j k) ^ 2 ≤ a ^ 2) {δ : ℝ} (hδ : 0 < δ)
    {g : (Fin N → Fin d → ℝ) → Finset S} (hg : ∀ s, MeasurableSet {o | s ∈ g o}) {q : ℕ}
    (hq : ∀ o, (g o).card ≤ q) :
    ∑ s, (Fintype.card S : ℝ≥0∞)⁻¹ *
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (m s j k) v) {o | s ∈ g o} ≤
      q * ENNReal.ofReal (exp (N * a ^ 2 / σsq + log (1 / δ))) / Fintype.card S +
        ENNReal.ofReal δ := by
  refine (pairwiseClose_pi_gaussianReal m hσ hv (fun s s' => ?_) hδ).sum_inv_card_mul_measure_mem_le
    hg hq
  calc ∑ j, ∑ k, (m s j k - m s' j k) ^ 2 ≤ ∑ _j : Fin N, a ^ 2 :=
        Finset.sum_le_sum fun j _ => hm s s' j
    _ = N * a ^ 2 := by simp

end Cslib.Privacy
