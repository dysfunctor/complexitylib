/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.DualAttack
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Foundations.Analysis.Lattice.MinkowskiHlawka
import CslibFrontier.Foundations.Analysis.Lattice.QuotientMeasure
import CslibFrontier.Foundations.Analysis.SpecialFunctions.StirlingLower
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tightness of the dual-vector norm bound for distinguishing Gaussian noise modulo a lattice

This module establishes the lower-bound half of the dual-attack tradeoff
([AnthropicLattices2026P03], §13.1, pp. 49–50):

1. **Single-vector dual-attack converse** (`Cslib.Crypto.norm_le_of_dualTestMod_advantage`,
   `Cslib.Crypto.dualTestMod_advantage_le_of_norm_ge`):
   a cosine dual test `Cslib.Crypto.dualTestMod` achieves inverse-polynomial advantage `≥ n⁻ᶜ` at
   width `s` only when `‖d‖ ≤ √(c ln n / π) / s`, whereas any lower bound `B ≤ ‖d‖` forces its
   advantage to be at most `exp (-π s² B²) / 2`.
2. **Near-lattice indicator advantage and tightness of the `√n` dual-norm gap**
   (`Cslib.Crypto.exists_near_lattice_advantage`, `Cslib.Crypto.exists_dualAttack_tightness`):
   combining `ZLattice.exists_covolume_one_norm_ge` (Minkowski–Hlawka),
   `ProbabilityTheory.integral_norm_sq_gaussianWeight`, `ZLattice.normalized_quotient_image_le`,
   and `Cslib.Analysis.SpecialFunctions.real_Gamma_stirling_lower` yields, for every `n ≥ 6`, a
   unimodular full-rank lattice `L ⊂ ℝⁿ`, a width `τ > 0`, and a measurable `[0, 1]`-valued
   acceptance function `a` on `ℝⁿ ⧸ L` with advantage at least `0.72` at width `τ`, such that
   every nonzero dual vector `d ∈ L*` satisfies `‖d‖ ≥ 0.07 √n / τ`
   ([AnthropicLattices2026P03], Proposition 13.1, p. 50).

## Scope

* The acceptance function of `Cslib.Crypto.exists_dualAttack_tightness` is the indicator of points
  within distance `ϱ` of `L` modulo `L`. As noted in [AnthropicLattices2026P03], p. 50, it is a
  measurable acceptance function without a claim of efficient computability.

## Main results

* `Cslib.Crypto.norm_le_of_dualTestMod_advantage`,
  `Cslib.Crypto.dualTestMod_advantage_le_of_norm_ge`: converse and upper bound for single-vector
  dual tests.
* `Cslib.Crypto.exists_near_lattice_advantage`, `Cslib.Crypto.exists_dualAttack_tightness`:
  near-lattice distinguisher advantage and Proposition 13.1 (`0.72` advantage with
  `λ₁(L*) ≥ 0.07 √n / τ`).

## References

* [Anthropic, *A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small
  noise rates*][AnthropicLattices2026P03], §13.1 and Proposition 13.1 (pp. 49–50).
-/

public section

noncomputable section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal

namespace Cslib.Crypto

section DualTestConverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Converse to `one_div_two_mul_rpow_le_dualTestMod_advantage` ([AnthropicLattices2026P03],
§13.1, p. 49): if the cosine dual test for `d ∈ L*` achieves advantage at least
`(n ^ c)⁻¹` at width `s`, then `‖d‖ ≤ √(c * log n / π) / s`. -/
theorem norm_le_of_dualTestMod_advantage (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) {F : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F volume) (s : ℝ) (hs : 0 < s) {n : ℕ}
    (hn : 1 ≤ n) {c : ℝ}
    (hadv : ((n : ℝ) ^ c)⁻¹ ≤
      ∫ y, dualTestMod L d y ∂(Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
        (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)))) -
        ∫ y, dualTestMod L d y ∂((ENNReal.ofReal (ZLattice.covolume L))⁻¹ •
          Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (volume.restrict F))) :
    ‖(d : E)‖ ≤ √(c * Real.log n / Real.pi) / s := by
  by_cases hd : (d : E) = 0
  · rw [hd, norm_zero]
    positivity
  rw [dualTestMod_advantage L d hd hF s hs] at hadv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : Real.exp (-(c * Real.log n)) ≤ Real.exp (-Real.pi * s ^ 2 * ‖(d : E)‖ ^ 2) := by
    rw [Real.exp_neg, ← mul_comm (Real.log n), ← Real.rpow_def_of_pos hn0]
    linarith [Real.exp_pos (-Real.pi * s ^ 2 * ‖(d : E)‖ ^ 2)]
  have hsq : (s * ‖(d : E)‖) ^ 2 ≤ c * Real.log n / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.exp_le_exp.mp hexp]
  exact (le_div_iff₀' hs).mpr (Real.le_sqrt_of_sq_le hsq)

/-- Any lower bound `B ≤ ‖d‖` on a dual vector `d ∈ L*` forces the advantage of the
single-vector dual test `dualTestMod L d` at width `s` to be at most `exp (-π s² B²) / 2`. -/
theorem dualTestMod_advantage_le_of_norm_ge (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
    {F : Set E} (hF : IsAddFundamentalDomain L.toAddSubgroup.op F volume) (s : ℝ) (hs : 0 < s)
    {B : ℝ} (hB : 0 ≤ B) (hdB : B ≤ ‖(d : E)‖) :
    ∫ y, dualTestMod L d y ∂(Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)))) -
      ∫ y, dualTestMod L d y ∂((ENNReal.ofReal (ZLattice.covolume L))⁻¹ •
        Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (volume.restrict F)) ≤
      Real.exp (-Real.pi * s ^ 2 * B ^ 2) / 2 := by
  by_cases hd : (d : E) = 0
  · have h1 : dualTestMod L d = 1 := funext fun y ↦ QuotientAddGroup.induction_on y fun x ↦ by
      simp [dualTest, hd]
    have : IsProbabilityMeasure (volume.withDensity
        (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) :=
      isProbabilityMeasure_gaussianWeight s hs
    have : IsProbabilityMeasure (Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
        (volume.withDensity
          (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure ((ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
        Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (volume.restrict F)) :=
      ZLattice.isProbabilityMeasure_normalized_quotient L volume hF
    simp only [h1, Pi.one_apply, integral_const, probReal_univ, one_smul, sub_self]
    positivity
  rw [dualTestMod_advantage L d hd hF s hs]
  have hsq : B ^ 2 ≤ ‖(d : E)‖ ^ 2 := pow_le_pow_left₀ hB hdB 2
  have hps : 0 ≤ Real.pi * s ^ 2 := by positivity
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hsq hps]

end DualTestConverse

section Tightness

private noncomputable def unitBallRadius (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + 1) ^ (n : ℝ)⁻¹ / √Real.pi

private theorem volume_real_ball_unitBallRadius {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n))
      (c ^ (n : ℝ)⁻¹ * unitBallRadius n)) = c := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hr : 0 ≤ c ^ (n : ℝ)⁻¹ * unitBallRadius n := by
    unfold unitBallRadius
    positivity
  rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _),
    ENNReal.toReal_ofReal (by positivity), mul_pow, unitBallRadius, div_pow,
    Real.rpow_inv_natCast_pow hc hn, Real.rpow_inv_natCast_pow hgam.le hn]
  field_simp

/-- Near-lattice acceptance function on `ℝⁿ ⧸ L`: for a unimodular full-rank lattice `L` in `ℝⁿ`
(`n ≥ 1`) and radius `ϱ > 0`, the indicator of points within distance `ϱ` of `L` achieves advantage
at least `3 / 4 - vol(B(0, ϱ))` at width `τ = ϱ * √(π / (2n))`. -/
theorem exists_near_lattice_advantage {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : ZLattice.covolume L volume = 1) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ a : EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup → ℝ,
      Measurable a ∧ (∀ y, a y ∈ Set.Icc 0 1) ∧
        ∀ {F : Set (EuclideanSpace ℝ (Fin n))},
          IsAddFundamentalDomain L.toAddSubgroup.op F volume →
          3 / 4 - volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ϱ) ≤
            ∫ y, a y ∂(Measure.map (QuotientAddGroup.mk :
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup)
              (volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) ↦
                ENNReal.ofReal (gaussianWeight (ϱ * √(Real.pi / (2 * n))) x /
                  (ϱ * √(Real.pi / (2 * n))) ^ finrank ℝ (EuclideanSpace ℝ (Fin n)))))) -
              ∫ y, a y ∂((ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
                Measure.map (QuotientAddGroup.mk :
                    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup)
                  (volume.restrict F)) := by
  let q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup :=
    QuotientAddGroup.mk
  let A : Set (EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup) := q '' Metric.ball 0 ϱ
  let τ : ℝ := ϱ * √(Real.pi / (2 * n))
  have hτ : 0 < τ := by positivity
  let ν := volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) ↦
    ENNReal.ofReal (gaussianWeight τ x / τ ^ finrank ℝ (EuclideanSpace ℝ (Fin n))))
  have : IsProbabilityMeasure ν := isProbabilityMeasure_gaussianWeight τ hτ
  have hA : MeasurableSet A :=
    ZLattice.measurableSet_quotient_image L Metric.isOpen_ball.measurableSet
  refine ⟨A.indicator 1, measurable_one.indicator hA, fun y ↦ ?_, fun {F} hF ↦ ?_⟩
  · by_cases hy : y ∈ A <;> simp [hy]
  · have hU : ((ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
        Measure.map q (volume.restrict F)).real A ≤
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ϱ) := by
      have hle := ZLattice.normalized_quotient_image_le L volume hF (S := Metric.ball 0 ϱ)
        Metric.isOpen_ball.measurableSet
      rw [Measure.real_def, Measure.real_def]
      refine ENNReal.toReal_mono measure_ball_lt_top.ne (hle.trans_eq ?_)
      rw [hcov, ENNReal.ofReal_one, inv_one, one_mul]
    have hmarkov : ν.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ϱ)ᶜ ≤ 1 / 4 := by
      have hsub : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ϱ)ᶜ ⊆
          {x : EuclideanSpace ℝ (Fin n) | ϱ ^ 2 ≤ ‖x‖ ^ 2} := fun x hx ↦
        pow_le_pow_left₀ hϱ.le
          (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx)) 2
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ν)
        (ae_of_all _ fun x : EuclideanSpace ℝ (Fin n) ↦ sq_nonneg ‖x‖)
        (integrable_norm_sq_gaussianWeight τ hτ) (ϱ ^ 2)
      rw [integral_norm_sq_gaussianWeight τ hτ, finrank_euclideanSpace_fin] at hmk
      have hval : (n : ℝ) * τ ^ 2 / (2 * Real.pi) = ϱ ^ 2 * (1 / 4) := by
        simp only [τ, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi / (2 * (n : ℝ)))]
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [Real.pi_ne_zero]
        ring
      rw [hval] at hmk
      exact (measureReal_mono hsub).trans (le_of_mul_le_mul_left hmk (sq_pos_of_pos hϱ))
    have hgauss : 3 / 4 ≤ (Measure.map q ν).real A := by
      rw [Measure.real_def, Measure.map_apply (by fun_prop) hA, ← Measure.real_def]
      have hcomp := probReal_compl_eq_one_sub (μ := ν)
        (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := ϱ)).measurableSet
      exact (by linarith : 3 / 4 ≤ ν.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ϱ)).trans
        (measureReal_mono (Set.subset_preimage_image q _))
    rw [integral_indicator_one hA, integral_indicator_one hA]
    linarith

private theorem stirl_display {n : ℕ} (hn : 6 ≤ n) {s x : ℝ} (hs : 0 < s)
    (hx : 2 ^ (n : ℝ)⁻¹ * s * unitBallRadius n ≤ x) :
    73 / 1000 * s ≤
      (3 / 100 : ℝ) ^ (n : ℝ)⁻¹ * unitBallRadius n * √(Real.pi / (2 * n)) * x / √n := by
  have hn0 : n ≠ 0 := by omega
  have hn6 : (6 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hnR : (0 : ℝ) < n := by linarith
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hrpos : 0 < unitBallRadius n :=
    div_pos (Real.rpow_pos_of_pos hgam _) (Real.sqrt_pos.mpr Real.pi_pos)
  have hr2 : (n : ℝ) / (2 * Real.pi * Real.exp 1) * (Real.pi * n) ^ (n : ℝ)⁻¹ ≤
      unitBallRadius n ^ 2 := by
    refine le_of_pow_le_pow_left₀ hn0 (sq_nonneg _) ?_
    rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn0, unitBallRadius, ← pow_mul,
      mul_comm 2 n, pow_mul, div_pow (Real.Gamma ((n : ℝ) / 2 + 1) ^ (n : ℝ)⁻¹),
      Real.rpow_inv_natCast_pow hgam.le hn0, div_pow (Real.Gamma ((n : ℝ) / 2 + 1)), ← pow_mul,
      mul_comm n 2, pow_mul, Real.sq_sqrt Real.pi_pos.le, le_div_iff₀ (pow_pos Real.pi_pos n)]
    have hst := pow_le_pow_left₀ (by positivity)
      ((le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))).trans
        (Cslib.Analysis.SpecialFunctions.real_Gamma_stirling_lower (x := (n : ℝ) / 2)
          (by linarith))) 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity), show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n by simp,
      Real.rpow_natCast] at hst
    refine (le_of_eq ?_).trans hst
    simp only [div_pow, mul_pow]
    field_simp
  have h1 : (1 : ℝ) ≤ (6 / 100 * Real.pi * n) ^ (n : ℝ)⁻¹ :=
    Real.one_le_rpow (by nlinarith [Real.pi_gt_three]) (by positivity)
  have hconst : (73 / 1000 : ℝ) ≤ 1 / (2 * Real.exp 1 * √(2 * Real.pi)) := by
    rw [le_div_iff₀ (by positivity)]
    have he : Real.exp 1 < 27183 / 10000 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : √(2 * Real.pi) < 25067 / 10000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [Real.pi_lt_d4])
    nlinarith [Real.exp_pos 1, Real.sqrt_nonneg (2 * Real.pi)]
  calc 73 / 1000 * s
      ≤ s * ((6 / 100 * Real.pi * n) ^ (n : ℝ)⁻¹ / (2 * Real.exp 1 * √(2 * Real.pi))) := by
        nlinarith [hconst.trans (div_le_div_of_nonneg_right h1 (by positivity))]
    _ ≤ s * ((6 / 100 : ℝ) ^ (n : ℝ)⁻¹ * √Real.pi * unitBallRadius n ^ 2 / (√2 * n)) := by
        rw [mul_assoc (6 / 100 : ℝ), Real.mul_rpow (by norm_num) (by positivity)]
        have hstep : s * ((6 / 100 : ℝ) ^ (n : ℝ)⁻¹ * (Real.pi * n) ^ (n : ℝ)⁻¹ /
            (2 * Real.exp 1 * √(2 * Real.pi))) =
            s * ((6 / 100 : ℝ) ^ (n : ℝ)⁻¹ * √Real.pi *
              ((n : ℝ) / (2 * Real.pi * Real.exp 1) * (Real.pi * n) ^ (n : ℝ)⁻¹) / (√2 * n)) := by
          rw [Real.sqrt_mul zero_le_two Real.pi]
          field_simp [Real.pi_ne_zero]
          nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
        rw [hstep]
        gcongr
    _ = (3 / 100 : ℝ) ^ (n : ℝ)⁻¹ * unitBallRadius n * √(Real.pi / (2 * n)) *
          (2 ^ (n : ℝ)⁻¹ * s * unitBallRadius n) / √n := by
        have h6 : (6 / 100 : ℝ) ^ (n : ℝ)⁻¹ = (3 / 100 : ℝ) ^ (n : ℝ)⁻¹ * 2 ^ (n : ℝ)⁻¹ := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
        rw [h6, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two]
        field_simp
        nlinarith [Real.mul_self_sqrt hnR.le]
    _ ≤ (3 / 100 : ℝ) ^ (n : ℝ)⁻¹ * unitBallRadius n * √(Real.pi / (2 * n)) * x / √n := by
        gcongr

/-- Proposition 13.1 of [AnthropicLattices2026P03] (p. 50): for every dimension `n ≥ 6`,
there exist a unimodular full-rank lattice `L ⊂ ℝⁿ`, a noise width `τ > 0`, and a measurable
`[0, 1]`-valued acceptance function `a` on `ℝⁿ ⧸ L` whose advantage at width `τ` is at least
`0.72` (`72 / 100`), while every nonzero dual vector `d ∈ L*` satisfies
`‖d‖ ≥ 0.07 * √n / τ` (`7 / 100 * √n / τ`). -/
theorem exists_dualAttack_tightness {n : ℕ} (hn : 6 ≤ n) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (τ : ℝ) (a : EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup → ℝ),
      ZLattice.covolume L volume = 1 ∧ 0 < τ ∧ Measurable a ∧ (∀ y, a y ∈ Set.Icc 0 1) ∧
        (∀ {F : Set (EuclideanSpace ℝ (Fin n))},
          IsAddFundamentalDomain L.toAddSubgroup.op F volume →
          72 / 100 ≤
            ∫ y, a y ∂(Measure.map (QuotientAddGroup.mk :
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup)
              (volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) ↦
                ENNReal.ofReal (gaussianWeight τ x / τ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)))))) -
              ∫ y, a y ∂((ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
                Measure.map (QuotientAddGroup.mk :
                    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup)
                  (volume.restrict F))) ∧
        (∀ d ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L,
          d ≠ 0 → 7 / 100 * √n / τ ≤ ‖d‖) := by
  have hn0 : n ≠ 0 := by omega
  have hrpos : 0 < unitBallRadius n := by
    unfold unitBallRadius
    have : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  let R : ℝ := 2 ^ (n : ℝ)⁻¹ * (96 / 100) * unitBallRadius n
  have hRvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) < 2 := by
    have hR : R = (2 * (96 / 100 : ℝ) ^ n) ^ (n : ℝ)⁻¹ * unitBallRadius n := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.pow_rpow_inv_natCast (by norm_num) hn0]
    rw [hR, volume_real_ball_unitBallRadius hn0 (by positivity)]
    linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 96 / 100) (by norm_num) hn0]
  obtain ⟨Λ, hDΛ, hZΛ, hcovΛ, hlong⟩ :=
    ZLattice.exists_covolume_one_norm_ge (n := n) hRvol
  have : DiscreteTopology Λ := hDΛ
  have : IsZLattice ℝ Λ := hZΛ
  let L := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) Λ
  have : DiscreteTopology L := ZLattice.discreteTopology_dualSubmodule Λ
  have : IsZLattice ℝ L := ZLattice.isZLattice_dualSubmodule Λ
  have hcovL : ZLattice.covolume L volume = 1 := by
    rw [ZLattice.covolume_dualSubmodule Λ, hcovΛ, inv_one]
  let ϱ : ℝ := (3 / 100 : ℝ) ^ (n : ℝ)⁻¹ * unitBallRadius n
  obtain ⟨a, hmeas, hrange, hadv⟩ :=
    exists_near_lattice_advantage (by omega) L hcovL (ϱ := ϱ) (by positivity)
  refine ⟨L, inferInstance, inferInstance, ϱ * √(Real.pi / (2 * n)), a, hcovL, by positivity,
    hmeas, hrange, fun hF ↦ ?_, fun d hd hd0 ↦ ?_⟩
  · linarith [hadv hF, volume_real_ball_unitBallRadius hn0 (by norm_num : (0 : ℝ) ≤ 3 / 100)]
  · rw [ZLattice.dualSubmodule_dualSubmodule Λ] at hd
    have hle : (7 / 100 : ℝ) ≤ ϱ * √(Real.pi / (2 * n)) * ‖d‖ / √n :=
      (by norm_num : (7 / 100 : ℝ) ≤ 73 / 1000 * (96 / 100)).trans
        (stirl_display hn (by norm_num) (hlong d hd hd0))
    rw [div_le_iff₀ (by positivity), mul_comm ‖d‖]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hle

/-- Concrete non-vacuity witness at `n = 6`: Proposition 13.1 produces a unimodular lattice `L`,
width `τ > 0`, and acceptance function `a` on `ℝ⁶ ⧸ L` with advantage `≥ 0.72`, while every
nonzero single-vector dual test `dualTestMod L d` has advantage at most
`exp (-π * (7 / 100)² * 6) / 2`. -/
private example :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 6))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (τ : ℝ) (a : EuclideanSpace ℝ (Fin 6) ⧸ L.toAddSubgroup → ℝ),
      0 < τ ∧ Measurable a ∧ (∀ y, a y ∈ Set.Icc 0 1) ∧
        ∀ {F : Set (EuclideanSpace ℝ (Fin 6))},
          IsAddFundamentalDomain L.toAddSubgroup.op F volume →
          (72 / 100 ≤
            ∫ y, a y ∂(Measure.map (QuotientAddGroup.mk :
                EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) ⧸ L.toAddSubgroup)
              (volume.withDensity (fun x : EuclideanSpace ℝ (Fin 6) ↦
                ENNReal.ofReal (gaussianWeight τ x / τ ^ finrank ℝ (EuclideanSpace ℝ (Fin 6)))))) -
              ∫ y, a y ∂((ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
                Measure.map (QuotientAddGroup.mk :
                    EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) ⧸ L.toAddSubgroup)
                  (volume.restrict F))) ∧
          ∀ (d : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 6))) L),
            (d : EuclideanSpace ℝ (Fin 6)) ≠ 0 →
            ∫ y, dualTestMod L d y ∂(Measure.map (QuotientAddGroup.mk :
                EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) ⧸ L.toAddSubgroup)
              (volume.withDensity (fun x : EuclideanSpace ℝ (Fin 6) ↦
                ENNReal.ofReal (gaussianWeight τ x / τ ^ finrank ℝ (EuclideanSpace ℝ (Fin 6)))))) -
              ∫ y, dualTestMod L d y ∂((ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
                Measure.map (QuotientAddGroup.mk :
                    EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) ⧸ L.toAddSubgroup)
                  (volume.restrict F)) ≤
              Real.exp (-Real.pi * (7 / 100) ^ 2 * 6) / 2 := by
  obtain ⟨L, hD, hZ, τ, a, _, hτ, hmeas, hrange, hadv, hdual⟩ :=
    exists_dualAttack_tightness (n := 6) le_rfl
  refine ⟨L, hD, hZ, τ, a, hτ, hmeas, hrange, fun hF ↦ ⟨hadv hF, fun d hd0 ↦ ?_⟩⟩
  have : DiscreteTopology L := hD
  have : IsZLattice ℝ L := hZ
  have hle := dualTestMod_advantage_le_of_norm_ge L d hF τ hτ
    (by positivity : 0 ≤ 7 / 100 * √(6 : ℕ) / τ) (hdual d.val d.property hd0)
  refine hle.trans_eq ?_
  congr 2
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  field_simp

end Tightness

end Cslib.Crypto
