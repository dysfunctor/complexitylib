/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
public import CslibFrontier.Probability.Coding.GallagerExponent
public import CslibFrontier.Probability.Coding.SymmetricChannel
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Gallager's exponent for the symmetric channel

The uniform input maximizes the single-letter exponent for each fixed nonnegative parameter.
The optimized exponent is linear below the critical rate. For crossover at most `1 - 1/q`,
it is a relative entropy from the critical rate through capacity. See [Roth2006],
Example 4.7, pp. 145–146.

## Main results

* `gallagerExponent_qarySymmetric_le_uniform`: uniform input is optimal.
* `gallagerRateExponent_qarySymmetric_eq_linear`: the low-rate formula.
* `gallagerRateExponent_qarySymmetric_of_critical_le`: the higher-rate formula.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Chapter 4, Example 4.7.
-/

public section

namespace Cslib.Code

open Finset Real Cslib.Probability.PMF

variable {F : Type*} [Fintype F] [AddGroup F] [Nontrivial F] [DecidableEq F]
variable {p : ℝ}

private theorem sum_qarySymmetric_rpow_weighted (hp : p ∈ Set.Icc 0 1)
    (P : PMF F) (y : F) (s : ℝ) :
    (∑ x, (P x).toReal * (qarySymmetric hp x y).toReal ^ s) =
      (p / (Fintype.card F - 1)) ^ s +
        (P y).toReal * ((1 - p) ^ s - (p / (Fintype.card F - 1)) ^ s) := by
  let a : ℝ := (1 - p) ^ s
  let b : ℝ := (p / (Fintype.card F - 1)) ^ s
  have h (x : F) :
      (P x).toReal * (qarySymmetric hp x y).toReal ^ s =
        (P x).toReal * b + if y = x then (P x).toReal * (a - b) else 0 := by
    rw [qarySymmetric_apply_toReal]
    split_ifs <;> dsimp only [a, b] <;> ring
  simp only [h, sum_add_distrib, ← sum_mul, sum_toReal, one_mul, sum_ite_eq, mem_univ, ite_true,
    a, b]

/-- At a fixed nonnegative Gallager parameter, uniform input attains the maximum of the
single-letter exponent of the q-ary symmetric channel. -/
theorem gallagerExponent_qarySymmetric_le_uniform (hp : p ∈ Set.Icc 0 1)
    (P : PMF F) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gallagerExponent (qarySymmetric hp) P ρ ≤
      gallagerExponent (qarySymmetric hp) (uniformOfFintype F) ρ := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by
    change (0 : ℝ) < (Fintype.card F : ℝ)
    exact_mod_cast (Fintype.card_pos (α := F))
  let s : ℝ := 1 / (1 + ρ)
  let a : ℝ := (1 - p) ^ s
  let b : ℝ := (p / (q - 1)) ^ s
  let f (y : F) : ℝ := ∑ x, (P x).toReal * (qarySymmetric hp x y).toReal ^ s
  have hf (y : F) : f y = b + (P y).toReal * (a - b) :=
    sum_qarySymmetric_rpow_weighted hp P y s
  have hu (y : F) :
      (∑ x, (uniformOfFintype F x).toReal * (qarySymmetric hp x y).toReal ^ s) =
        b + q⁻¹ * (a - b) := by
    rw [sum_qarySymmetric_rpow_weighted, uniformOfFintype_apply_toReal]
  have hweights : (∑ _ : F, q⁻¹) = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, show (Fintype.card F : ℝ) = q from rfl,
      mul_inv_cancel₀ hq.ne']
  have hmean : (∑ y : F, q⁻¹ * f y) = b + q⁻¹ * (a - b) := by
    simp only [hf, mul_add, sum_add_distrib, ← sum_mul, ← mul_assoc, ← mul_sum, sum_toReal,
      mul_one, hweights, one_mul]
  have hconv := (convexOn_rpow (p := 1 + ρ) (by linarith)).map_sum_le
    (t := (univ : Finset F)) (w := fun _ => q⁻¹) (p := f)
    (fun _ _ => inv_nonneg.mpr hq.le) hweights
    (fun y _ => show 0 ≤ f y by dsimp only [f]; positivity)
  simp only [smul_eq_mul, hmean, ← mul_sum] at hconv
  have hsum : (∑ y : F, (b + q⁻¹ * (a - b)) ^ (1 + ρ)) ≤ ∑ y : F, f y ^ (1 + ρ) := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hconv hq.le
    rwa [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h
  unfold gallagerExponent
  apply neg_le_neg
  exact Real.log_le_log
    (gallagerSum_pos (qarySymmetric hp) (uniformOfFintype F))
    (by simpa only [s, hu] using hsum)

/-- The single-letter Gallager exponent of a q-ary symmetric channel at its uniform input,
in nats. The expression inside the logarithm is the common powered output sum.
The identity holds for every real parameter. The coding theorem optimizes on `[0, 1]`. -/
theorem gallagerExponent_qarySymmetric_uniform (hp : p ∈ Set.Icc 0 1) {ρ : ℝ} :
    gallagerExponent (qarySymmetric (F := F) hp) (uniformOfFintype F) ρ =
      -Real.log ((Fintype.card F : ℝ) *
        (((1 - p) ^ (1 / (1 + ρ)) + (Fintype.card F - 1 : ℝ) *
          (p / (Fintype.card F - 1)) ^ (1 / (1 + ρ))) / Fintype.card F) ^ (1 + ρ)) := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold gallagerExponent
  simp_rw [sum_qarySymmetric_rpow_weighted]
  simp only [uniformOfFintype_apply_toReal, sum_const, card_univ, nsmul_eq_mul]
  congr 4
  field_simp
  ring

private theorem gallagerExponent_qarySymmetric_uniform_endpoint (hp : p ∈ Set.Icc 0 1)
    (hend : p = 0 ∨ p = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gallagerExponent (qarySymmetric (F := F) hp) (uniformOfFintype F) ρ =
      ρ * (Real.log (Fintype.card F) - Real.qaryEntropy (Fintype.card F) p) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq0 := zero_lt_one.trans hq
  have hqm := sub_pos.mpr hq
  have hρ1 : 0 < 1 + ρ := by linarith
  have hs : 0 < 1 / (1 + ρ) := div_pos zero_lt_one hρ1
  rw [gallagerExponent_qarySymmetric_uniform]
  change -Real.log (q *
    (((1 - p) ^ (1 / (1 + ρ)) + (q - 1) * (p / (q - 1)) ^ (1 / (1 + ρ))) / q) ^
      (1 + ρ)) = _
  rcases hend with rfl | rfl
  · simp only [sub_zero, zero_div, one_rpow, zero_rpow hs.ne', mul_zero, add_zero,
      Real.qaryEntropy_zero]
    rw [Real.log_mul hq0.ne' (rpow_pos_of_pos (div_pos zero_lt_one hq0) _).ne',
      Real.log_rpow (div_pos zero_lt_one hq0), Real.log_div one_ne_zero hq0.ne', Real.log_one]
    ring
  · simp only [sub_self, zero_rpow hs.ne', zero_add, Real.qaryEntropy_one, Int.cast_sub,
      Int.cast_natCast, Int.cast_one]
    have ha := mul_pos hqm (rpow_pos_of_pos (div_pos zero_lt_one hqm) (1 / (1 + ρ)))
    rw [Real.log_mul hq0.ne' (rpow_pos_of_pos (div_pos ha hq0) _).ne',
      Real.log_rpow (div_pos ha hq0), Real.log_div ha.ne' hq0.ne',
      Real.log_mul hqm.ne' (rpow_pos_of_pos (div_pos zero_lt_one hqm) _).ne',
      Real.log_rpow (div_pos zero_lt_one hqm), Real.log_div one_ne_zero hqm.ne', Real.log_one]
    change _ = ρ * (Real.log q - Real.log (q - 1))
    field_simp
    ring

/-- The rate-optimized value for a q-ary symmetric channel is attained with a uniform
input. Only the maximization over the scalar Gallager parameter remains. -/
private theorem exists_gallagerRateExponent_qarySymmetric_eq_uniform
    (hp : p ∈ Set.Icc 0 1) (R : ℝ) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
      gallagerRateExponent (qarySymmetric (F := F) hp) R =
        gallagerExponent (qarySymmetric hp) (uniformOfFintype F) ρ - ρ * R := by
  obtain ⟨P, ρ, hρ, heq, hmax⟩ := exists_gallagerRateExponent_eq
    (qarySymmetric (F := F) hp) R
  refine ⟨ρ, hρ, le_antisymm ?_ (hmax _ ρ hρ)⟩
  rw [heq]
  exact sub_le_sub_right (gallagerExponent_qarySymmetric_le_uniform hp P hρ.1) _

private noncomputable def tiltedCrossover (q : ℕ) (p ρ : ℝ) : ℝ :=
  let a := (1 - p) ^ (1 / (1 + ρ))
  let b := (q - 1 : ℝ) * (p / (q - 1)) ^ (1 / (1 + ρ))
  b / (a + b)

private theorem tiltedCrossover_mem (q : ℕ) (hq : 2 ≤ q) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (ρ : ℝ) : tiltedCrossover q p ρ ∈ Set.Ioo 0 1 := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have ha := Real.rpow_pos_of_pos (sub_pos.mpr hp.2) (1 / (1 + ρ))
  have hb := mul_pos (sub_pos.mpr hq')
    (Real.rpow_pos_of_pos (div_pos hp.1 (sub_pos.mpr hq')) (1 / (1 + ρ)))
  unfold tiltedCrossover
  exact ⟨div_pos hb (add_pos ha hb), (div_lt_one (add_pos ha hb)).2 (by linarith)⟩

private theorem qaryGallager_variational (hp : p ∈ Set.Ioo 0 1)
    {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Ioo 0 1) :
    gallagerExponent (qarySymmetric (F := F) ⟨hp.1.le, hp.2.le⟩) (uniformOfFintype F) ρ =
      Cslib.Probability.binaryKL θ p +
          ρ * (Real.log (Fintype.card F) - Real.qaryEntropy (Fintype.card F) θ) -
        (1 + ρ) * Cslib.Probability.binaryKL θ (tiltedCrossover (Fintype.card F) p ρ) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq' : 1 < (q : ℝ) := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast (show 1 < Fintype.card F from Fintype.one_lt_card)
  let a : ℝ := (1 - p) ^ (1 / (1 + ρ))
  let b : ℝ := (q - 1 : ℝ) * (p / (q - 1)) ^ (1 / (1 + ρ))
  have ha : 0 < a := Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _
  have hb : 0 < b := mul_pos (sub_pos.mpr hq')
    (Real.rpow_pos_of_pos (div_pos hp.1 (sub_pos.mpr hq')) _)
  have hs := add_pos ha hb
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq'
  have hρ' : 0 < 1 + ρ := by linarith
  have hlogs : Real.log a = Real.log (1 - p) / (1 + ρ) := by
    dsimp only [a]
    rw [Real.log_rpow (sub_pos.mpr hp.2)]
    ring
  have hlogb : Real.log b =
      Real.log (q - 1) + (Real.log p - Real.log (q - 1)) / (1 + ρ) := by
    dsimp only [b]
    rw [Real.log_mul (sub_pos.mpr hq').ne'
      (Real.rpow_pos_of_pos (div_pos hp.1 (sub_pos.mpr hq')) _).ne',
      Real.log_rpow (div_pos hp.1 (sub_pos.mpr hq')),
      Real.log_div hp.1.ne' (sub_pos.mpr hq').ne']
    ring
  have ht := tiltedCrossover_mem q hq hp ρ
  have htilt : tiltedCrossover q p ρ = b / (a + b) := rfl
  have hcompl : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
  rw [gallagerExponent_qarySymmetric_uniform, Cslib.Probability.binaryKL_eq_mul_log hp.1 hp.2,
    Cslib.Probability.binaryKL_eq_mul_log ht.1 ht.2,
    Cslib.qaryEntropy_eq _ hθ.1.le hθ.2.le, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  change -Real.log ((q : ℝ) * ((a + b) / q) ^ (1 + ρ)) = _
  rw [Real.log_mul hq0.ne' (Real.rpow_pos_of_pos (div_pos hs hq0) _).ne',
    Real.log_rpow (div_pos hs hq0), Real.log_div hs.ne' hq0.ne',
    Real.log_div hθ.1.ne' hp.1.ne', Real.log_div (sub_pos.mpr hθ.2).ne' (sub_pos.mpr hp.2).ne',
    Real.log_div hθ.1.ne' ht.1.ne', Real.log_div (sub_pos.mpr hθ.2).ne' (sub_pos.mpr ht.2).ne',
    htilt, hcompl, Real.log_div hb.ne' hs.ne', Real.log_div ha.ne' hs.ne', hlogs, hlogb]
  unfold Real.negMulLog
  field_simp
  ring

/-- The tilted crossover at parameter one, which determines the critical rate of
Gallager's q-ary symmetric-channel exponent. -/
noncomputable def gallagerCriticalCrossover (q : ℕ) (p : ℝ) : ℝ :=
  tiltedCrossover q p 1

private theorem mul_sqrt_div_eq_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    b * Real.sqrt (a / b) = Real.sqrt (a * b) := by
  rw [Real.sqrt_div ha, Real.sqrt_mul ha]
  have hn := (Real.sqrt_pos.2 hb).ne'
  field_simp
  rw [Real.sq_sqrt hb.le]
  ring

/-- The critical-rate crossover in square-root form, equivalent to Roth's reciprocal
expression when the crossover probability lies strictly between zero and one. -/
theorem gallagerCriticalCrossover_eq {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp : 0 ≤ p) :
    gallagerCriticalCrossover q p =
      Real.sqrt (p * (q - 1)) / (Real.sqrt (1 - p) + Real.sqrt (p * (q - 1))) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  unfold gallagerCriticalCrossover tiltedCrossover
  norm_num only [one_add_one_eq_two, ← Real.sqrt_eq_rpow]
  rw [mul_sqrt_div_eq_sqrt_mul hp (sub_pos.mpr hq')]

private theorem gallagerCriticalCrossover_eq_of_endpoint {q : ℕ} (hq : 2 ≤ q)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hend : p = 0 ∨ p = 1) :
    gallagerCriticalCrossover q p = p := by
  rw [gallagerCriticalCrossover_eq hq hp.1]
  rcases hend with rfl | rfl
  · simp
  · have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
    simp only [sub_self, sqrt_zero, one_mul, zero_add]
    exact div_self (Real.sqrt_pos.2 (sub_pos.mpr hq')).ne'

private theorem continuousOn_tiltedCrossover {q : ℕ} (hq : 2 ≤ q) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) : ContinuousOn (tiltedCrossover q p) (Set.Icc 0 1) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hs : ContinuousOn (fun ρ : ℝ => 1 / (1 + ρ)) (Set.Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun ρ hρ => (show 0 < 1 + ρ by linarith [hρ.1]).ne')
  have ha : ContinuousOn (fun ρ : ℝ => (1 - p) ^ (1 / (1 + ρ))) (Set.Icc 0 1) :=
    (Real.continuous_const_rpow (sub_pos.mpr hp.2).ne').comp_continuousOn hs
  have hb : ContinuousOn (fun ρ : ℝ =>
      (q - 1 : ℝ) * (p / (q - 1)) ^ (1 / (1 + ρ))) (Set.Icc 0 1) :=
    continuousOn_const.mul
      ((Real.continuous_const_rpow (div_pos hp.1 (sub_pos.mpr hq')).ne').comp_continuousOn hs)
  unfold tiltedCrossover
  exact hb.div (ha.add hb) fun ρ _ =>
    (add_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _)
      (mul_pos (sub_pos.mpr hq') (Real.rpow_pos_of_pos (div_pos hp.1 (sub_pos.mpr hq')) _))).ne'

private theorem tiltedCrossover_zero {q : ℕ} (hq : 2 ≤ q) (p : ℝ) :
    tiltedCrossover q p 0 = p := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hm : (q - 1 : ℝ) * (p / (q - 1)) = p := by field_simp [ne_of_gt (sub_pos.mpr hq')]
  simp only [tiltedCrossover, add_zero, div_one, Real.rpow_one, hm, sub_add_cancel, div_one]

/-- Below the critical rate, the optimized q-ary symmetric-channel exponent is
its single-letter value at parameter one minus the rate. Units are nats. -/
private theorem gallagerRateExponent_qarySymmetric_of_le_critical_interior
    (hp : p ∈ Set.Ioo 0 1) (R : ℝ)
    (hR : R ≤ Real.log (Fintype.card F) -
      Real.qaryEntropy (Fintype.card F) (gallagerCriticalCrossover (Fintype.card F) p)) :
    gallagerRateExponent (qarySymmetric (F := F) ⟨hp.1.le, hp.2.le⟩) R =
      gallagerExponent (qarySymmetric ⟨hp.1.le, hp.2.le⟩) (uniformOfFintype F) 1 - R := by
  let q := Fintype.card F
  let θ := gallagerCriticalCrossover q p
  let W := qarySymmetric (F := F) ⟨hp.1.le, hp.2.le⟩
  let U := uniformOfFintype F
  have hθ : θ ∈ Set.Ioo 0 1 := tiltedCrossover_mem q Fintype.one_lt_card hp 1
  obtain ⟨ρ, hρ, hρeq⟩ := exists_gallagerRateExponent_qarySymmetric_eq_uniform
    (F := F) ⟨hp.1.le, hp.2.le⟩ R
  obtain ⟨_, _, _, _, hmax⟩ := exists_gallagerRateExponent_eq W R
  have h1 := qaryGallager_variational (F := F) hp zero_le_one hθ
  have hρv := qaryGallager_variational (F := F) hp hρ.1 hθ
  have h0 := Cslib.Probability.binaryKL_nonneg ⟨hθ.1.le, hθ.2.le⟩
    (show tiltedCrossover q p ρ ∈ Set.Icc 0 1 from
      Set.Ioo_subset_Icc_self (tiltedCrossover_mem q Fintype.one_lt_card hp ρ))
  have h1kl : Cslib.Probability.binaryKL θ (tiltedCrossover q p 1) = 0 :=
    Cslib.Probability.binaryKL_self θ
  have hm : ρ * (Real.log q - Real.qaryEntropy q θ - R) ≤
      1 * (Real.log q - Real.qaryEntropy q θ - R) :=
    mul_le_mul_of_nonneg_right hρ.2 (sub_nonneg.mpr hR)
  refine le_antisymm ?_ (by simpa only [one_mul] using hmax U 1 ⟨zero_le_one, le_rfl⟩)
  rw [hρeq, hρv, h1, h1kl]
  dsimp only [q] at hm h0
  have hn := mul_nonneg (show 0 ≤ 1 + ρ by linarith [hρ.1]) h0
  linarith

private theorem gallagerRateExponent_qarySymmetric_of_le_critical
    (hp : p ∈ Set.Icc 0 1) (R : ℝ)
    (hR : R ≤ Real.log (Fintype.card F) -
      Real.qaryEntropy (Fintype.card F) (gallagerCriticalCrossover (Fintype.card F) p)) :
    gallagerRateExponent (qarySymmetric (F := F) hp) R =
      gallagerExponent (qarySymmetric hp) (uniformOfFintype F) 1 - R := by
  by_cases h : p ∈ Set.Ioo 0 1
  · exact gallagerRateExponent_qarySymmetric_of_le_critical_interior h R hR
  have hend : p = 0 ∨ p = 1 := by
    by_contra! hne
    exact h ⟨lt_of_le_of_ne hp.1 hne.1.symm, lt_of_le_of_ne hp.2 hne.2⟩
  rw [gallagerCriticalCrossover_eq_of_endpoint Fintype.one_lt_card hp hend] at hR
  obtain ⟨ρ, hρ, hρeq⟩ := exists_gallagerRateExponent_qarySymmetric_eq_uniform (F := F) hp R
  obtain ⟨_, _, _, _, hmax⟩ := exists_gallagerRateExponent_eq (qarySymmetric (F := F) hp) R
  refine le_antisymm ?_
    (by simpa only [one_mul] using hmax (uniformOfFintype F) 1 ⟨zero_le_one, le_rfl⟩)
  rw [hρeq, gallagerExponent_qarySymmetric_uniform_endpoint hp hend hρ.1,
    gallagerExponent_qarySymmetric_uniform_endpoint hp hend zero_le_one]
  have hm := mul_le_mul_of_nonneg_right hρ.2 (sub_nonneg.mpr hR)
  linarith

/-- At a rate whose entropy parameter is between the actual and critical crossovers,
Gallager's optimized exponent is the binary relative entropy of that parameter
with respect to the actual crossover. This is the upper-rate case of Example 4.7
[Roth2006], pp. 145–146, with the rate specified by its entropy equation. -/
private theorem gallagerRateExponent_qarySymmetric_of_entropy_rate
    (hp : p ∈ Set.Ioo 0 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc p (gallagerCriticalCrossover (Fintype.card F) p)) :
    gallagerRateExponent (qarySymmetric (F := F) ⟨hp.1.le, hp.2.le⟩)
      (Real.log (Fintype.card F) - Real.qaryEntropy (Fintype.card F) θ) =
      Cslib.Probability.binaryKL θ p := by
  let q := Fintype.card F
  let R := Real.log q - Real.qaryEntropy q θ
  let W := qarySymmetric (F := F) ⟨hp.1.le, hp.2.le⟩
  have hq : 2 ≤ q := (Fintype.one_lt_card : 1 < Fintype.card F)
  have hθ' : θ ∈ Set.Ioo 0 1 :=
    ⟨hp.1.trans_le hθ.1, hθ.2.trans_lt (tiltedCrossover_mem q hq hp 1).2⟩
  have ht : θ ∈ (tiltedCrossover q p) '' Set.Icc 0 1 := by
    apply intermediate_value_Icc zero_le_one (continuousOn_tiltedCrossover hq hp)
    rwa [tiltedCrossover_zero hq]
  obtain ⟨τ, hτ, hτθ⟩ := ht
  obtain ⟨ρ, hρ, hρeq⟩ := exists_gallagerRateExponent_qarySymmetric_eq_uniform
    (F := F) ⟨hp.1.le, hp.2.le⟩ R
  obtain ⟨_, _, _, _, hmax⟩ := exists_gallagerRateExponent_eq W R
  have hρv := qaryGallager_variational (F := F) hp hρ.1 hθ'
  have hτv := qaryGallager_variational (F := F) hp hτ.1 hθ'
  dsimp only [q] at hτθ
  rw [hτθ, Cslib.Probability.binaryKL_self, mul_zero, sub_zero] at hτv
  have hnonneg := Cslib.Probability.binaryKL_nonneg ⟨hθ'.1.le, hθ'.2.le⟩
    (show tiltedCrossover q p ρ ∈ Set.Icc 0 1 from
      Set.Ioo_subset_Icc_self (tiltedCrossover_mem q hq hp ρ))
  refine le_antisymm ?_ ?_
  · rw [hρeq, hρv]
    have hn := mul_nonneg (show 0 ≤ 1 + ρ by linarith [hρ.1]) hnonneg
    dsimp only [R, q] at hn ⊢
    linarith
  · have hm := hmax (uniformOfFintype F) τ hτ
    rw [hτv] at hm
    have hcancel : τ * (Real.log (Fintype.card F) -
        Real.qaryEntropy (Fintype.card F) θ) = τ * R := rfl
    rwa [hcancel, add_sub_cancel_right] at hm

private theorem tiltedCrossover_le_entropy_peak {q : ℕ} (hq : 2 ≤ q) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hle : p ≤ 1 - 1 / (q : ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    tiltedCrossover q p ρ ≤ 1 - 1 / (q : ℝ) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq'
  have hm := sub_pos.mpr hq'
  have hratio : p / (q - 1 : ℝ) ≤ 1 - p := by
    rw [div_le_iff₀ hm]
    have hle' : p * q ≤ (q : ℝ) - 1 := by
      have h := mul_le_mul_of_nonneg_right hle hq0.le
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hq0.ne'] at h
      exact h
    linarith
  let a := (1 - p) ^ (1 / (1 + ρ))
  let c := (p / (q - 1 : ℝ)) ^ (1 / (1 + ρ))
  have ha : 0 < a := Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hp.1 hm) _
  have hcp : c ≤ a := Real.rpow_le_rpow (div_nonneg hp.1.le hm.le) hratio (by positivity)
  change ((q - 1 : ℝ) * c) / (a + (q - 1 : ℝ) * c) ≤ 1 - 1 / (q : ℝ)
  rw [show 1 - 1 / (q : ℝ) = (q - 1) / q by field_simp, div_le_div_iff₀
    (add_pos ha (mul_pos hm hc)) hq0]
  nlinarith [mul_le_mul_of_nonneg_left hcp hm.le]

/-- From the critical rate through capacity of the q-ary symmetric channel, the
optimized Gallager exponent is the divergence at the inverse-entropy crossover.
Both rate and exponent are expressed in nats, as in the rate theorem. -/
theorem gallagerRateExponent_qarySymmetric_of_critical_le
    (hp : p ∈ Set.Icc 0 (1 - 1 / (Fintype.card F : ℝ))) {R : ℝ}
    (hcrit : Real.log (Fintype.card F) -
      Real.qaryEntropy (Fintype.card F) (gallagerCriticalCrossover (Fintype.card F) p) ≤ R)
    (hcap : R ≤ Real.log (Fintype.card F) - Real.qaryEntropy (Fintype.card F) p) :
    gallagerRateExponent (qarySymmetric (F := F) ⟨hp.1,
      hp.2.trans (sub_le_self _ (by positivity))⟩) R =
      Cslib.Probability.binaryKL
        (invQaryEntropy (Fintype.card F) (1 - R / Real.log (Fintype.card F))) p := by
  let q := Fintype.card F
  have hq : 2 ≤ q := (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq' : 1 < (q : ℝ) := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast (show 1 < Fintype.card F from Fintype.one_lt_card)
  have hlog := Real.log_pos hq'
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · have hcrit0 := gallagerCriticalCrossover_eq_of_endpoint hq
      (p := 0) ⟨le_rfl, zero_le_one⟩ (Or.inl rfl)
    rw [hcrit0, Real.qaryEntropy_zero, sub_zero] at hcrit
    rw [Real.qaryEntropy_zero, sub_zero] at hcap
    have hreq := le_antisymm hcap hcrit
    subst R
    have hinv : invQaryEntropy q 0 = 0 :=
      (invQaryEntropy_eq_iff hq ⟨le_rfl, zero_le_one⟩).2
        ⟨⟨le_rfl, hp.2⟩, by simp⟩
    have hdiv : Real.log (Fintype.card F) / Real.log (Fintype.card F) = 1 :=
      div_self hlog.ne'
    have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    rw [hdiv, sub_self, hinv, Cslib.Probability.binaryKL_self,
      gallagerRateExponent_qarySymmetric_of_le_critical h0 _ (by rw [hcrit0,
        Real.qaryEntropy_zero, sub_zero]),
      gallagerExponent_qarySymmetric_uniform_endpoint h0 (Or.inl rfl) zero_le_one]
    simp
  have hp1 : p < 1 := hp.2.trans_lt (sub_lt_self _ (by positivity))
  have hHp : 0 ≤ Real.qaryEntropy q p := Real.qaryEntropy_nonneg hp.1 hp1.le
  have hcritC := tiltedCrossover_mem q hq ⟨hp0, hp1⟩ 1
  have hcritH := Cslib.qaryEntropy_le_log hq hcritC.1.le hcritC.2.le
  have hR0 : 0 ≤ R := (sub_nonneg.mpr hcritH).trans hcrit
  have hs : 1 - R / Real.log q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hlog).2 (by linarith)),
      sub_le_self _ (div_nonneg hR0 hlog.le)⟩
  let θ := invQaryEntropy q (1 - R / Real.log q)
  have hθ := (invQaryEntropy_eq_iff hq hs).1 (rfl : θ = θ)
  have hθR : Real.qaryEntropy q θ = Real.log q - R := by
    have hh := (div_eq_iff hlog.ne').1 hθ.2
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ hlog.ne'] at hh
  have hct : gallagerCriticalCrossover q p ∈ Set.Icc (0 : ℝ) (1 - 1 / (q : ℝ)) :=
    ⟨(tiltedCrossover_mem q hq ⟨hp0, hp1⟩ 1).1.le,
      tiltedCrossover_le_entropy_peak hq ⟨hp0, hp1⟩ hp.2 zero_le_one⟩
  have hmono := Real.qaryEntropy_strictMonoOn hq
  have hθc : θ ∈ Set.Icc p (gallagerCriticalCrossover q p) :=
    ⟨(hmono.le_iff_le hp hθ.1).1 (by linarith),
      (hmono.le_iff_le hθ.1 hct).1 (by linarith)⟩
  have h := gallagerRateExponent_qarySymmetric_of_entropy_rate (F := F) ⟨hp0, hp1⟩ hθc
  rwa [hθR, sub_sub_cancel] at h

/-- The linear branch of the optimized q-ary symmetric-channel exponent from
[Roth2006], Example 4.7, p. 146, in nats per use. -/
theorem gallagerRateExponent_qarySymmetric_eq_linear
    (hp : p ∈ Set.Icc 0 1) {R : ℝ}
    (hR : R ≤ Real.log (Fintype.card F) -
      Real.qaryEntropy (Fintype.card F) (gallagerCriticalCrossover (Fintype.card F) p)) :
    gallagerRateExponent (qarySymmetric (F := F) hp) R =
      Real.log (Fintype.card F) -
        2 * Real.log (Real.sqrt (1 - p) + Real.sqrt (p * (Fintype.card F - 1))) - R := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq0 := zero_lt_one.trans hq
  have hm := sub_pos.mpr hq
  have hs : 0 < Real.sqrt (1 - p) + Real.sqrt (p * (Fintype.card F - 1)) := by
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · simp
    · exact add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sqrt_pos.2 (mul_pos hp0 hm))
  rw [gallagerRateExponent_qarySymmetric_of_le_critical hp R hR,
    gallagerExponent_qarySymmetric_uniform]
  norm_num only [one_add_one_eq_two, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [mul_sqrt_div_eq_sqrt_mul hp.1 hm, Real.log_mul hq0.ne' (pow_pos (div_pos hs hq0) 2).ne',
    Real.log_pow, Real.log_div hs.ne' hq0.ne']
  ring

end Cslib.Code
