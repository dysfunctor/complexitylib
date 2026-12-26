/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prediction of the spectral amplitudes in the IMBE vocoder

IMBE is the full-rate speech coder of Project 25 digital radio. It does not code the logarithms of
the spectral amplitudes of a frame directly. The encoder predicts them from the decoded amplitudes
of the previous frame and codes the differences, the prediction residuals. The decoder makes the
same prediction and adds it to the decoded residuals. If the number of harmonics changes, the
amplitudes of the previous frame are first interpolated at the new harmonics. The prediction is
their deviation from the mean, times a coefficient of at most 0.7.

A frame that is received with errors therefore spoils the frames after it. This file proves that
the effect dies out: if two decoders start with different amplitudes and then receive the same
residuals, a bound on their difference shrinks in every frame by the coefficient of the frame.

The logarithms are real numbers, and harmonics are numbered from one, as in the standard. All frames
are decoded from their residuals. The standard repeats the previous frame if there are too many
errors, which is not included.

## Main definitions

* `Cslib.IMBE.predict`: the prediction in equations (54) and (77) of the standard.
* `Cslib.IMBE.logAmplitudes`: the logarithms of the amplitudes of all frames in the decoder.

## Main results

* `Cslib.IMBE.abs_logAmplitudes_sub_le`: the decoder recovers from errors.
* `Cslib.IMBE.abs_logAmplitudes_sub_le_pow`: after `t` frames the difference is at most a constant
  times `0.7 ^ t`.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §6.3, pp. 26–27, and §6.4.2, p. 35
-/

public section

namespace Cslib.IMBE

open Finset

/-! ### The prediction -/

/-- The prediction coefficient, equation (55). -/
@[expose] noncomputable def predictionCoeff (L : ℕ) : ℝ :=
  if L ≤ 15 then 0.4 else if L ≤ 24 then 0.03 * L - 0.05 else 0.7

/-- The prediction coefficient is not negative. -/
theorem predictionCoeff_nonneg (L : ℕ) : 0 ≤ predictionCoeff L := by
  unfold predictionCoeff
  split_ifs with h
  · norm_num
  · have : (15 : ℝ) < L := by exact_mod_cast not_le.1 h
    linarith
  · norm_num

/-- The prediction coefficient is at most 0.7. -/
theorem predictionCoeff_le (L : ℕ) : predictionCoeff L ≤ 0.7 := by
  unfold predictionCoeff
  split_ifs with h h'
  · norm_num
  · have : (L : ℝ) ≤ 24 := by exact_mod_cast h'
    linarith
  · norm_num

/-- The logarithms `x` of the amplitudes of a frame with `L` harmonics, continued to all indices by
(56) and (57). At index zero it is the logarithm of one. -/
@[expose] def extendAmplitudes (L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0 else x (min l L)

/-- The logarithms for a frame with `L'` harmonics, interpolated at harmonic `l` of a frame with `L`
harmonics, as in (52) to (54). -/
@[expose] noncomputable def resample (L' L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  let k : ℝ := L' / L * l
  (1 - (k - ⌊k⌋₊)) * extendAmplitudes L' x ⌊k⌋₊ + (k - ⌊k⌋₊) * extendAmplitudes L' x (⌊k⌋₊ + 1)

/-- The prediction for a frame with `L` harmonics from the logarithms `x` for the previous frame
with `L'` harmonics, as in (54) and (77). -/
@[expose] noncomputable def predict (L' L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  predictionCoeff L * resample L' L x l -
    predictionCoeff L / L * ∑ i ∈ Icc 1 L, resample L' L x i

private theorem resample_sub (L' L : ℕ) (x y : ℕ → ℝ) (l : ℕ) :
    resample L' L x l - resample L' L y l = resample L' L (x - y) l := by
  simp only [resample, extendAmplitudes, Pi.sub_apply]
  split_ifs <;> ring

/-- The prediction for a difference is the difference of the predictions. -/
theorem predict_sub (L' L : ℕ) (x y : ℕ → ℝ) (l : ℕ) :
    predict L' L x l - predict L' L y l = predict L' L (x - y) l := by
  simp only [predict, ← resample_sub, sum_sub_distrib]
  ring

/-! ### Recovery from errors -/

/-- The values `d 1, …, d L` and zero lie in an interval of length `w`. -/
private def SpreadLE (L : ℕ) (d : ℕ → ℝ) (w : ℝ) : Prop :=
  ∃ a b, a ≤ 0 ∧ 0 ≤ b ∧ b - a ≤ w ∧ ∀ l ∈ Icc 1 L, d l ∈ Set.Icc a b

private theorem resample_mem {L' : ℕ} (hL : 1 ≤ L') (L : ℕ) {d : ℕ → ℝ} {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) (h : ∀ l ∈ Icc 1 L', d l ∈ Set.Icc a b) (l : ℕ) :
    resample L' L d l ∈ Set.Icc a b := by
  have he (l : ℕ) : extendAmplitudes L' d l ∈ Set.Icc a b := by
    unfold extendAmplitudes
    split_ifs with hl
    · exact ⟨ha, hb⟩
    · exact h _ (mem_Icc.2 ⟨le_min (Nat.one_le_iff_ne_zero.2 hl) hL, min_le_right _ _⟩)
  have hk : (0 : ℝ) ≤ L' / L * l := by positivity
  have h₀ := sub_nonneg.2 (Nat.floor_le hk)
  have h₁ := sub_nonneg.2 (sub_left_le_of_le_add (Nat.lt_floor_add_one ((L' : ℝ) / L * l)).le)
  exact convex_Icc a b (he _) (he _) h₁ h₀ (sub_add_cancel _ _)

/-- The prediction shrinks the interval by the coefficient: interpolation stays in it, and the mean,
which is subtracted, is in it too. -/
private theorem SpreadLE.predict_mul {L' L : ℕ} (hL' : 1 ≤ L') (hL : 1 ≤ L) {d : ℕ → ℝ} {w : ℝ}
    (h : SpreadLE L' d w) : SpreadLE L (predict L' L d) (predictionCoeff L * w) := by
  obtain ⟨a, b, ha, hb, hw, h⟩ := h
  have hr := resample_mem hL' L ha hb h
  have hρ := predictionCoeff_nonneg L
  have hL₀ : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hL)
  set m := ∑ i ∈ Icc 1 L, (L : ℝ)⁻¹ • resample L' L d i with hm
  have hm' : m ∈ Set.Icc a b := (convex_Icc a b).sum_mem (fun _ _ => by positivity)
    (by simp [hL₀]) fun i _ => hr i
  have e (l : ℕ) : predict L' L d l = predictionCoeff L * (resample L' L d l - m) := by
    rw [predict, hm, ← smul_sum, smul_eq_mul]
    ring
  refine ⟨predictionCoeff L * (a - m), predictionCoeff L * (b - m),
    mul_nonpos_of_nonneg_of_nonpos hρ (by linarith [hm'.1]),
    mul_nonneg hρ (by linarith [hm'.2]), ?_, fun l _ => ?_⟩
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ
  · rw [e]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [(hr l).1]) hρ,
      mul_le_mul_of_nonneg_left (by linarith [(hr l).2]) hρ⟩

/-- The logarithms of the amplitudes of consecutive frames in the decoder, equation (77). Frame `t`
has `L t` harmonics and the residuals `T t`, and `x₀` are the logarithms for frame zero. -/
@[expose] noncomputable def logAmplitudes (L : ℕ → ℕ) (x₀ : ℕ → ℝ) (T : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => x₀
  | t + 1 => fun l => T (t + 1) l + predict (L t) (L (t + 1)) (logAmplitudes L x₀ T t) l

/-- The residuals cancel in the difference of two decoders. -/
private theorem logAmplitudes_succ_sub (L : ℕ → ℕ) (x₀ y₀ : ℕ → ℝ) (T : ℕ → ℕ → ℝ) (t : ℕ) :
    logAmplitudes L x₀ T (t + 1) - logAmplitudes L y₀ T (t + 1) =
      predict (L t) (L (t + 1)) (logAmplitudes L x₀ T t - logAmplitudes L y₀ T t) := by
  ext l
  rw [← predict_sub]
  exact add_sub_add_left_eq_sub _ _ _

variable {L : ℕ → ℕ} (hL : ∀ t, 1 ≤ L t) {x₀ y₀ : ℕ → ℝ} {e : ℝ}
  (h : ∀ l ∈ Icc 1 (L 0), |x₀ l - y₀ l| ≤ e)

include hL h

private theorem nonneg_of_abs_sub_le : 0 ≤ e :=
  (abs_nonneg _).trans (h 1 (mem_Icc.2 ⟨le_rfl, hL 0⟩))

/-- **The decoder recovers from errors.** If the logarithms for frame zero differ by at most `e` and
the residuals after it are the same, then the logarithms for frame `t` differ by at most `2 e` times
the product of the prediction coefficients of the frames up to `t`. The number of harmonics may
change in every frame. The factor 2 is there because the prediction subtracts the mean: an error of
one sign in one harmonic and of the other sign in the rest can grow in the first frame. -/
theorem abs_logAmplitudes_sub_le (T : ℕ → ℕ → ℝ) (t : ℕ) {l : ℕ} (hl : l ∈ Icc 1 (L t)) :
    |logAmplitudes L x₀ T t l - logAmplitudes L y₀ T t l| ≤
      (∏ s ∈ range t, predictionCoeff (L (s + 1))) * (2 * e) := by
  have he := nonneg_of_abs_sub_le hL h
  have key (t : ℕ) : SpreadLE (L t) (logAmplitudes L x₀ T t - logAmplitudes L y₀ T t)
      ((∏ s ∈ range t, predictionCoeff (L (s + 1))) * (2 * e)) := by
    induction t with
    | zero => exact ⟨-e, e, by linarith, he, by simp [two_mul], fun l hl => abs_le.1 (h l hl)⟩
    | succ t ih =>
      rw [logAmplitudes_succ_sub, prod_range_succ, mul_comm (∏ _ ∈ _, _), mul_assoc]
      exact ih.predict_mul (hL t) (hL (t + 1))
  obtain ⟨a, b, ha, hb, hw, hd⟩ := key t
  have := hd l hl
  rw [Pi.sub_apply] at this
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

/-- The coefficients are at most 0.7, so the difference is at most `2 e` times `0.7 ^ t`. -/
theorem abs_logAmplitudes_sub_le_pow (T : ℕ → ℕ → ℝ) (t : ℕ) {l : ℕ} (hl : l ∈ Icc 1 (L t)) :
    |logAmplitudes L x₀ T t l - logAmplitudes L y₀ T t l| ≤ 0.7 ^ t * (2 * e) := by
  have he := nonneg_of_abs_sub_le hL h
  refine (abs_logAmplitudes_sub_le hL h T t hl).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa using prod_le_prod₀ (s := range t) (fun s _ => predictionCoeff_nonneg (L (s + 1)))
    fun s _ => predictionCoeff_le (L (s + 1))

end Cslib.IMBE
