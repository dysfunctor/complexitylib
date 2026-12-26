/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Log/Base`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Elementary logarithm estimates

* `Cslib.ForMathlib.Real.div_mul_log_le_log`: the chord bound for the concave `log` on `[a, 1]`,
  `(1 - s) / (1 - a) · log a ≤ log s` for `0 < a ≤ s ≤ 1`, `a < 1`.
* `Cslib.ForMathlib.Real.exp_neg_mul_div_le_one_sub_pow`: `exp (-(n δ / (1 - δ))) ≤ (1 - δ)ⁿ`
  for `δ < 1`, a lower companion of Mathlib's `Real.one_sub_div_pow_le_exp_neg`.
* `Cslib.ForMathlib.Real.le_pow_ceil_logb`, `Cslib.ForMathlib.Real.pow_ceil_logb_le_mul`,
  `Cslib.ForMathlib.Real.ceil_logb_lt`: for `b > 1` and `x ≥ 1`, `k = ⌈log_b x⌉` satisfies
  `x ≤ bᵏ ≤ b x` and `k < (x - 1) / ln b + 1`.
-/

public section

open Real

namespace Cslib.ForMathlib.Real

/-- The chord bound for the concave `log` on `[a, 1]`: `(1 - s) / (1 - a) · log a ≤ log s` for
`0 < a ≤ s ≤ 1` and `a < 1`. -/
theorem div_mul_log_le_log {a s : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hs : a ≤ s) (hs₁ : s ≤ 1) :
    (1 - s) / (1 - a) * log a ≤ log s := by
  have h1a : 0 < 1 - a := by linarith
  set t := (1 - s) / (1 - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) h1a.le
  have ht1 : 0 ≤ 1 - t := by
    rw [sub_nonneg, div_le_one h1a]
    linarith
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 one_pos) ht0
    ht1 (by ring)
  have hs' : t • a + (1 - t) • (1 : ℝ) = s := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  rwa [hs', smul_eq_mul, smul_eq_mul, log_one, mul_zero, add_zero] at h

/-- `exp (-(n δ / (1 - δ))) ≤ (1 - δ)ⁿ` for `δ < 1`. -/
theorem exp_neg_mul_div_le_one_sub_pow {δ : ℝ} (hδ : δ < 1) (n : ℕ) :
    exp (-(n * δ / (1 - δ))) ≤ (1 - δ) ^ n := by
  have h1δ : 0 < 1 - δ := by linarith
  have e : (1 - δ) ^ n = exp (n * log (1 - δ)) := by
    rw [exp_natCast_mul, exp_log h1δ]
  rw [e]
  refine exp_le_exp.2 ?_
  have h := one_sub_inv_le_log_of_pos h1δ
  have : 1 - (1 - δ)⁻¹ = -(δ / (1 - δ)) := by field_simp; ring
  rw [this] at h
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  linarith [show (n : ℝ) * -(δ / (1 - δ)) = -(n * δ / (1 - δ)) by ring]

/-- For `b > 1` and `x > 0`, `x ≤ b ^ ⌈log_b x⌉₊`. -/
theorem le_pow_ceil_logb {b x : ℝ} (hb : 1 < b) (hx : 0 < x) : x ≤ b ^ ⌈logb b x⌉₊ := by
  rw [← rpow_natCast]
  calc x = b ^ logb b x := (rpow_logb (by linarith) hb.ne' hx).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)

/-- For `b > 1` and `x ≥ 1`, `b ^ ⌈log_b x⌉₊ ≤ b x`. -/
theorem pow_ceil_logb_le_mul {b x : ℝ} (hb : 1 < b) (hx : 1 ≤ x) : b ^ ⌈logb b x⌉₊ ≤ b * x := by
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  rw [← rpow_natCast]
  calc b ^ (⌈logb b x⌉₊ : ℝ) ≤ b ^ (logb b x + 1) :=
        rpow_le_rpow_of_exponent_le hb.le (Nat.ceil_lt_add_one (logb_nonneg hb hx)).le
    _ = b * x := by rw [rpow_add hb0, rpow_logb hb0 hb.ne' hx0, rpow_one]; ring

/-- For `b > 1` and `x ≥ 1`, `⌈log_b x⌉₊ < (x - 1) / ln b + 1`. -/
theorem ceil_logb_lt {b x : ℝ} (hb : 1 < b) (hx : 1 ≤ x) :
    (⌈logb b x⌉₊ : ℝ) < (x - 1) / log b + 1 := by
  have hlt := Nat.ceil_lt_add_one (logb_nonneg hb hx)
  have h : logb b x ≤ (x - 1) / log b :=
    div_le_div_of_nonneg_right (log_le_sub_one_of_pos (by linarith)) (log_pos hb).le
  linarith

end Cslib.ForMathlib.Real
