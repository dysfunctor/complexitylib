/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Probability.PMF.Expect

/-!
# Jensen's Inequality for Square Roots of PMF Expectations

Provides `tsum_mul_sqrt_le_sqrt_tsum` (`E[√f] ≤ √E[f]`) for bounded nonnegative real-valued
scores under a `PMF`, factored out of `CslibFrontier.Probability.PMF.Expect` to avoid pulling
`Mathlib.Analysis.Real.Sqrt` into its transitive importer set.

## Main results

* `Cslib.Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum`: `E[√f] ≤ √E[f]` for a nonnegative score
  bounded by `B`.
-/

public section

namespace Cslib.Probability.PMF

/-- Jensen's inequality `E[√f] ≤ √E[f]` for a nonnegative score bounded by `B`. -/
theorem tsum_mul_sqrt_le_sqrt_tsum {α : Type*} (μ : PMF α) {f : α → ℝ} (B : ℝ)
    (h0 : ∀ a, 0 ≤ f a) (hB : ∀ a, f a ≤ B) :
    (∑' a, (μ a).toReal * Real.sqrt (f a)) ≤ Real.sqrt (∑' a, (μ a).toReal * f a) := by
  by_cases hpos : 0 < B
  · have h := sq_tsum_le_tsum_sq μ (g := fun a => Real.sqrt (f a / B))
      (fun _ => Real.sqrt_nonneg _) fun a => Real.sqrt_le_one.mpr ((div_le_one hpos).mpr (hB a))
    simp only [Real.sq_sqrt (div_nonneg (h0 _) hpos.le)] at h
    have hle := Real.le_sqrt_of_sq_le h
    have hL : (fun a => (μ a).toReal * Real.sqrt (f a / B)) =
        fun a => (Real.sqrt B)⁻¹ * ((μ a).toReal * Real.sqrt (f a)) := by
      funext a; rw [Real.sqrt_div (h0 a), div_eq_inv_mul]; ring
    have hR : (fun a => (μ a).toReal * (f a / B)) = fun a => B⁻¹ * ((μ a).toReal * f a) := by
      funext a; rw [div_eq_inv_mul]; ring
    rw [hL, hR, tsum_mul_left, tsum_mul_left, Real.sqrt_mul (inv_nonneg.mpr hpos.le),
      Real.sqrt_inv] at hle
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr (Real.sqrt_pos.mpr hpos))).mp hle
  · have hzero : ∀ a, f a = 0 := fun a => le_antisymm ((hB a).trans (not_lt.mp hpos)) (h0 a)
    simp [hzero]

end Cslib.Probability.PMF
