/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field

/-!
# Softmax Probability Distribution

Defines the unscaled real softmax map `softmax f i = Real.exp (f i) / ∑ j, Real.exp (f j)` over any
finite index type `[Fintype ι]`, and proves positivity, nonnegativity, unit upper bound,
normalization on nonempty domains, and constant-shift invariance.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.ForMathlib.softmax`: normalized exponential weights `Real.exp (f i) / ∑ j, Real.exp (f j)`.

## Main results

* `Cslib.ForMathlib.softmax_pos`, `Cslib.ForMathlib.softmax_nonneg`,
  `Cslib.ForMathlib.softmax_apply_le_one`, `Cslib.ForMathlib.sum_softmax_eq_one`,
  `Cslib.ForMathlib.softmax_sub_const`: positivity, nonnegativity, upper bound, normalization, and
  constant-shift invariance of `softmax`.
-/

public section

namespace Cslib.ForMathlib

/-- Unscaled real softmax `Real.exp (f i) / ∑ j, Real.exp (f j)` on a finite index type. -/
@[expose] noncomputable def softmax {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (f i) / ∑ j : ι, Real.exp (f j)

/-- Every entry of `softmax f` is strictly positive. -/
theorem softmax_pos {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : 0 < softmax f i :=
  div_pos (Real.exp_pos (f i))
    (Finset.sum_pos (fun j _ => Real.exp_pos (f j)) ⟨i, Finset.mem_univ i⟩)

/-- Every entry of `softmax f` is nonnegative. -/
theorem softmax_nonneg {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : 0 ≤ softmax f i :=
  (softmax_pos f i).le

/-- Every entry of `softmax f` is at most `1`. -/
theorem softmax_apply_le_one {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : softmax f i ≤ 1 := by
  have hS : 0 < ∑ j : ι, Real.exp (f j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos (f j)) ⟨i, Finset.mem_univ i⟩
  exact (div_le_one hS).mpr
    (Finset.single_le_sum (fun j _ => (Real.exp_pos (f j)).le) (Finset.mem_univ i))

/-- On any nonempty finite index type, the entries of `softmax f` sum to `1`. -/
theorem sum_softmax_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∑ i : ι, softmax f i = 1 := by
  have hS : (∑ j : ι, Real.exp (f j)) ≠ 0 :=
    (Finset.sum_pos (fun j _ => Real.exp_pos (f j)) Finset.univ_nonempty).ne'
  simp only [softmax, ← Finset.sum_div, div_self hS]

/-- Constant-shift invariance: subtracting `c` from every entry leaves `softmax` unchanged. -/
theorem softmax_sub_const {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) (i : ι) :
    softmax (fun j => f j - c) i = softmax f i := by
  have hc : (Real.exp c)⁻¹ ≠ 0 := inv_ne_zero (Real.exp_pos c).ne'
  simp only [softmax, sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← Finset.sum_mul,
    mul_div_mul_right _ _ hc]

end Cslib.ForMathlib
