/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import Mathlib.Analysis.Normed.Lp.PiLp
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.Analysis.Normed.PiLpComparison
import Mathlib.Algebra.Order.Chebyshev

/-!
# Spectral norms on the Boolean cube

The spectral `p`-norm [O'Donnell, Definition 3.8][ODonnell2014] is the counting-measure
`PiLp` norm `‖WithLp.toLp p (fourierCoeff f)‖`. This gives the maximum coefficient magnitude
at infinity and the usual sum of magnitudes at one. At two, Parseval identifies the spectral
norm with the root mean square on the input cube. For exponents strictly between zero and one
the same formula gives a quasi-norm.

## Main results

* `Cslib.BitString.norm_fourierCoeff_le_sqrt_expect_sq` bounds every spectral norm of
  exponent at least two by the root mean square.
* `Cslib.BitString.sum_abs_fourierCoeff_le_sqrt` gives the sharp upper bound on the one-norm.
* `Cslib.BitString.exists_card_le_one_norm_fourierCoeff_top_eq_of_monotone` locates a largest
  coefficient of a monotone Boolean function at degree zero or one.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §§3.2 and 3.6.
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Cslib.BitString

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Above exponent two the spectral norm is bounded by the root mean square.
This combines Parseval with [O'Donnell, Exercise 3.8][ODonnell2014], the exponent comparison
`Cslib.ForMathlib.PiLp.norm_toLp_le_of_exponent_le` applied to the coefficient vector. -/
theorem norm_fourierCoeff_le_sqrt_expect_sq {p : ℝ≥0∞} (hp : 2 ≤ p) (f : (ι → Bool) → ℝ) :
    ‖WithLp.toLp p (fourierCoeff f)‖ ≤ √(𝔼 x, f x ^ 2) := by
  refine (ForMathlib.PiLp.norm_toLp_le_of_exponent_le zero_lt_two hp (fourierCoeff f)).trans_eq ?_
  rw [PiLp.norm_eq_of_L2, expect_sq_eq_sum_fourierCoeff_sq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Spectral one-norm bound** [O'Donnell, Exercise 3.14][ODonnell2014]. When the second
moment is at most one this is at most `√(2ⁿ)`. -/
theorem sum_abs_fourierCoeff_le_sqrt (f : (ι → Bool) → ℝ) :
    ∑ S, |fourierCoeff f S| ≤ √(2 ^ Fintype.card ι * 𝔼 x, f x ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, sq_abs,
    expect_sq_eq_sum_fourierCoeff_sq] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun S => |fourierCoeff f S|))

/-- The inner product mod two attains the spectral one-norm bound on every even number
of coordinates [O'Donnell, Exercise 3.14][ODonnell2014]. -/
theorem sum_abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits (n : ℕ) :
    ∑ S, |fourierCoeff (fun z : BitString (n + n) => signVal (fstBits z ⬝ᵥ sndBits z)) S| =
      (2 : ℝ) ^ n := by
  simp only [abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits, sum_const, card_univ,
    Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, mul_one_div, mul_div_cancel_right₀ _ (pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0))]

/-- Every nonconstant Fourier term of a monotone Boolean function is dominated by the
coefficient on any one of its coordinates [O'Donnell, Exercise 3.10][ODonnell2014]. -/
theorem abs_fourierCoeff_le_singleton_of_monotone {f : (ι → Bool) → Bool} (hf : Monotone f)
    {S : Finset ι} {i : ι} (hi : i ∈ S) :
    |fourierCoeff (fun x => signVal (f x)) S| ≤ fourierCoeff (fun x => signVal (f x)) {i} := by
  have h := abs_fourierCoeff_le_expect_abs (derivative i (fun x => signVal (f x))) (S.erase i)
  simpa only [fourierCoeff_derivative, notMem_erase, ite_false, insert_erase hi,
    abs_of_nonneg (derivative_signVal_nonneg_of_monotone hf i _),
    ← fourierCoeff_singleton_eq_expect_derivative] using h

/-- The spectral maximum of a monotone Boolean function is attained at degree zero or one
[O'Donnell, Exercise 3.10][ODonnell2014]. This also covers the cube with no coordinates. -/
theorem exists_card_le_one_norm_fourierCoeff_top_eq_of_monotone {f : (ι → Bool) → Bool}
    (hf : Monotone f) :
    ∃ S : Finset ι, #S ≤ 1 ∧
      ‖WithLp.toLp ∞ (fourierCoeff (fun x => signVal (f x)))‖ =
        |fourierCoeff (fun x => signVal (f x)) S| := by
  let c := fourierCoeff (fun x => signVal (f x))
  obtain ⟨S, -, hS⟩ := exists_max_image univ (fun T => |c T|) univ_nonempty
  have he : ‖WithLp.toLp ∞ c‖ = |c S| := by
    rw [PiLp.norm_eq_ciSup]
    simp only [Real.norm_eq_abs]
    exact le_antisymm (ciSup_le fun T => hS T (mem_univ T))
      (le_ciSup (Set.finite_range (fun T => |c T|)).bddAbove S)
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨∅, by simp, he⟩
  exact ⟨{i}, by simp, he.trans (le_antisymm
    ((abs_fourierCoeff_le_singleton_of_monotone hf hi).trans (le_abs_self _))
    (hS {i} (mem_univ _)))⟩

end Cslib.BitString
