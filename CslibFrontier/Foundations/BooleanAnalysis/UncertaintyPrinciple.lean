/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Data.Finset.Density
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The uncertainty principle

A nonzero real function on the cube and its Fourier transform cannot both be sparse: the fraction
of inputs where `f` is nonzero times the number of sets where `f̂` is nonzero is at least one
[O'Donnell, Exercise 3.15][ODonnell2014]
(`BitString.one_le_dens_mul_card_fourierCoeff_ne_zero`). This is the book's
`sparsity(f) · sparsity(f̂) ≥ 1`, with the fractional sparsity `sparsity(f) = Pr_x[f(x) ≠ 0]` of
the exercise, here `dens {x | f x ≠ 0}`, and the Fourier sparsity `sparsity(f̂) = |supp f̂|` of
its Definition 3.9, a count. (Read with the fractional sparsity for `f̂` too, the claim would fail
for every character once `n ≥ 1`.) Multiplying by `2 ^ n` gives the counting form
`2 ^ n ≤ |supp f| · |supp f̂|` (`BitString.two_pow_card_le_card_mul_card_fourierCoeff_ne_zero`).
The module `AffineSupport` classifies the equality cases in part (d). The notes to §3.6
credit the uncertainty principle to Matolcsi and Szűcs (1973) [O'Donnell, §3.6][ODonnell2014].

The proof keeps the factor `(𝔼 |f|)²` on both sides so that normalization is unnecessary.
Cauchy–Schwarz on the support of `f` bounds this factor by `dens(G) 𝔼[f²]`. In the other
direction, Parseval and `|f̂(S)| ≤ 𝔼 |f|` give `𝔼[f²] ≤ |supp f̂| (𝔼 |f|)²`.

## Main results

* `Cslib.BitString.one_le_dens_mul_card_fourierCoeff_ne_zero`: the uncertainty principle.
* `Cslib.BitString.two_pow_card_le_card_mul_card_fourierCoeff_ne_zero`: its counting form.

## Usage

For a real function `f : (ι → Bool) → ℝ` over any finite coordinate type `ι` and `hf : f ≠ 0`,
`one_le_dens_mul_card_fourierCoeff_ne_zero hf` gives
`1 ≤ (dens {x | f x ≠ 0} : ℝ) * #{S | fourierCoeff f S ≠ 0}`, and
`two_pow_card_le_card_mul_card_fourierCoeff_ne_zero hf` gives the same with both factors counts,
`2 ^ Fintype.card ι ≤ #{x | f x ≠ 0} * #{S | fourierCoeff f S ≠ 0}`. The hypothesis is needed,
since for the zero function both supports are empty. Related pointwise bounds live in
`CslibFrontier.Foundations.BooleanAnalysis.Fourier` and apply to any `f`:
`BitString.abs_fourierCoeff_le_expect_abs f S : |fourierCoeff f S| ≤ 𝔼 x, |f x|` (the right side
is `Cslib.lpNorm 1 f` by `Cslib.lpNorm_one`, from `CslibFrontier.Foundations.Analysis.LpNorm`) and
`BitString.abs_le_sum_abs_fourierCoeff f x : |f x| ≤ ∑ S, |fourierCoeff f S|`. For a sum over a
subfamily `s` of sets, or with weights `c` that are not Fourier coefficients, use
`BitString.abs_sum_mul_chi_le s c x : |∑ S ∈ s, c S * chi ℝ S x| ≤ ∑ S ∈ s, |c S|`. The checked
clients in
[CslibFrontierTests/BooleanAnalysis.lean](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/BooleanAnalysis.lean)
show that the character `chi ℝ {0}` on two bits attains the bound (`4 · 1 = 2 ^ 2`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second moment is at most the Fourier sparsity times the squared first absolute
moment [O'Donnell, Exercise 3.15(b)][ODonnell2014]. -/
theorem expect_sq_le_card_fourierCoeff_ne_zero_mul (f : (ι → Bool) → ℝ) :
    𝔼 x, f x ^ 2 ≤ #{S | fourierCoeff f S ≠ 0} * (𝔼 x, |f x|) ^ 2 := by
  rw [expect_sq_eq_sum_fourierCoeff_sq, ← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ S with fourierCoeff f S ≠ 0, fourierCoeff f S ^ 2 :=
      (sum_filter_of_ne fun _ _ h => mt (fun e => by rw [e, zero_pow (by decide)]) h).symm
    _ ≤ _ := sum_le_sum fun S _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_fourierCoeff_le_expect_abs f S) _

/-- The support density times the second moment bounds the squared first absolute moment
[O'Donnell, Exercise 3.15(c)][ODonnell2014]. -/
theorem sq_expect_abs_le_dens_mul_expect_sq (f : (ι → Bool) → ℝ) :
    (𝔼 x, |f x|) ^ 2 ≤ (dens {x | f x ≠ 0} : ℝ) * 𝔼 x, f x ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ.filter fun x => f x ≠ 0) (f := fun x => |f x|)
  simp only [sq_abs] at h
  rw [sum_filter_of_ne fun _ _ h => abs_ne_zero.mp h,
    sum_filter_of_ne fun _ _ h => mt (fun e => by rw [e, zero_pow (by decide)]) h] at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, nnratCast_dens,
    div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

/-- **The uncertainty principle** [O'Donnell, Exercise 3.15][ODonnell2014]: if `f` is not
identically zero, the fraction of inputs where `f` is nonzero times the number of sets where `f̂` is
nonzero is at least one, `sparsity(f) · sparsity(f̂) ≥ 1`. -/
theorem one_le_dens_mul_card_fourierCoeff_ne_zero {f : (ι → Bool) → ℝ} (hf : f ≠ 0) :
    1 ≤ (dens {x | f x ≠ 0} : ℝ) * #{S : Finset ι | fourierCoeff f S ≠ 0} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  have hp : 0 < 𝔼 y, |f y| :=
    expect_pos' (fun _ _ => abs_nonneg _) ⟨x, mem_univ _, abs_pos.mpr hx⟩
  have h := (sq_expect_abs_le_dens_mul_expect_sq f).trans
    (mul_le_mul_of_nonneg_left (expect_sq_le_card_fourierCoeff_ne_zero_mul f) (by positivity))
  rw [← mul_assoc] at h
  exact le_of_mul_le_mul_right ((one_mul _).trans_le h) (pow_pos hp 2)

/-- **The uncertainty principle**, counting form: if `f` is not identically zero, the number of
inputs where `f` is nonzero times the number of sets where `f̂` is nonzero is at least the number
`2 ^ n` of inputs. -/
theorem two_pow_card_le_card_mul_card_fourierCoeff_ne_zero {f : (ι → Bool) → ℝ} (hf : f ≠ 0) :
    2 ^ Fintype.card ι ≤ #{x | f x ≠ 0} * #{S : Finset ι | fourierCoeff f S ≠ 0} := by
  have h := one_le_dens_mul_card_fourierCoeff_ne_zero hf
  rw [nnratCast_dens, Fintype.card_fun, Fintype.card_bool, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), one_mul] at h
  exact_mod_cast h

end Cslib.BitString
