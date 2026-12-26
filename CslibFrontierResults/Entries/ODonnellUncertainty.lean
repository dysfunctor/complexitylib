/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.AffineSupport
import CslibFrontier.Foundations.BooleanAnalysis.UncertaintyPrinciple
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Collected results: the uncertainty principle
-/

register_result "odonnell-hausdorff-young-special-cases" where
  title := "Fourier coefficients are bounded by the L¹ norm, and values by the spectral 1-norm"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.9",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 86" }
  ]
  theorems := [
    Cslib.BitString.abs_fourierCoeff_le_expect_abs,
    Cslib.BitString.abs_le_sum_abs_fourierCoeff
  ]
  scope := "Every real function f on the cube (ι → Bool) over a finite coordinate type: \
    |fourierCoeff f S| ≤ 𝔼 x, |f x| for every S (the book's ‖f̂‖∞ ≤ ‖f‖₁, stated per \
    coefficient) and |f x| ≤ ∑ S, |fourierCoeff f S| for every x (‖f‖∞ ≤ ‖f̂‖₁, stated per \
    input). The book's general Hausdorff–Young Inequality is not formalized."

register_result "odonnell-uncertainty-principle" where
  title := "Uncertainty principle on the Boolean cube"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.15",
      locator := "arXiv:2105.10386v1, §3.6, printed pp. 86–87; Definition 3.9 on printed p. 72" }
  ]
  theorems := [
    Cslib.BitString.expect_sq_le_card_fourierCoeff_ne_zero_mul,
    Cslib.BitString.one_le_dens_mul_card_fourierCoeff_ne_zero,
    Cslib.BitString.two_pow_card_le_card_mul_card_fourierCoeff_ne_zero
  ]
  corollaries := [
    Fintype.sq_expect_le_dens_mul_expect_sq,
    Cslib.BitString.card_mul_card_fourierCoeff_ne_zero_eq_iff
  ]
  scope := "Every real function f ≠ 0 on the cube (ι → Bool) over a finite coordinate type: \
    1 ≤ (dens {x | f x ≠ 0} : ℝ) * #{S | fourierCoeff f S ≠ 0}, the book's \
    sparsity(f) · sparsity(f̂) ≥ 1 with the fractional sparsity Pr_x[f(x) ≠ 0] of f and the \
    Fourier sparsity |supp f̂| of Definition 3.9 (a count). Part (c) uses the shared second \
    moment bound at |f|. Both bounds retain the factor (𝔼 |f|)², so no normalization is \
    needed. Equality holds exactly for a character times a nonzero scalar on an affine \
    subspace and zero elsewhere."

register_result "odonnell-affine-indicator-gap" where
  title := "Spectral gap for indicators of non-affine sets"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.13 (nonempty set correction)",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 86" }
  ]
  theorems := [
    Cslib.BitString.empty_not_coset_and_sum_abs_fourierCoeff_eq_zero,
    Cslib.BitString.exists_affine_plane_of_not_affine,
    Cslib.BitString.three_halves_le_sum_abs_fourierCoeff_of_not_affine
  ]
  scope := "A non-affine set misses exactly one point of some four-point affine plane. \
    Subtracting half the point density from the plane density gives a test with all \
    Fourier magnitudes 1/2 and inner product 3/4 with the indicator. The indicator’s spectral \
    one-norm is at least 3/2. The printed noncoset hypothesis admits the empty set because \
    cosets are nonempty. Mathlib includes the empty set as affine, so it does not satisfy \
    the Lean non-affineness hypothesis."
