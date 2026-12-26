/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Normed.PiLpComparison
import CslibFrontier.Foundations.BooleanAnalysis.SpectralLp
import CslibFrontier.Foundations.BooleanAnalysis.SpectralAntiConcentration

/-!
# Comparing spectral norms and locating Fourier weight
-/

register_result "odonnell-spectral-norm-comparison" where
  title := "Spectral norms decrease with the exponent"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.8",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 86" }
  ]
  theorems := [
    Cslib.ForMathlib.PiLp.norm_toLp_le_of_exponent_le
  ]
  corollaries := [
    Cslib.BitString.norm_fourierCoeff_le_sqrt_expect_sq
  ]
  scope := "For 0 < p ≤ q ≤ ∞, the counting-measure PiLp norm of any finite vector, in \
    particular the Fourier coefficients of a real function on a binary cube, decreases \
    with the exponent. For p ≥ 2, Parseval bounds the spectral p-norm by the root \
    mean square of the function."

register_result "odonnell-spectral-norm-extrema" where
  title := "Sharp spectral one-norm and largest coefficients of monotone functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercises 3.10 and 3.14",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 86" }
  ]
  theorems := [
    Cslib.BitString.abs_fourierCoeff_le_singleton_of_monotone,
    Cslib.BitString.exists_card_le_one_norm_fourierCoeff_top_eq_of_monotone,
    Cslib.BitString.sum_abs_fourierCoeff_le_sqrt,
    Cslib.BitString.sum_abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits
  ]
  scope := "For monotone Boolean f read as signs, |f̂(S)| ≤ f̂({i}) whenever i ∈ S and some \
    mask of size at most one attains the maximum magnitude. The spectral one-norm is bounded \
    by √(2^n E[f²]), with equality for inner product on n = m+m bits."

register_result "odonnell-spectral-anti-concentration" where
  title := "Flat spectra and a corrected high-degree bound for random Boolean functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.35 (corrected cutoff in part b)",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 89" }
  ]
  theorems := [
    Cslib.BitString.half_lt_sum_fourierCoeff_sq_innerProduct,
    Cslib.BitString.card_le_two_mul_card_large_fourier_tail,
    Cslib.BitString.card_large_fourier_tail_two
  ]
  scope := "On 2m bits the inner product leaves more than half the weight outside every \
    family of fewer than half the masks. For 2t < n, at least half of all n-bit Boolean \
    functions have Fourier weight greater than 1/4 above degree t. This gives the printed \
    floor(n/2) cutoff for odd n. For positive even n use t = n/2 − 1. With the printed t = 1 \
    at n = 2 exactly two of the sixteen functions qualify, disproving the unqualified claim."
