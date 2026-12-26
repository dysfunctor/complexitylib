/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.SparseGranularity

/-!
# Fourier granularity from small support
-/

register_result "odonnell-sparse-granularity" where
  title := "Granularity and forbidden Fourier support sizes"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.32",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 89" }
  ]
  theorems := [
    Cslib.BitString.exists_expect_hyperplane_eq_fourierCoeff,
    Cslib.BitString.exists_fourierCoeff_eq_intCast_of_card_lt,
    Cslib.BitString.exists_fourierCoeff_signVal_eq_intCast_div_of_sparsity,
    Cslib.BitString.card_fourierCoeff_signVal_notMem
  ]
  scope := "For a real function with non-full Fourier support each nonzero coefficient \
    survives on some hyperplane as the correlation with the restricted character. For \
    Boolean signs of sparsity s greater than one the coefficients are integer multiples \
    of 2^(1-floor(log₂ s)). The proof inducts on a support bound by adding signed \
    translates. Parseval rules out support sizes 2, 3, 5, 6, 7 and 9."
