/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.ConditionalDensity
import CslibFrontier.Foundations.BooleanAnalysis.RandomThreshold

/-!
# Densities and rounding for real functions on the cube
-/

register_result "odonnell-coordinate-density" where
  title := "Marginal and conditional densities on a Boolean cube"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.29",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 88" }
  ]
  theorems := [
    Cslib.BitString.expect_coordinateMarginal_mul,
    Cslib.BitString.expect_ite_pattern_eq,
    Cslib.BitString.coordinateMarginal_nonneg,
    Cslib.BitString.conditionalDensity_nonneg_and_expect_eq_one,
    Cslib.BitString.expect_conditionalDensity_mul,
    Cslib.BitString.coordinateMarginal_eq_sum,
    Cslib.BitString.fourierCoeff_div_projectionAverage
  ]
  corollaries := [Cslib.BitString.expect_coordinateMarginal]
  scope := "The density on selected coordinates averages over all completions. On a \
    positive-mass pattern the conditional density on free coordinates divides the \
    restricted density by this average. Both formulas are verified on arbitrary real \
    tests. Fourier formulas use dummy coordinates to keep the ambient cube fixed."

register_result "odonnell-randomized-threshold" where
  title := "Randomized threshold rounding halves the mean absolute error bound"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.34",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 89" }
  ]
  theorems := [Cslib.BitString.integral_hammingDist_signRound_div_le]
  scope := "For Boolean targets read as signs and real scores on any finite domain, \
    average relative Hamming distance over one shared uniform threshold is at most \
    half the mean absolute error. The integral over (-1,1] divided by two represents \
    the uniform distribution on [-1,1]. Equality at the threshold rounds to +1."
