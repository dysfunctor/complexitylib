/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.DistanceVote

/-!
# Collected results: a single batch and a distance-weighted vote
-/

register_result "odonnell-low-degree-distance-vote" where
  title := "One batch suffices for the Low-Degree Algorithm, and its vote depends on distance"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.41",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 90, Thm. 3.29 proof pp. 80–81" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.uniform_exists_abs_empiricalCoeff_sub_ge_sqrt_le,
    Cslib.MachineLearning.UniformLearning.lowDegreeHypothesis_eq_signRound_distance_vote
  ]
  scope := "For a Boolean target on n bits, one batch of m independent uniform examples, \
    m at least 160 (2 + (n^t)^2)^2 / ε, suffices to estimate all N Fourier coefficients of degree \
    at most t within √(ε / (4N)) simultaneously except with probability at most 1/10, for ε > 0. \
    For every batch the rounded hypothesis is the sign of the vote weighted by the sum of the \
    binary Krawtchouk polynomials of degrees 0 through t at Hamming distance, divided by m. \
    Sample and hypothesis statements only, with no machine running-time claim."
