/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.HeavyParity

/-!
# Collected results: a heavy parity by self-correction
-/

register_result "odonnell-heavy-parity" where
  title := "Finding a parity of correlation strictly above one half in absolute value"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.44",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 90" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_heavyParity,
    Cslib.MachineLearning.UniformLearning.heavyParity_failure_le
  ]
  scope := "Uniqueness is odonnell-unique-large-fourier-coeff. If a mask \
    has magnitude at least 1/2 + ε for ε > 0, the uniform oracle machine outputs its \
    characteristic word except with probability at most 1/10. Its polynomial clock uses \
    unary dimension n and unary d with d ε ≥ 1, so take d equal to the ceiling of 1/ε. \
    It samples 6 n d² independent uniform points internally, compares labels before and \
    after each coordinate flip and takes a majority per coordinate. This covers all \
    promised thresholds τ ≥ 1/2 + ε, without requiring τ as input."
