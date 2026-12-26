/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.QueryTime

/-!
# Collected results: Goldreich–Levin for rational-valued functions
-/

register_result "odonnell-rational-list" where
  title := "Listing the heavy Fourier coefficients of a bounded rational function"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.42",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 90" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_listHeavyRat,
    Cslib.MachineLearning.UniformLearning.eval_listHeavyRat,
    Cslib.MachineLearning.UniformLearning.listHeavyRat_failure_le
  ]
  scope := "For rational targets bounded by one in absolute value, use binary rational \
    replies of length at most B. Supply n, d = ⌈8/τ²⌉ and m = max B (44 d² (n+2)) in unary. \
    The oracle machine runs in polynomial time in those parameters, hence polynomial in n \
    and 1/τ for polynomial B. For 0 < τ ≤ 1, except with probability at most 1/10, it \
    lists all masks of coefficient magnitude at least τ and only masks strictly above τ/2, \
    without duplicates and with at most 4/τ² outputs."
