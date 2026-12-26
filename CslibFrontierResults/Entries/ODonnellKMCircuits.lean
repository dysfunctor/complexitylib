/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.CircuitLearning

/-!
# Collected results: query learning with circuit output
-/

register_result "odonnell-km-circuits" where
  title := "Query learning from concentration, spectral norm and sparsity"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Theorems 3.37–3.38 and Exercise 3.37",
      locator := "arXiv:2105.10386v1, §§3.5–3.6, printed pp. 83 and 89" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_kmCode,
    Cslib.MachineLearning.UniformLearning.kmCode_learns_concentrated,
    Cslib.MachineLearning.UniformLearning.kmCode_learns_spectralNorm,
    Cslib.MachineLearning.UniformLearning.kmCode_learns_sparse,
    Cslib.MachineLearning.UniformLearning.kmCode_learns_depth,
    Cslib.MachineLearning.UniformLearning.kmCode_learns_junta
  ]
  scope := "The membership-query machine takes unary dimension, class bound and inverse \
    accuracy. It computes the search parameter and sample count, reuses the same triples \
    for search and estimation and emits signed parity instructions for a strict-majority \
    circuit. For ε > 0 use ⌈1/ε⌉ with bound M for ε/4-concentration on M unknown sets or \
    ⌈L⌉ for spectral norm at most L. Failure probability is at most 1/10. With inverse \
    accuracy input 0 the classifier is exact with the same success probability for \
    sparsity at most the supplied bound s. Taking s = 4^k covers depth-k trees and \
    k-juntas. Each fixed s = 2^(Ck) gives time polynomial in n and 2^k. The verified \
    circuit interpretation does not require writing out the expanded gate list."
