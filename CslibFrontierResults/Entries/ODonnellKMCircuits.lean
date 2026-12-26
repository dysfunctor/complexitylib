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
  topic := "learning theory"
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
  scope := "The polynomial-time oracle machine takes unary n, d and m = 44 d² (n+2). \
    Its signed parity instructions encode a majority circuit with failure at most 1/10. \
    For ε > 0, choose d = ⌈(2+16M)/ε⌉ for ε/4-concentration on M unknown sets, or \
    d = ⌈2/ε + 32L²/ε²⌉ for spectral norm bounded by L. The search and estimation reuse \
    the same triples. With d = 8s² the classifier equals the target everywhere for \
    sparsity at most s. Taking s = 4^k includes depth-k trees and k-juntas, and \
    s = 2^(Ck) gives polynomial time in n and 2^k for each fixed C."
