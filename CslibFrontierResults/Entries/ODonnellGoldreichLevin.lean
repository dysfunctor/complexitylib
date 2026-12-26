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
# Collected results: the Goldreich–Levin algorithm
-/

register_result "odonnell-goldreich-levin" where
  title := "The Goldreich–Levin algorithm with a worst-case polynomial clock"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Goldreich–Levin Theorem",
      locator := "arXiv:2105.10386v1, §3.5, printed p. 83 and proof pp. 84–85" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_listHeavy,
    Cslib.MachineLearning.UniformLearning.eval_listHeavy,
    Cslib.MachineLearning.UniformLearning.uniform_not_accurate_prefix_le,
    Cslib.MachineLearning.UniformLearning.listHeavy_failure_le
  ]
  scope := "Given Boolean membership queries and 0 < τ ≤ 1, set d = ⌈8/τ²⌉ and \
    m = 44 d² (n+2). A native oracle machine, polynomial in the unary parameters n, d, m, \
    outputs a duplicate-free list including all masks of coefficient magnitude at least τ, \
    only masks of magnitude strictly above τ/2 and at most 4/τ² masks, except with probability \
    at most 1/10. The integer parameters are supplied. The machine samples m independent \
    triples, reuses them across all prefixes and caps the search even on bad samples."
