/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.Dual
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Computability.DecisionTree.LinearThreshold
import CslibFrontier.Computability.DecisionTree.PathPartition

/-!
# Size and Fourier bounds for decision trees
-/

register_result "odonnell-decision-tree-minimum-size" where
  title := "Minimum size is attained by a decision tree without repeated queries"
  topic := "decision trees"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 3.14",
      locator := "arXiv:2105.10386v1, §3.2, printed p. 74" }
  ]
  theorems := [
    Cslib.DecisionTree.sizeComplexity_le_leafCount,
    Cslib.DecisionTree.exists_computes_leafCount_eq_sizeComplexity
  ]
  scope := "For any function on a finite Boolean cube there is a tree of minimum leaf \
    count with no repeated queries along a path. Output labels are arbitrary."

register_result "odonnell-decision-tree-map-dual" where
  title := "Duality preserves size and depth"
  topic := "decision trees"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.19",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 87" }
  ]
  theorems := [
    Cslib.DecisionTree.eval_mapDual,
    Cslib.DecisionTree.depth_mapDual,
    Cslib.DecisionTree.leafCount_mapDual,
    Cslib.DecisionTree.QueriesDistinctFrom.mapDual
  ]
  corollaries := [
    Cslib.DecisionTree.eval_map,
    Cslib.DecisionTree.depth_map,
    Cslib.DecisionTree.leafCount_map,
    Cslib.DecisionTree.QueriesDistinctFrom.map
  ]
  scope := "Swapping children and relabeling by g gives x ↦ g(f(¬x)), preserving leaf \
    count, depth and nonrepetition. Taking g to be real negation gives the dual. \
    The existing map operation with the same g computes output negation."

register_result "odonnell-decision-tree-path-partition" where
  title := "Subcube decomposition and real spectral bounds for decision trees"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Fact 3.15, Proposition 3.16 (items 1–3) and Exercise 3.30",
      locator := "arXiv:2105.10386v1, §§3.2 and 3.6, printed pp. 74 and 89" }
  ]
  theorems := [
    Cslib.DecisionTree.path_eq_iff_forall_mem_queries,
    Cslib.DecisionTree.QueriesDistinctFrom.exists_path_eq,
    Cslib.DecisionTree.exists_eval_eq_sum_subcube,
    Cslib.DecisionTree.card_filter_fourierCoeff_ne_zero_le,
    Cslib.DecisionTree.sum_abs_fourierCoeff_le_mul_leafCount,
    Cslib.DecisionTree.exists_le_abs_fourierCoeff_of_path
  ]
  corollaries := [
    Cslib.DecisionTree.fourierCoeff_eq_zero_of_depth_lt,
    Cslib.DecisionTree.leafCount_le_two_pow_depth
  ]
  scope := "A tree of depth k and size s computes a weighted sum of subcube indicators \
    with degree at most k. \
    Its real Fourier support has size at most s times 2^k and its spectral one-norm \
    is at most s times any bound on attained absolute values. A path of length d to \
    value b gives a coefficient of magnitude at least |b| / 2^d. All paths are \
    reachable under the book's nonrepetition rule."

register_result "odonnell-decision-list-linear-threshold" where
  title := "Decision lists are linear threshold functions"
  topic := "decision trees"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.23",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 87" }
  ]
  theorems := [
    Cslib.DecisionTree.IsDecisionList.isPTF_one
  ]
  scope := "For any Boolean decision tree with at least one leaf child at each node, \
    there is a real polynomial of degree at most one with strictly matching signs."
