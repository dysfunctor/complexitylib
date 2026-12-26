/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.ReadOnce

/-!
# Relevant coordinates and influences in complete read-once trees
-/

register_result "odonnell-complete-read-once-trees" where
  title := "The junta lower bound and exact influences of complete read-once trees"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercises 3.24 and 3.25",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 87" }
  ]
  theorems := [
    Cslib.DecisionTree.IsCompleteReadOnce.depth_eq,
    Cslib.DecisionTree.IsCompleteReadOnce.expect_ne,
    Cslib.DecisionTree.IsCompleteReadOnce.influence_eq,
    Cslib.DecisionTree.influence_eq_zero_of_notMem_allQueries,
    Cslib.DecisionTree.IsCompleteReadOnce.totalInfluence_eq,
    Cslib.DecisionTree.exists_isCompleteReadOnce,
    Cslib.DecisionTree.IsCompleteReadOnce.filter_relevant_eq,
    Cslib.DecisionTree.exists_degree_le_card_relevant_eq
  ]
  scope := "A complete depth-k tree with distinct internal variables and opposite sibling \
    leaves realizes 2^k - 1 relevant variables at degree at most k. The influence at \
    level d is 1/2^d on the last level and 1/2^(d+1) earlier. Unused variables have \
    zero influence. Total influence is (k+1)/2 for positive depth and zero for a leaf."
