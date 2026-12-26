/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.ConfidenceTime

/-!
# Collected results: testing and boosting from random examples
-/

register_result "odonnell-confidence-time" where
  title := "Checking a hypothesis and boosting confidence from random examples"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.40(a,b)",
      locator := "arXiv:2105.10386v1, §3.6, printed pp. 89–90, with §3.4, pp. 78–79" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.Validation.computableInO_boost,
    Cslib.MachineLearning.UniformLearning.Validation.boostTime_le,
    Cslib.MachineLearning.UniformLearning.Validation.exists_boost_counts,
    Cslib.MachineLearning.UniformLearning.Validation.boost_failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.Validation.computableInO_check,
    Cslib.MachineLearning.UniformLearning.Validation.checkTime_le,
    Cslib.MachineLearning.UniformLearning.Validation.check_failure_le,
    Cslib.MachineLearning.UniformLearning.Validation.computableInPolyTime_winner,
    Cslib.MachineLearning.UniformLearning.Validation.computableInPolyTime_runCode,
    Cslib.MachineLearning.UniformLearning.Validation.runCode_evalPrefix,
    Cslib.MachineLearning.UniformLearning.Validation.winner_eq_selectBest
  ]
  scope := "For positive accuracy and 0 < δ ≤ 1/2, supply independent batches, random tapes \
    and integer budgets. A polynomial-time evaluator checks agreement against the supplied \
    cutoff ⌈m(1-3ε/4)⌉ using m = ⌈(8/ε²) log(2/δ)⌉. For a trainer writing De Morgan codes in \
    polynomial time on T-padded inputs, the amplified learner streams the original codes and a \
    shared validation table into a description of the first highest-scoring circuit. \
    Generating this description takes poly(n,T,1/ε) log(1/δ) time. A separate polynomial-time \
    decoder returns the exact original gate list and output wire. Part (b) prints ε in the \
    polynomial. We use inverse accuracy as in (a). The analysis assumes the batch presentation \
    of the base learner and does not time example acquisition, conversion of a general \
    interactive machine, or expansion to a standalone gate list."
