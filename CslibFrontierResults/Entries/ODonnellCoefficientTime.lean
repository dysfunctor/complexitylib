/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.EmpiricalTime

/-!
# Collected results: estimating one coefficient from examples
-/

register_result "odonnell-coefficient-time" where
  title := "Streaming estimation of a Fourier coefficient on a supplied batch"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 3.30",
      locator := "arXiv:2105.10386v1, §3.4, printed p. 80" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.computableInO_coefficientTally,
    Cslib.MachineLearning.UniformLearning.tallyTime_le,
    Cslib.MachineLearning.UniformLearning.tallyMean_coefficientTally,
    Cslib.MachineLearning.UniformLearning.coefficientTally_failure_le,
    Cslib.MachineLearning.UniformLearning.ceil_estimationBudget_add_one_le
  ]
  scope := "The input is the mask and a batch of m independent uniform labeled examples. \
    The supplied batch size m = ⌈(2/ε²) log(2/δ)⌉ encodes the requested accuracy and confidence. \
    The unary output r represents (m-2r)/m. Its error is less than ε except with probability \
    at most δ. The deterministic multitape machine runs in O((m+1) poly(n)) time, hence \
    poly(n,1/ε) log(1/δ) for 0 < δ ≤ 1/2. The budget is selected externally. \
    No real-parameter input conversion or example acquisition is timed."
