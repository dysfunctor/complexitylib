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
  title := "Streaming estimation of a Fourier coefficient from accuracy and confidence inputs"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 3.30",
      locator := "arXiv:2105.10386v1, §3.4, printed p. 80" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.computableInO_coefficientRequest,
    Cslib.MachineLearning.UniformLearning.computableInO_coefficientTally,
    Cslib.MachineLearning.UniformLearning.estimationTime_le,
    Cslib.MachineLearning.UniformLearning.estimate_failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.tallyTime_le,
    Cslib.MachineLearning.UniformLearning.tallyMean_coefficientTally,
    Cslib.MachineLearning.UniformLearning.coefficientTally_failure_le
  ]
  scope := "For 0 < ε, δ ≤ 1/2 the inputs are a mask and separate unary precisions \
    a = ⌈1/ε⌉ and b = ⌈log(2/δ)⌉. The first multitape machine requests m = 2a²b independent \
    uniform labeled examples. The second reads the mask and framed response and emits a \
    unary count r representing (m-2r)/m with the known request length. Error is below ε \
    except with probability at most δ. Both stages together take poly(n,1/ε) log(1/δ) time, \
    including response length. The example service supplies the labels. The precision \
    inputs are finite encodings, with no conversion from arbitrary real numbers."
