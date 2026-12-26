/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.LinearExamples

/-!
# Collected results: exact learning of parities
-/

register_result "odonnell-linear-examples" where
  title := "Exact polynomial-time learning of parities from uniform examples"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.43",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 90, parts (a)–(c)" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.uniform_dotProduct_eq_dotProduct,
    Cslib.MachineLearning.UniformLearning.uniform_exists_ne_forall_dotProduct_eq_le,
    Cslib.MachineLearning.UniformLearning.computableInPolyTime_parityMask,
    Cslib.MachineLearning.UniformLearning.learns_parity_of_add_four_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.length_sampleSystem,
    Cslib.MachineLearning.UniformLearning.length_parityMask,
    Cslib.MachineLearning.UniformLearning.parityMask_sampleSystem,
    Cslib.MachineLearning.UniformLearning.eval_parityCircuit,
    Cslib.MachineLearning.UniformLearning.size_parityCircuit_le
  ]
  scope := "Distinct parities agree on half the cube. For every target mask the probability \
    of ambiguity after m uniform examples is at most 2^n / 2^m. With m = n + 4, a native \
    multitape polynomial-time algorithm on the batch (unary width and framed dense rows) \
    outputs n bits describing a De Morgan circuit of size at most 4n + 1. Each bit directs \
    the circuit to skip that input or XOR it into a zero-initialized accumulator. The decoded \
    hypothesis has error zero except with probability at most 1/10. The remark about achieving \
    a matrix multiplication exponent is outside this result."
