/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.ExactTime

/-!
# Collected results: exact learning of low-degree functions
-/

register_result "odonnell-exact-time" where
  title := "Exact learning of low-degree functions from random examples"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 3.36",
      locator := "arXiv:2105.10386v1, §3.4, printed p. 82 and Exercise 3.36 on p. 89" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.computableInO_exactVotes,
    Cslib.MachineLearning.UniformLearning.exactTime_le,
    Cslib.MachineLearning.UniformLearning.eval_exactVotes,
    Cslib.MachineLearning.UniformLearning.exactVotes_learns
  ]
  scope := "For k ≥ 1, supply unary degree k, scale 2^(k−1) and a dense batch of \
    2 · 4^k · (20+2n) independent uniform labeled examples. One multitape machine enumerates \
    the masks, rounds and writes signed parity instructions for a strict-majority circuit \
    in time (n^k + 1) poly(n,2^k), including dimension zero. On degree at most k, the \
    circuit has zero error with probability at least 9/10. The example source supplies the \
    batch. The output uses compact circuit code with a verified De Morgan interpretation."
