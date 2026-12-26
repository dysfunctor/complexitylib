/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.LowDegreeTime
import CslibFrontier.MachineLearning.UniformLearning.LowDegreeClasses

/-!
# Collected results: the Low-Degree Algorithm
-/

register_result "odonnell-low-degree-time" where
  title := "The Low-Degree Algorithm and four applications"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Low-Degree Algorithm and Corollaries 3.32–3.35",
      locator := "arXiv:2105.10386v1, §3.4, printed pp. 81–82" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.computableInPolyTime_lowDegreeVotes,
    Cslib.MachineLearning.UniformLearning.lowDegreeMasks_perm,
    Cslib.MachineLearning.UniformLearning.lowDegreeLearner_eq_spectrumCircuit,
    Cslib.MachineLearning.UniformLearning.length_encDegreeSample,
    Cslib.MachineLearning.UniformLearning.lowDegree_batch_bounds,
    Cslib.MachineLearning.UniformLearning.add_one_pow_min_le_two_add_sq,
    Cslib.MachineLearning.UniformLearning.learns_lowDegreeVotes
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.lowDegreeLearner_learns_totalInfluence_le,
    Cslib.MachineLearning.UniformLearning.lowDegreeLearner_learns_monotone,
    Cslib.MachineLearning.UniformLearning.lowDegreeLearner_learns_noiseSensitivity_le,
    Cslib.MachineLearning.UniformLearning.lowDegreeLearner_learns_decisionTreeClass
  ]
  scope := "For 0 < ε ≤ 1/2 and weight at most ε/2 above degree t ≥ 1, use the unary \
    cutoff min(t,n) and a uniform batch of ⌈80 (n+1)^(2 min(t,n)) / ε⌉ examples. The machine \
    generates all masks and outputs signed parity instructions for a majority circuit. \
    Failure is at most 1/10. Time is polynomial in n^t and 1/ε. The learner equality \
    and batch bounds transfer the four sample theorems at degrees ⌈2K/ε⌉ for K ≥ 1, \
    ⌈2√n/ε⌉, ⌈1/η⌉ for 0 < η ≤ 1/2 and ⌈log₂(s/ε)⌉ for s ≥ 1 respectively. \
    The asymptotic forms in the book follow for n ≥ 2."
