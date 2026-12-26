/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.BucketTime

/-!
# Collected results: estimating a Fourier bucket by queries
-/

register_result "odonnell-bucket-time" where
  title := "Confidence-sensitive query estimation of a Fourier bucket weight"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 3.40",
      locator := "arXiv:2105.10386v1, §3.5, printed p. 84" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.BucketCounter.width_le,
    Cslib.MachineLearning.UniformLearning.BucketCounter.failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.BucketCounter.time_run
  ]
  scope := "Given the masks and externally initialized state for m = ⌈(2/ε²) log(2/δ)⌉, \
    the oracle machine estimates the bucket weight within ε except with probability at most δ. \
    The output counts negative signs relative to the initial round count. At the size of \
    the triple space the algorithm switches to exhaustive enumeration, keeping the binary \
    counters linear in n even for arbitrarily small δ. The clock is (min(m,2^(3n))+1) \
    times a polynomial in state width, hence poly(n,1/ε) log(1/δ) for 0 < δ ≤ 1/2."
