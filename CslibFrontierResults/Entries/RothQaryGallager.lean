/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.QaryGallager

/-!
# Roth's q-ary symmetric-channel Gallager exponent
-/

register_result "qary-symmetric-gallager-exponent" where
  title := "Gallager's optimized exponent for the q-ary symmetric channel"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 4.7", locator := "Ch. 4, Notes, pp. 145–146" }
  ]
  theorems := [Cslib.Code.gallagerRateExponent_qarySymmetric_eq_linear,
    Cslib.Code.gallagerRateExponent_qarySymmetric_of_critical_le]
  corollaries := [Cslib.Code.gallagerExponent_qarySymmetric_le_uniform,
    Cslib.Code.gallagerExponent_qarySymmetric_uniform,
    Cslib.Code.gallagerCriticalCrossover_eq]
  review := .agentReviewed
  reviewNote := "Independent source check by Codex agent roth_examples_source, separate context, \
    against Roth 2006, Ch. 4 pp. 145–146 and Ch. 1 pp. 4–5. The review matched the uniform \
    input optimization, critical crossover, entropy inverse and two rate formulas. Lean uses \
    nats, also includes negative rates in the low branch, and includes the upper endpoint in \
    each branch. Under Lean’s totalized real operations, the uniform-input finite-sum identity \
    extends to every real parameter. The optimization remains on [0,1]. The explicit optimizing \
    parameter and the numerical plot remain outside the formalized formulas. Lean also includes \
    the endpoint channels p = 0 and p = 1 in the linear branch, and p = 0 and p = 1−1/q in \
    the higher-rate branch."
  scope := "The diagonal channel mass is 1−p and each other output has mass p/(q−1). With rate \
    and exponent in nats per use, the optimized exponent uses parameter one below the critical \
    rate, giving log q − 2 log(sqrt(1−p) + sqrt(p(q−1))) − R. From the critical rate to capacity \
    it is binary relative entropy from the inverse-entropy crossover to p. The higher-rate \
    formula holds on 0 ≤ p ≤ 1−1/q. The finite additive alphabet realizes the symmetric law."
