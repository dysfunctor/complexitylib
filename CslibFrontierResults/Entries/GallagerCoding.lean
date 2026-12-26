/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.GallagerCoding

/-!
# Gallager's coding theorem
-/

register_result "gallager-coding-theorem" where
  title := "Gallager's coding theorem below finite-channel capacity"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.22", locator := "Ch. 4, Notes, p. 144" }
  ]
  theorems := [Cslib.Code.exists_injective_memorylessError_lt_four_mul_exp_gallagerRateExponent]
  corollaries := [Cslib.Probability.PMF.gallagerRateExponent_pos_of_lt_capacity,
    Cslib.Probability.PMF.hasDerivAt_gallagerExponent_zero,
    Cslib.Code.exists_injective_memorylessError_le_four_mul_gallager]
  review := .agentReviewed
  reviewNote := "Independent source check by Codex agent roth_source_review, non-author in a \
    separate context. Roth 2006, DOI 10.1017/CBO9780511808968, Ch. 4 Notes pp. 142–144 and \
    Ch. 1 pp. 3, 7–8, 23–24. The check matched code size, maximum error, exponent optimization, \
    capacity and units. Lean also permits zero block length and negative rates. The same \
    encoder works for all maximum-likelihood tie rules. The earlier fixed-parameter bound \
    retains its source check in PR #22440."
  scope := "For a finite memoryless channel and a rate R below its capacity in nats per use, \
    an injective code of size ceil(exp(nR)) has error strictly below 4 exp(-n E(R)) for \
    every codeword and every maximum-likelihood decoder. E(R) maximizes the single-letter \
    Gallager exponent minus ρR over input laws and ρ ∈ [0, 1], and is positive below \
    capacity. For q > 1, multiply the source's q-ary rate, capacity, and exponent by log q \
    to obtain these units. The derivative and the fixed-parameter bound are separate."
