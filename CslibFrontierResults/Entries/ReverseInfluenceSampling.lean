/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.ReverseInfluenceSampling

/-! # Reverse influence sampling with padded incoming lists -/

register_result "reverse-influence-sampling" where
  title := "Approximation and runtime of padded reverse influence sampling"
  topic := "algorithmic game theory"
  sources := [
    { paper := BorgsBrautbarChayesLucier2016, theorem := "Theorem 3.1",
      locator := "arXiv:1212.0884v5, §3, p. 6 (PDF p. 7), Algorithm 1, with §2, pp. 4–5" }
  ]
  theorems := [Cslib.Algorithms.WordRAM.reverseInfluenceSampling_spec]
  review := .agentReviewed
  reviewNote := "Non-author Codex agent /root/source_review checked the statement and definitions \
    at a8e666d4c2 against §§2–3, pp. 4–7 and 10 of v5 and accepted the padded implementation."
  scope := "For the independent cascade model on directed graphs with n ≥ 2, \
    1 ≤ k ≤ n and 0 < ε < 1/2, let m = max(n, |E|) and supply the budget \
    B = ⌈4096 m k ε⁻² log n⌉ and exact incoming CSR \
    in arbitrary order. A failed self-slot per empty row preserves each sample law but can change \
    the stopping index and output law. The Word-RAM charges one tick per uniform root or \
    indexed exact real Bernoulli trial. Input preparation, fair-bit simulation and \
    external decoding are outside the clock. The crossing sample is kept and ties favor \
    smaller indices. For 128 B < 2^w the program \
    returns k seeds in more than B and at most 416 B ticks. With probability at least 3/5 \
    their influence is at least (1 − 1/e − ε) times that of every feasible set."
