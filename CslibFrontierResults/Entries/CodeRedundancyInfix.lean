/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RedundancyInfix

/-!
# Collected results: solid and infix codes for the natural numbers have logarithmic redundancy
-/

register_result "solid-code-redundancy-lower-bound" where
  title := "Solid (indeed infix) codes for ℕ have redundancy ϱ_κ(n) ≥ c₁ log_r n + c₂ with c₁ > 0"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.5(3)",
      locator := "Vol. 1, Ch. 8, §11, pp. 590–591" }
  ]
  theorems := [
    Cslib.Language.IsSolid.exists_mul_logb_add_le_redundancy
  ]
  corollaries := [
    Cslib.Language.exists_mul_logb_add_le_redundancy
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent primary-source check by codex-edemaine at commit d327d99502 \
    against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan SHA-256 \
    10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/22665#issuecomment-8079975535; agent \
    review, not human review."
  scope := "For every injective, length-monotonic κ : ℕ → X* whose image K_κ is a solid code \
    (IsSolid), there are real constants c₁ > 0 and c₂ with c₁ log_r n + c₂ ≤ ϱ_κ(n) for all \
    n ≥ 1, where r = |X| and ϱ_κ(n) = |κ(n)| - ⌊log_r n⌋ - 1 is the integer-valued redundancy of \
    code-redundancy-and-markov-prefix-codes. The chapter gives no proof and cites Levenshtein \
    ([84]), which was not consulted; the proof is original: the shortest code word κ(0) is \
    avoided as an infix by all other code words, and words avoiding a nonempty word of length m \
    grow at most like (r^(m+1) - 1)^(L/(m+1)), which gives c₁ = (m + 1) / log_r (r^(m+1) - 1) - 1. \
    Only infix-freeness is used (as the chapter's remark after Theorem 11.5 anticipates), so \
    the bound is also proved for infix-free images. The source's r > 1 is not assumed: over \
    an alphabet with at most one letter no such κ exists. Statements (1) and (2) of Theorem \
    11.5 (prefix codes with ϱ_κ ~ log_r log_r n, and overlap-free prefix codes with \
    ϱ_κ ≲ (3/2) log₂ log₂ n) are not formalized."
