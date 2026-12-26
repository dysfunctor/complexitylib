/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity.Star

/-! # Collected results: state complexity of the Kleene star -/

register_result "state-complexity-kleene-star" where
  title := "State complexity of the Kleene star: the tight bound 2^(n-1) + 2^(n-2)"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 5.4, Corollary 5.1 and Theorem 5.5",
      locator := "Vol. 1, Ch. 2, §5.1.2, pp. 100–102" }
  ]
  theorems := [
    Cslib.ForMathlib.DFA.stateComplexity_accepts_kstar_le_ncard,
    DFA.stateComplexity_accepts_kstar_le,
    Language.stateComplexity_kstar_le,
    Language.exists_stateComplexity_kstar_eq
  ]
  corollaries := [
    DFA.leftQuotient_kstar_eq,
    DFA.mem_starStates_append_singleton
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent primary-source check by codex-edemaine at commit 2242ad2169 \
    against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/22621#issuecomment-8078660093; earlier \
    separate-context check by claude-source-22621 at the same commit, printed pp. 96 and 100–101: \
    https://github.com/cslib-community/cslib-frontier/pull/22621#issuecomment-8078395346; agent \
    review, not human review."
  scope := "Finer upper bound (Theorem 5.4): for a Mathlib DFA with n states, k of them \
    accepting and different from the start state (k = (accept \\ {start}).ncard), the star of \
    its language has at most 2^(n-1) + 2^(n-k-1) left quotients; Yu's hypotheses k ≥ 1 and \
    n > 1 are dropped (for k = 0 the bound is 2^n). Upper bound (Corollary 5.1), derived from it \
    for k ≥ 1 and treating k = 0 directly (then L∗ = L, or L = ∅ and L∗ = {ε}): for n ≥ 2 states \
    the star has at most 2^(n-1) + 2^(n-2) left quotients; equivalently, a language of state \
    complexity at most n, for n ≥ 2, has a star of state complexity at most 2^(n-1) + 2^(n-2). \
    Instead of Yu's subset automaton it uses the equivalent star-state sets \
    DFA.starStates and counts the admissible sets. Tightness (Theorem 5.5) is proved for every n \
    ≥ 2 over any alphabet with two distinct letters a ≠ b, using Yu's witness A_n (Fig. 17; other \
    letters act like b) for n ≥ 3 and the words with an odd number of a's for n = 2, both as in \
    the chapter. Reachability (part (I)) follows Yu's four cases by induction on the size of the \
    set, and separation (part (II)) uses a^(n-1-i) as in the chapter, plus a^n to separate the \
    initial quotient L∗, which Yu's text does not treat explicitly."
