/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Density

/-! # Collected results: densities of regular languages -/

register_result "regular-density-polynomial-or-exponential" where
  title := "The density of a regular language is polynomially bounded or exponential"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.11",
      locator := "Vol. 1, Ch. 2, §3.5, pp. 80 and 82" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.IsRegular.polynomiallyBounded_density_or_exists_two_pow_le
  ]
  corollaries := [
    Cslib.ForMathlib.DFA.exists_two_pow_le_density_accepts,
    Cslib.ForMathlib.Language.exists_isRegular_not_polynomiallyBounded_density_odd,
    Cslib.ForMathlib.Language.density_succ,
    Cslib.ForMathlib.Language.density_le_card_pow,
    Cslib.ForMathlib.Language.density_top
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-density at main \
    commit d5a2cc2fb7 against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab), \
    printed pp. 46 and 80–82 from rendered page images: \
    https://github.com/cslib-community/cslib-frontier/pull/22827#issuecomment-8089922847; agent \
    review, not human review."
  scope := "Density ρ_L(n) = |L ∩ Σⁿ| (p. 80) is Cslib.ForMathlib.Language.density, a Set.ncard \
    of lists; the results assume a finite alphabet. Theorem 3.11 says no regular density is \
    neither O(nᵏ) for some k nor of the order 2^Ω(n). The Lean statement: for regular L over a \
    finite alphabet, density L is PolynomiallyBounded (≤ nᵈ eventually), or there are d and p > 0 \
    with 2^m ≤ ρ_L(d + p·m) for all m. The exponential bound holds along an arithmetic \
    progression, not at every large length: the even-length binary words are regular with a \
    density that is not polynomially bounded and is 0 at every odd length \
    (exists_isRegular_not_polynomiallyBounded_density_odd), so 2^Ω(n) must be read as \
    infinitely often. The chapter defines no asymptotic notation; the infinitely-often \
    reading is also the one under which Theorem 3.10 on the same page holds (in the \
    for-all-large-n reading, (00)*(11)* would refute it), so it is likely the intended \
    meaning. The chapter gives no proof (it cites [120]); the proof is original: two \
    loops starting with different letters at a reachable state with an accepting continuation \
    give the exponential case, and otherwise an induction on the number of reachable \
    co-reachable states bounds the density. Also records ρ_L(n) ≤ |Σ|ⁿ = ρ_Σ*(n) (p. 82)."

register_result "regular-density-dfa-states" where
  title := "Polynomial density of a DFA language is O(n^(k-1)), k = states reachable from the \
    start that can reach an accepting state"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.7",
      locator := "Vol. 1, Ch. 2, §3.5, p. 81" }
  ]
  theorems := [
    Cslib.ForMathlib.DFA.exists_density_accepts_le_of_polynomiallyBounded
  ]
  corollaries := [
    Cslib.ForMathlib.DFA.exists_density_accepts_le_card_of_polynomiallyBounded
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-density at main \
    commit d5a2cc2fb7 against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab), \
    printed pp. 46 and 80–82 from rendered page images: \
    https://github.com/cslib-community/cslib-frontier/pull/22827#issuecomment-8089922847; agent \
    review, not human review."
  scope := "Theorem 3.7: if R is accepted by a DFA of k states and has polynomial density, then \
    ρ_R(n) is O(n^(k-1)). Mathlib's DFA is complete, while the chapter (p. 46) allows partial \
    DFAs. The main statement therefore takes k to be the number of states that are reachable \
    from the start state and from which an accepting state is reachable, so a k-state partial \
    DFA completed by a rejecting sink (which reaches no accepting state) still gives exponent \
    k - 1; the corollary uses the number of states of a complete DFA. The bound \
    is ∃ C, ∀ n, ρ(n) ≤ C·(n+1)^(k-1). The chapter gives no proof (it cites [120]); the proof is \
    original."
