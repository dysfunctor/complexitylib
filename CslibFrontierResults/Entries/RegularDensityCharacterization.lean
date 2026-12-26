/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.DensityCharacterization

/-! # Collected results: regular languages of polynomial density -/

register_result "regular-density-polynomial-star-form" where
  title := "A regular language has density O(n^k) iff it is a finite union of x y₁* z₁ ⋯ \
    y_{k+1}* z_{k+1}"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.6",
      locator := "Vol. 1, Ch. 2, §3.5, p. 80" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.IsRegular.exists_density_le_iff
  ]
  corollaries := [
    Cslib.ForMathlib.Language.exists_density_le_and_isRegular_iff,
    Cslib.ForMathlib.Language.density_iSup_starChain_le,
    Cslib.ForMathlib.Language.density_starChain_le,
    Cslib.ForMathlib.Language.isRegular_starChain
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent primary-source check by codex-source-22653 at commit \
    586442d9bb against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/22653#issuecomment-8088753818; earlier \
    separate-context check by claude-source-22653 at 210fb340f1, printed pp. 80–82: \
    https://github.com/cslib-community/cslib-frontier/pull/22653#issuecomment-8079221861; agent \
    review, not human review."
  scope := "Theorem 3.6: a regular language R over Σ has a density in O(n^k), k ≥ 0, iff R can be \
    denoted by a finite union of regular expressions x y₁* z₁ ⋯ y_{k+1}* z_{k+1} with \
    x, yᵢ, zᵢ ∈ Σ*. The language of such an expression is Cslib.ForMathlib.Language.starChain x \
    [(y₁, z₁), …, (y_{k+1}, z_{k+1})]; the finite union is indexed by Fin N. O(n^k) is \
    ∃ C, ∀ n, ρ(n) ≤ C·(n+1)^k, and the alphabet is finite. The corollary \
    exists_density_le_and_isRegular_iff drops the regularity hypothesis: a language is regular \
    with density O(n^k) iff it is such a union. The chapter gives no proof (it cites [120]); the \
    proof is original: each x y* z has at most one word per length, which bounds the density of \
    a member with m stars by (n+1)^(m-1); conversely a DFA with polynomially bounded density has \
    no useful state with two loops starting with different letters, and an induction on useful \
    states writes the accepted language as such a union in which a member with s+1 stars gives \
    (t+s choose s) words at lengths D + P·t, so s ≤ k."

register_result "regular-density-polynomial-gap" where
  title := "The density of a regular language is O(n^k) or grows like n^(k+1) along an \
    arithmetic progression"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.10",
      locator := "Vol. 1, Ch. 2, §3.5, p. 82" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.IsRegular.exists_density_le_or_exists_pow_le
  ]
  corollaries := [
    Cslib.ForMathlib.Language.exists_isRegular_not_density_le_density_odd
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent primary-source check by codex-source-22653 at commit \
    586442d9bb against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/22653#issuecomment-8088753818; earlier \
    separate-context check by claude-source-22653 at 210fb340f1, printed pp. 80–82: \
    https://github.com/cslib-community/cslib-frontier/pull/22653#issuecomment-8079221861; agent \
    review, not human review."
  scope := "Theorem 3.10: for any integer k ≥ 0 there is no regular language R such that ρ_R(n) \
    is neither O(n^k) nor Ω(n^(k+1)). The Lean statement: for regular L over a finite alphabet, \
    ∃ C, ∀ n, ρ_L(n) ≤ C·(n+1)^k, or there are D and P > 0 with \
    (t+1)^(k+1) ≤ (k+1)!·ρ_L(D + P·t) for all t. The lower bound holds along an arithmetic \
    progression, not at every large length: the even-length binary words are regular with a \
    density that is not O(n^k) and is 0 at every odd length \
    (exists_isRegular_not_density_le_density_odd), so Ω(n^(k+1)) must be read as infinitely \
    often, as for Theorem 3.11. The chapter gives no proof (it cites [120]); the proof is \
    original and uses the decomposition from Theorem 3.6 and, for exponential densities, \
    Theorem 3.11."
