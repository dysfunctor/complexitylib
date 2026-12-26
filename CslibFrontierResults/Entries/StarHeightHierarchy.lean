/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StarHeightHierarchy

/-! # Collected results: regular languages of every star height -/

register_result "yu-star-height-hierarchy" where
  title := "For each i ≥ 0 there is a regular language over a two-letter alphabet of star height i"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.2 and the languages Rᵢ given after it",
      locator := "Vol. 1, Ch. 2, §3.4, pp. 77–78" }
  ]
  theorems := [
    Cslib.Language.exists_isRegular_starHeight_eq,
    Cslib.Language.IsRegular.starHeight_starHeightWitness
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent primary-source check by edemaine-source-22790 at commit \
    813d55ef03 against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/22790#issuecomment-8088871708; earlier \
    separate-context check by claude-source-22790 at a92b4b8e5b, printed pp. 77–78: \
    https://github.com/cslib-community/cslib-frontier/pull/22790#issuecomment-8088073023; agent \
    review, not human review."
  scope := "Star height of expressions and languages is the existing \
    Cslib.ForMathlib.RegularExpression.starHeight and Cslib.Language.IsRegular.starHeight \
    (Yu §3.4, p. 77). starHeightWitness a b i is Yu's eᵢ (p. 78): e₀ = λ and \
    eᵢ₊₁ = (a^(2^i) eᵢ b^(2^i) eᵢ)*. For letters a ≠ b of any finite alphabet the language of eᵢ \
    has star height exactly i; Theorem 3.2 is the case of the alphabet Bool. The hypothesis \
    a ≠ b is needed: over one letter every regular language has star height at most 1. Yu \
    proves only the upper bound H(eᵢ) = i and refers to the literature for the lower bound; \
    the lower-bound proof here is original (restricting stars to balanced words, a bounded \
    decomposition hierarchy by star height, and a factor argument on the words \
    (a^(2^i) W b^(2^i) W)^N), not the proofs of Eggan, McNaughton or Dejean–Schützenberger \
    cited by Yu. Theorem 3.3 (Hashiguchi's decidability of star height) is not formalized."
