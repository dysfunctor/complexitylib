/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidCountLower

/-!
# Collected results: a lower bound on the size of solid codes of fixed word length
-/

register_result "solid-codes-size-lower-bound" where
  title := "Solid codes in Xⁿ: μ_solid(n) ≳ rⁿ ln r / (n r^(r/(r-1)))"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.4 (lower bound)",
      locator := "Section 11, p. 590" }
  ]
  theorems := [
    Cslib.Language.eventually_exists_isSolid_ncard_ge
  ]
  corollaries := [
    Cslib.Language.isSolid_zeroRunCode,
    Cslib.Language.pow_le_ncard_zeroRunCode
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-solidlower at main \
    commit d5a2cc2fb7 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan \
    SHA-256 10c9ada5…a83bab), printed pp. 552–555 and 590 from rendered page images: \
    https://github.com/cslib-community/cslib-frontier/pull/22827#issuecomment-8089922209; agent \
    review, not human review."
  scope := "Proves the asymptotic lower bound `μ_solid(n) ≳ rⁿ ln r / (n r^(r/(r-1)))` of \
    Theorem 11.4, where `f ≳ g` means `liminf f(n)/g(n) ≥ 1` (p. 590): over an alphabet of \
    size `r > 1`, for every `ε > 0` and all large `n` there is a solid code (`IsSolid`) of \
    words of length `n` with at least `(1 - ε) rⁿ ln r / (n r^(r/(r-1)))` words. The chapter \
    gives no proof and cites Levenshtein ([77], [84]), which were not consulted; the \
    construction and the estimates are original to this formalization. The code is \
    `zeroRunCode z k m = {zᵏ c v c' | c, c' ≠ z, |v| = m, zᵏ not an infix of v}`, which is \
    solid (empty for `k = 0`) and has at least `(r - 1)² xᵐ` words whenever `1 < x` and \
    `r - 1 ≤ xᵏ (r - x)` (these force `x < r`); choosing `k` with `rᵏ` about \
    `(r - 1)² n / (r² ln r)` gives the constant `ln r / r^(r/(r-1))`. The upper bound of \
    Theorem 11.4 is the entry solid-codes-size-upper-bound."
