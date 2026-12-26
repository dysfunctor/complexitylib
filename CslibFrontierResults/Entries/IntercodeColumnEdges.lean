/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.IntercodeProperness

/-!
# Collected results: the column edges of the intercode hierarchy (Fig. 6.2)
-/

register_result "intercode-hierarchy-column-edges" where
  title := "Column edges of the intercode hierarchy: m-inter_n ⊊ m-inter_{n+1} and \
    m-inter_n ⊊ m-inter for m ≥ 2"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "the vertical (column) edges 𝓛_m-inter_n ⊆ 𝓛_m-inter_{n+1} and \
        𝓛_m-inter_n ⊆ 𝓛_m-inter of Fig. 6.2, drawn as strict",
      locator := "Vol. 1, Ch. 8, §6, pp. 555–556" }
  ]
  theorems := [
    Cslib.Language.isIntercode_succ_columnIntercodeWitness,
    Cslib.Language.not_isMIntercodeOfIndex_columnIntercodeWitness
  ]
  corollaries := [
    Cslib.Language.not_isIntercode_columnIntercodeWitness
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-22619 at commit \
    ddff5d796f against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan SHA-256 \
    10c9ada5…a83bab), printed pp. 553–556, 558, 561, 566–567 from rendered page images: \
    https://github.com/cslib-community/cslib-frontier/pull/22619#issuecomment-8078407603; agent \
    review, not human review."
  scope := "Binary witnesses over any two distinct letters a, b; the witness family is original \
    to this formalization (the chapter credits Fig. 6.2 to [65] and gives no witnesses). \
    columnIntercodeWitness a b n is the two-word language {a b a, a b b a (a b a)ⁿ a b b b a}, \
    the block encoding (blockWord) of {0, 1 0ⁿ 2}. It is an intercode of index n + 1, hence an \
    m-intercode of index n + 1 and an m-intercode for every m (IsIntercode.isMIntercodeOfIndex, \
    IsMIntercodeOfIndex.isMIntercode), but for every m ≥ 2 it is not an m-intercode of index n. \
    This gives the column edges 𝓛_m-inter_n ⊊ 𝓛_m-inter_{n+1} and 𝓛_m-inter_n ⊊ 𝓛_m-inter for \
    all m ≥ 2 and all n, in particular for 2 ≤ m ≤ 2n, the range drawn in Fig. 6.2 that the \
    chain witnesses of intercode-hierarchy-properness cannot reach. For m ∈ {0, 1} there is no \
    such edge: 𝓛_1-inter_n = Q for n ≥ 1 (isIntercode_singleton_iff)."
