/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.PumpingNotSufficient

/-! # Collected results: the classical pumping condition does not imply regularity -/

register_result "pumping-not-sufficient-hash-pad" where
  title := "L# = #⁺L ∪ Σ* satisfies the classical pumping condition and is regular only if L is"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Example 4.1 and the remark after Lemma 4.2",
      locator := "Vol. 1, Ch. 2, §4.1, pp. 83–85" }
  ]
  theorems := [
    Language.hasPumpingProperty_hashPad,
    Language.IsRegular.of_hashPad
  ]
  corollaries := [
    Language.not_pumping_in_context_hashPad_anbn
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by t5-rev-16631 at commit ac843c43e6 \
    against Yu1997 §1, p. 43 and §4.1, pp. 83–85 (Lemma 4.1, p. 83; Example 4.1, p. 84; \
    Lemma 4.2 and the remark after it, p. 85); \
    https://github.com/cslib-community/cslib-frontier/pull/16631#issuecomment-7675287117; \
    agent review is not human review."
  scope := "For any language L over an alphabet type α, L# is the language over Option α (with \
    none as the fresh letter #) of the words #ⁿ⁺¹ u with u ∈ L together with all #-free words. \
    Lemma 4.1's condition is Cslib.Language.HasPumpingProperty (some p ≥ 1 such that every \
    w ∈ L with |w| ≥ p is xyz with |xy| ≤ p, y ≠ [] and x yᵗ z ∈ L for all t ≥ 0); L# has it \
    with p = 1 (Lemma 4.1 p. 83, Example 4.1 p. 84). L# regular implies L regular, so a \
    nonregular L gives a nonregular L# with the pumping property. Yu derives the second part \
    from L = h(L# ∩ #⁺Σ*) for the #-erasing morphism; we instead build a DFA for L from one \
    for L# by starting after one #. For the remark after Lemma 4.2 (p. 85) we show that, for \
    L = {aⁿbⁿ} with letters a ≠ b, L# violates Lemma 4.2's pumping-in-context condition \
    (stated inline, with context u = #, v = bᵏ and factor w = aᵏ; Yu uses u = #, v = λ, \
    w = aᵏbᵏ). Example 4.3 (L_$) is not formalized here."

register_result "pumping-not-sufficient-two-letters" where
  title := "For nonregular L ⊆ b*, b* ∪ aL ∪ aa⁺{a,b}* is nonregular but satisfies the classical \
    pumping condition"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Example 4.2 (2)",
      locator := "Vol. 1, Ch. 2, §4.1, p. 84" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.hasPumpingProperty_aaPad,
    Cslib.ForMathlib.Language.IsRegular.of_aaPad
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent primary-source check by codex-edemaine at commit 270c9d266a \
    against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/22624#issuecomment-8078660948; earlier \
    separate-context check by claude-source-22624 at the same commit, printed pp. 83–85: \
    https://github.com/cslib-community/cslib-frontier/pull/22624#issuecomment-8078401728; agent \
    review, not human review."
  scope := "For letters a, b of an arbitrary alphabet type α and a language L with every word in \
    b*, aaPad a b L is the language of the words in b*, the words a u with u ∈ L, and the words \
    a a v with v ∈ {a, b}* (Yu's aa⁺{a,b}*, which equals aa{a,b}*). It has the classical pumping \
    property Cslib.Language.HasPumpingProperty (Lemma 4.1, p. 83) with pumping length 3, \
    without assuming a ≠ b; Yu states the property without a constant. For a ≠ b, if aaPad a b L \
    is regular then so is L (L is the left quotient by a intersected with b*), so a nonregular \
    L gives a nonregular aaPad a b L; Yu states nonregularity without proof. Example 4.2 (1), \
    a⁺L ∪ b*, is Example 4.1 over a one-letter alphabet (entry \
    pumping-not-sufficient-hash-pad) and is not restated."
