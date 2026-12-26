/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.RegularityConditions

/-! # Collected results: Regularity and finiteness conditions (Handbook 1.11) -/

register_result "jaffe-necessary-sufficient-pumping" where
  title := "Jaffe's necessary and sufficient pumping lemma for regular languages"
  topic := "automata theory"
  sources := [
    { paper := Yu1997, theorem := "Lemma 4.3 and the remark after Lemma 4.4",
      locator := "Vol. 1, Ch. 2, §4.1, pp. 86–87" }
  ]
  theorems := [
    Cslib.Language.isRegular_iff_hasJaffePumping,
    Cslib.Language.isRegular_iff_hasJaffeCancellation
  ]
  corollaries := [
    Cslib.Language.HasJaffePumping.hasJaffeCancellation,
    Cslib.Language.HasJaffeCancellation.isRegular,
    Cslib.Language.exists_nerode_short_of_cancellation,
    Cslib.Language.IsRegular.hasJaffePumping,
    Cslib.Language.HasJaffePumping.hasPumpingProperty,
    Cslib.Language.exists_hasJaffePumping_not_isRegular,
    Cslib.Language.hasPumpingProperty_pumpingCounterexample,
    Cslib.Language.not_isRegular_pumpingCounterexample
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-jaffe at main commit \
    23882708cf against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab), \
    printed pp. 85–87 from rendered page images: \
    https://github.com/cslib-community/cslib-frontier/pull/22827#issuecomment-8090242384; agent \
    review, not human review."
  scope := "Over any finite alphabet `[Finite α]`, proves that `L : Language α` is regular iff \
    `HasJaffePumping L` (every word `y` of length ≥ m factors as `y = u ++ v ++ w` with `v ≠ []` \
    and every `u ++ v^k ++ w` Nerode-equivalent to `y`). Also proves necessity and the \
    implication to Mathlib's classical pumping property (`HasPumpingProperty`) over arbitrary \
    alphabets, sharpness of `[Finite α]` via `{ [n, n] | n : ℕ }`, and separation of \
    `HasPumpingProperty` from regularity over `Fin 3` (`pumpingCounterexample`). Yu1997 states \
    the lemma as Lemma 4.3 with proof (pp. 85–87) and remarks that a cancellation version holds; \
    the cancellation condition `HasJaffeCancellation` (pumping down only, k = 0) is proved to be \
    a third equivalent condition, since the sufficiency proof only uses k = 0 and shows that \
    every left quotient is that of a word shorter than the constant; Yu gives the cancellation \
    form only as a remark, so its proof here is original. The lemma is due to Jaffe1978 \
    (pp. 48–49), also treated in DeLucaVarricchio1997; neither paper was inspected, so they are \
    credited here rather than listed as sources."

register_result "ehrenfeucht-haussler-rozenberg-monotone-wqo" where
  title := "Ehrenfeucht–Haussler–Rozenberg monotone well-quasi-order characterization of \
    regular languages"
  topic := "automata theory"
  sources := [
    { paper := EhrenfeuchtHausslerRozenberg1983, theorem := unverified, locator := unverified },
    { paper := DeLucaVarricchio1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.isRegular_iff_exists_isMonotoneWQO_upward,
    Cslib.Language.isRegular_iff_exists_isMonotoneWQO_downward
  ]
  corollaries := [
    Cslib.Language.isMonotoneWQO_myhillCongruence,
    Cslib.Language.exists_rightMonotoneWQO_not_isRegular
  ]
  scope := "Over an arbitrary (possibly infinite) alphabet `α : Type u`, proves that `L : Language \
    α` is regular iff `L` is upward-closed (equivalently, downward-closed) under a two-sided \
    monotone well-quasi-order on `List α` (`IsMonotoneWQO`). Connects the forward witness on \
    `α : Type` directly to CSLib's `L.MyhillCongruence` (`isMonotoneWQO_myhillCongruence`), and \
    proves sharpness of two-sided monotonicity via the ballot-prefix language over `Bool` \
    (`exists_rightMonotoneWQO_not_isRegular`). Internal theorem numbers in \
    EhrenfeuchtHausslerRozenberg1983 and DeLucaVarricchio1997 were not locally inspected."

register_result "haines-subword-closed-regular" where
  title := "Haines's theorem: subword- and superword-closed languages over finite alphabets are \
    regular"
  topic := "automata theory"
  sources := [
    { paper := Haines1969, theorem := unverified, locator := unverified },
    { paper := DeLucaVarricchio1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.IsRegular.of_sublist_upward,
    Cslib.Language.IsRegular.of_sublist_downward
  ]
  corollaries := [Cslib.Language.isMonotoneWQO_sublist]
  scope := "Over any finite alphabet `[Finite α]`, derives regularity of every language upward- or \
    downward-closed under scattered subwords (`List.Sublist`) by combining the \
    Ehrenfeucht–Haussler–Rozenberg theorem with Frontier's Higman subword lemma \
    (`wellQuasiOrdered_sublistForall₂_iff`). Internal theorem numbers in Haines1969 and \
    DeLucaVarricchio1997 were not locally inspected."
