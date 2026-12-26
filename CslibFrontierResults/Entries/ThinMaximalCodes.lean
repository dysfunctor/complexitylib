/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.BifixMaximal
import CslibFrontier.Computability.Languages.Code.FiniteMaximal
import CslibFrontier.Computability.Languages.Code.KraftMaximal

/-!
# Collected results: Theorem 10.1(b)–(f) of Jürgensen–Konstantinidis for thin languages
-/

register_result "thin-maximal-codes" where
  title := "A thin code over a finite alphabet is maximal iff it is complete; a thin language is \
    a maximal prefix code iff it is a prefix code and a maximal code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.1(b) (with the missing code hypothesis added) and (c)",
      locator := "Section 10, pp. 582–583" }
  ]
  theorems := [
    Cslib.Language.isMaximalCode_iff_isCompleteLanguage_of_thin,
    Cslib.Language.isMaximalPrefixCode_iff_isPrefixFree_and_isMaximalCode_of_thin
  ]
  corollaries := [
    Cslib.Language.IsCompleteLanguage.exists_lt_sum_of_thin,
    Cslib.Language.IsMaximalPrefixCode.isCompleteLanguage
  ]
  review := .recorded
  scope := "Theorem 10.1(b) and (c) for thin languages over a finite alphabet. Thin (p. 582: \
    not dense, i.e. some word is a factor of no word of the language) is stated unfolded as \
    `∃ w, ∀ v ∈ C, ¬ w <:+: v`, as in Corollary 10.1 (`Thin.lean`). The source assumes an \
    alphabet with at least two letters (p. 522); the Lean statements need only `[Finite α]` \
    (empty and one-letter alphabets included); infinite alphabets are not covered. (b) is \
    corrected: the printed statement omits unique decodability (the binary `{0, 1, 00}` is \
    thin and complete but not a code), and the Lean iff assumes it; (a) is the existing \
    `isCompleteLanguage_of_isMaximalCode`. The proof of (b) is original, after the classical \
    measure argument of Schützenberger and Berstel–Perrin (not read for this entry): if `w` \
    is a factor of no codeword, every `w u w` factors as `s x t` with `x ∈ C∗`, `s` a prefix \
    and `t` a suffix of `w`, so finite subsets of a complete thin `C` have Kraft sums above \
    every `q < 1` (`IsCompleteLanguage.exists_lt_sum_of_thin`), and adding a word to a \
    complete thin code violates the Kraft–McMillan inequality. (c): a maximal prefix code is \
    complete (`IsMaximalPrefixCode.isCompleteLanguage`, any alphabet), hence a maximal code \
    by (b); the converse is Lemma 10.1. A checked example in `KraftMaximal.lean` shows that \
    the infinite thin prefix code `0∗1` is a maximal code."

register_result "thin-maximal-bifix-codes" where
  title := "A thin language over a finite alphabet is a maximal bifix code iff it is a bifix \
    code and a maximal code iff it is a maximal prefix code and a maximal suffix code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.1(d)",
      locator := "Section 10, pp. 582–583" }
  ]
  theorems := [
    Cslib.Language.tfae_isMaximalBifixCode_of_thin
  ]
  corollaries := [
    Cslib.Language.IsMaximalSuffixCode.isCompleteLanguage
  ]
  review := .recorded
  scope := "Theorem 10.1(d) for thin languages over a finite alphabet (the source assumes at \
    least two letters, p. 522), with thinness unfolded and maximality under insertion of a \
    nonempty word as in `finite-maximal-bifix-codes`. (d1) ⇒ (d2): a maximal bifix code is a \
    maximal prefix or a maximal suffix code (Theorem 10.3(j)), hence complete \
    (`IsMaximalSuffixCode.isCompleteLanguage` by reversal), hence a maximal code by \
    Theorem 10.1(b) for thin codes (`thin-maximal-codes`); (d2) ⇒ (d3) is Lemma 10.1; \
    (d3) ⇒ (d1) holds for every language. Original proof assembly."

register_result "thin-maximal-circular-decodable-codes" where
  title := "A thin language over a finite alphabet is maximal among circular (right decodable) \
    codes iff it is a circular (right decodable) code and a maximal code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.1(e), (f)",
      locator := "Section 10, pp. 582–583" }
  ]
  theorems := [
    Cslib.Language.maximal_isCircularCode_iff_of_thin,
    Cslib.Language.maximal_hasDecipheringDelay_iff_of_thin
  ]
  review := .recorded
  scope := "Theorem 10.1(e) and (f) for thin languages over a finite alphabet (the source \
    assumes at least two letters, p. 522), with thinness unfolded and 𝓛-maximality, \
    𝓛_circular and 𝓛_rdecodable as in `finite-maximal-circular-decodable-codes`. The \
    converse directions are Lemma 10.1. The forward directions are an original proof \
    assembly reusing the finite-case argument: a thin code that is not maximal is not \
    complete (Theorem 10.1(b) for thin codes, `thin-maximal-codes`), so a nonempty \
    unbordered word that is no factor of a message can be added, keeping circularity and \
    turning delay `d` into delay `d + |y|`."
