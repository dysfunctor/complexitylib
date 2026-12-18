/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Transducers.Rational

/-! # Collected results: rational relations as morphic images of regular languages -/

register_result "nivat-rational-relations" where
  title := "Nivat's characterization of rational relations: ρ is computed by a rational transducer \
    iff ρ = {(h w, g w) | w ∈ R} for a regular R and morphisms h, g"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.15",
      locator := "Vol. 1, Ch. 2, §2.4, p. 68" }
  ]
  theorems := [
    Cslib.Automata.RationalTransducer.exists_translates_iff_iff
  ]
  corollaries := [
    Cslib.Automata.RationalTransducer.exists_nivat_representation
  ]
  scope := "A relation ρ ⊆ α* × β* over finite alphabets is rational when some \
    Cslib.Automata.RationalTransducer computes exactly ρ (Transducer.Translates T u v ↔ ρ u v). \
    The theorem states that this holds iff there are a finite alphabet E, a regular language \
    R ⊆ E* and morphisms h : E* → α*, g : E* → β* with ρ u v ↔ ∃ w ∈ R, h w = u ∧ g w = v; \
    Yu's g and h are our h and g. Yu's finite transducers read and write words on each \
    transition, while RationalTransducer moves read and write at most one letter; both define \
    the same relations, and the theorem is stated for RationalTransducer. The forward direction \
    is exists_nivat_representation, specialized to singleton languages; the converse composes \
    ofPreimage h, intersection with R (exists_ofInterRegular) and ofHom g."
