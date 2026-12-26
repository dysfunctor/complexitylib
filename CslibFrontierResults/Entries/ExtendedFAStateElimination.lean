/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.ExtendedFA

/-! # Collected results: extended finite automata and state elimination -/

register_result "extended-fa-state-elimination" where
  title := "Extended finite automata: state elimination yields an equivalent regular expression"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Definition 3.1 and the state-elimination algorithm of §3.3",
      locator := "Vol. 1, Ch. 2, §3.3, pp. 74–77" }
  ]
  theorems := [
    Cslib.Automata.ExtendedFA.language_eliminate,
    Cslib.Automata.ExtendedFA.matches'_toRegex
  ]
  corollaries := [
    Cslib.Automata.ExtendedFA.language_normalize,
    Cslib.Automata.ExtendedFA.language_eq_of_forall_eq_start_or,
    Cslib.Automata.ExtendedFA.matches'_toRegex_ofDFA
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent primary-source check by codex-edemaine at commit 5d44a96b3e \
    against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/22642#issuecomment-8079548821; agent \
    review, not human review."
  scope := "Definition 3.1: an EFA (Cslib.Automata.ExtendedFA) labels each ordered pair of states \
    with a Mathlib RegularExpression (0 for an undefined transition); a word is accepted along a \
    state sequence from s to a final state whose factors match the labels. Pivotal step (p. 75): \
    eliminating q ≠ s, q ∉ F with δ'(p, r) = e_pr + e_pq e_qq* e_qr on Q - {q} preserves the \
    language. Complete algorithm (pp. 75–77): step (1) adds a new start s' and a new final state \
    f' unconditionally (the chapter adds them only when needed; the unconditional version also \
    covers F = ∅), step (3) eliminates the old states in a noncomputably chosen order, and step \
    (2) returns e_s'f' e_f'f'*; for finitely many states this expression denotes the language. \
    Every DFA is an EFA (p. 77, Cslib.Automata.ExtendedFA.ofDFA, finite alphabet), which re-proves \
    the automaton-to-expression direction of Kleene's theorem. The chapter states the algorithm \
    without a correctness proof; the proofs are original."
