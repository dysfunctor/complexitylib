/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.AFA

/-! # Collected results: AFA normal form and AFA to NNFA -/

register_result "afa-normal-form-nnfa" where
  title := "AFA with at most one final state, and n-state AFA to 2^n-state NNFA"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.9 and Theorem 2.12",
      locator := "Vol. 1, Ch. 2, §2.3.3–2.3.4, pp. 59–61" }
  ]
  theorems := [
    Cslib.Automata.AFA.accepts_normalize,
    Cslib.Automata.AFA.normalize_accept_subset,
    Cslib.Automata.AFA.accepts_reverse_toNFA_reverseDFA
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-afa-normal at main \
    commit d5a2cc2fb7 against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab), \
    printed pp. 54–61 from rendered page images: \
    https://github.com/cslib-community/cslib-frontier/pull/22827#issuecomment-8089979000; agent \
    review, not human review."
  scope := "Theorem 2.9: every AFA has an equivalent AFA on the same states \
    (Cslib.Automata.AFA.normalize) whose only possible final state is the start state, final \
    exactly when the empty word is accepted; the construction twists every transition function by \
    the symmetric difference c of the old and new final vectors, using negation as the chapter \
    indicates. Theorem 2.12: reversing Cslib.Automata.AFA.reverseDFA gives an equivalent NNFA \
    (Mathlib's NFA, which has a set of start states) on 2^n states. AFA are as in the \
    afa-reversal-dfa entry."
