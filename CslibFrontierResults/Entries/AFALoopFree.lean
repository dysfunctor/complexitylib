/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.AFALoopFree

/-! # Collected results: loop-free AFA -/

register_result "afa-loop-free-star-free" where
  title := "Loop-free AFA accept star-free languages; Σ* a is star-free but not accepted by one"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.5 ('if' part; the 'only if' part is refuted)",
      locator := "Vol. 1, Ch. 2, §3.4, p. 79" }
  ]
  theorems := [
    Cslib.Automata.AFA.IsLoopFree.isStarFree_accepts,
    Cslib.Automata.AFA.exists_isStarFree_forall_isLoopFree_accepts_ne,
    Cslib.Automata.AFA.exists_isLoopFree_accepts_eq_iff
  ]
  corollaries := [
    Cslib.Automata.AFA.IsLoopFree.exists_append_mem_accepts_iff,
    Cslib.Automata.AFA.IsLoopFree.of_rank,
    Cslib.Automata.AFA.accepts_ofPrefixes,
    Cslib.Automata.AFA.ofPrefixes_isLoopFree,
    Cslib.Language.isStarFree_of_append_mem_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-22620 at commit \
    87e6545b09 against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab), \
    printed pp. 54–62 and 78–79 from rendered page images: \
    https://github.com/cslib-community/cslib-frontier/pull/22620#issuecomment-8078411045; agent \
    review, not human review."
  scope := "AFA are Frontier's Cslib.Automata.AFA (Yu's §2.3.1 AFA: state q reading a applies \
    the Boolean function g q a to the vector of results of all states on the rest of the input). \
    Yu defines (p. 79) an AFA to be loop-free if there is a total order < on its states such that \
    no state j depends on a state i with i < j or on j itself; this is \
    Cslib.Automata.AFA.IsLoopFree, with the total order given by an injective rank in ℕ and \
    'g q a does not depend on p' read semantically, as for s-AFA (§2.3.3). Theorem 3.5 claims \
    that a regular language is star-free iff it is accepted by a loop-free AFA, citing [110] \
    (Salomaa and Yu), which was not consulted; the proofs here are original. The 'if' part \
    holds over a finite alphabet for finitely many states (IsLoopFree.isStarFree_accepts). The \
    'only if' part fails as printed: in a loop-free AFA each state only consults states above it, \
    so membership of a word is decided by a prefix of bounded length \
    (IsLoopFree.exists_append_mem_accepts_iff); hence for distinct letters a, b the star-free \
    language Σ* a is not accepted by any loop-free AFA with finitely many states \
    (exists_isStarFree_forall_isLoopFree_accepts_ne). Over a finite alphabet the languages of \
    loop-free AFA are exactly the languages decided by a prefix of bounded length (usually called \
    reverse definite), via the AFA ofPrefixes on the words of length at most k \
    (exists_isLoopFree_accepts_eq_iff). Not covered: whatever modified notion of loop-freeness \
    the cited paper uses to obtain all star-free languages."
