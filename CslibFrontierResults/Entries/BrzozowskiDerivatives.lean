/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.DA.Brzozowski

/-! # Collected results: Brzozowski derivatives and certified residual automata -/

register_result "brzozowski-derivatives-residual-automaton" where
  title := "Brzozowski derivatives: finiteness of normalized derivatives and certified residual DFA"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Definition of D_xL and Theorem 4.7 (Brzozowski's result is only mentioned)",
      locator := "Vol. 1, Ch. 2, §4.3, pp. 92–93" },
    { paper := Brzozowski1964, theorem := unverified, locator := unverified }
  ]
  theorems := [
    RegularExpression.matchesFinset_norm,
    RegularExpression.derivNorm_norm,
    RegularExpression.finite_range_norm_derivWord,
    RegularExpression.ncard_range_norm_derivWord_le,
    RegularExpression.language_brzozowskiDA,
    RegularExpression.mem_reachableDerivFinset_iff,
    RegularExpression.language_reachableDerivDA
  ]
  corollaries := [
    RegularExpression.matches'_derivWord,
    RegularExpression.card_derivAtoms_le_size_add_one,
    RegularExpression.finite_range_leftQuotient_matches',
    RegularExpression.reachable_reachableDerivDA
  ]
  review := .recorded
  scope := "Normalizes Mathlib RegularExpression values into finite sets of summands (modulo \
    associativity, commutativity, and idempotence of +, additive zero, 0 * Q = 0, 1 * Q = Q, \
    and right distributivity), proves language preservation and exact commutation with \
    RegularExpression.deriv, establishes Brzozowski finiteness with explicit linear atom bound \
    (r.derivAtoms.card ≤ r.size + 1) and exponential state bound (≤ 2 ^ r.derivAtoms.card) over \
    any alphabet with [DecidableEq α], and constructs completely computable residual automata \
    (brzozowskiDA over arbitrary [DecidableEq α], and accessible reachableDerivDA via \
    DFA.finsetClosure over [Fintype α]) accepting r.matches'. Yu1997 (Vol. 1, Ch. 2, §4.3, \
    pp. 92–93) defines D_xL and proves Myhill–Nerode, and only mentions Brzozowski's result on \
    regular expressions; it supports \
    the corollaries matches'_derivWord and finite_range_leftQuotient_matches' only (checked at \
    https://github.com/cslib-community/cslib-frontier/pull/22827#issuecomment-8089979261). \
    The headline theorems rest on Brzozowski1964, which has not been inspected."
