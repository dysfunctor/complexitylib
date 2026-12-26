/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.DA.Basic
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Finset.Powerset
import Cslib.Computability.Languages.Language

/-!
# Brzozowski derivatives and a certified residual automaton

This module develops normalized Brzozowski derivatives for Mathlib's `RegularExpression`
and constructs certified, executable deterministic finite automata (`Cslib.Automata.DA.FinAcc`)
directly from derivative states ([Brzozowski1964], [Yu1997]).

Mathlib already provides `RegularExpression.deriv` and proves `rmatch_iff_matches'`, while
CSLib already constructs the noncomputable deterministic automaton of the semantic Nerode
quotient (`Language.NerodeCongruenceDA`). Here we connect `RegularExpression.deriv` and its
word-iterated form `RegularExpression.derivWord` to Mathlib's `Language.leftQuotient`,
normalize expressions into finite sets of summands (`RegularExpression.norm`), and show:

1. **Normalization preserves language and commutes with derivation.**
   `RegularExpression.norm` maps a regular expression to a `Finset (RegularExpression α)`,
   identifying expressions modulo associativity, commutativity, and idempotence of `+`,
   additive zero, left zero annihilation, left unit `1 * Q = Q`, and right distributivity
   `(P + Q) * R = P * R + Q * R`. Its union language `matchesFinset r.norm` equals `r.matches'`,
   and the normalized step `derivNorm` satisfies `derivNorm r.norm a = (r.deriv a).norm`.
2. **Brzozowski finiteness with an explicit computable bound.**
   Every iterated normalized derivative `(r.derivWord w).norm` is a subset of the explicitly
   constructed finite set `r.derivAtoms`, whose cardinality is at most `r.size + 1`.
   Consequently, the set of reachable normalized derivatives—and hence the set of left quotients
   of `r.matches'`—is finite with cardinality at most `2 ^ r.derivAtoms.card`, over any
   alphabet with decidable equality (finite or infinite).
3. **Certified executable residual automata.**
   * `RegularExpression.brzozowskiDA` builds a computable `Cslib.Automata.DA.FinAcc` over any
     alphabet `[DecidableEq α]` on the computable finite state space `r.BrzozowskiState`
     (subsets of `r.derivAtoms`), with `language r.brzozowskiDA = r.matches'`.
   * Over a finite alphabet `[Fintype α]`, `RegularExpression.reachableDerivFinset` enumerates
     the exact reachable normalized derivatives by early-terminating fixed-point closure
     (`DFA.finsetClosure`), and `RegularExpression.reachableDerivDA` constructs the accessible
     residual DFA on those reachable states with `language r.reachableDerivDA = r.matches'`.

All public constructions and `Fintype`/`DecidableEq`/`DecidablePred` instances are completely
computable (zero `noncomputable`).

## Main definitions

* `RegularExpression.instDecidableEq`: computable structural decidable equality on
  `RegularExpression α`.
* `RegularExpression.derivWord`: iterated Brzozowski derivative along a word.
* `RegularExpression.size`: syntactic node count of a regular expression.
* `RegularExpression.norm`, `RegularExpression.matchesFinset`,
  `RegularExpression.matchEpsilonFinset`, `RegularExpression.derivNorm`: finite-set
  normalization, its union language, computable empty-word acceptance, and normalized
  single-letter derivative.
* `RegularExpression.derivAtoms`: explicit finite set of derivative summands closed under
  `derivNorm`.
* `RegularExpression.BrzozowskiState`, `RegularExpression.brzozowskiDA`: executable finite
  residual deterministic automaton over any alphabet with `[DecidableEq α]`.
* `RegularExpression.reachableDerivFinset`, `RegularExpression.reachableDerivDA`: computable
  exact reachable normalized derivative set and accessible residual DFA over a finite alphabet.

## Main results

* `RegularExpression.matchEpsilon_iff`, `RegularExpression.matches'_deriv`,
  `RegularExpression.matches'_derivWord`: empty-word and left-quotient semantics of
  `RegularExpression.deriv`.
* `RegularExpression.matchesFinset_norm`, `RegularExpression.derivNorm_norm`,
  `RegularExpression.foldl_derivNorm_norm`, `RegularExpression.matchesFinset_derivNorm`:
  language preservation and commutation of normalization with Brzozowski derivation.
* `RegularExpression.norm_derivWord_subset_derivAtoms`,
  `RegularExpression.card_derivAtoms_le_size_add_one`,
  `RegularExpression.finite_range_norm_derivWord`,
  `RegularExpression.ncard_range_norm_derivWord_le`,
  `RegularExpression.finite_range_leftQuotient_matches'`: Brzozowski finiteness and explicit
  state-count bounds.
* `RegularExpression.language_brzozowskiDA`, `RegularExpression.mem_reachableDerivFinset_iff`,
  `RegularExpression.reachable_reachableDerivDA`, `RegularExpression.language_reachableDerivDA`:
  soundness, completeness, and reachability of the certified residual automata.

## References

* [J. A. Brzozowski, *Derivatives of Regular Expressions*][Brzozowski1964]
* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.3][Yu1997]
-/

public section

universe u

namespace RegularExpression

open Cslib Cslib.Automata Cslib.Automata.Acceptor

variable {α : Type u}

/-! ### 1. Structural decidable equality and syntactic size -/

/-- Computable structural decidable equality on `RegularExpression α`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (RegularExpression α)
  | .zero, .zero => isTrue rfl
  | .epsilon, .epsilon => isTrue rfl
  | .char a, .char b =>
    if h : a = b then isTrue (congrArg char h)
    else isFalse fun heq => h (match heq with | rfl => rfl)
  | .plus P₁ Q₁, .plus P₂ Q₂ =>
    match instDecidableEq P₁ P₂, instDecidableEq Q₁ Q₂ with
    | isTrue h₁, isTrue h₂ => isTrue (congrArg₂ plus h₁ h₂)
    | isFalse h₁, _ => isFalse fun heq => h₁ (match heq with | rfl => rfl)
    | _, isFalse h₂ => isFalse fun heq => h₂ (match heq with | rfl => rfl)
  | .comp P₁ Q₁, .comp P₂ Q₂ =>
    match instDecidableEq P₁ P₂, instDecidableEq Q₁ Q₂ with
    | isTrue h₁, isTrue h₂ => isTrue (congrArg₂ comp h₁ h₂)
    | isFalse h₁, _ => isFalse fun heq => h₁ (match heq with | rfl => rfl)
    | _, isFalse h₂ => isFalse fun heq => h₂ (match heq with | rfl => rfl)
  | .star P₁, .star P₂ =>
    match instDecidableEq P₁ P₂ with
    | isTrue h => isTrue (congrArg star h)
    | isFalse h => isFalse fun heq => h (match heq with | rfl => rfl)
  | .zero, .epsilon | .zero, .char _ | .zero, .plus _ _ | .zero, .comp _ _ | .zero, .star _
  | .epsilon, .zero | .epsilon, .char _ | .epsilon, .plus _ _ | .epsilon, .comp _ _
  | .epsilon, .star _
  | .char _, .zero | .char _, .epsilon | .char _, .plus _ _ | .char _, .comp _ _
  | .char _, .star _
  | .plus _ _, .zero | .plus _ _, .epsilon | .plus _ _, .char _ | .plus _ _, .comp _ _
  | .plus _ _, .star _
  | .comp _ _, .zero | .comp _ _, .epsilon | .comp _ _, .char _ | .comp _ _, .plus _ _
  | .comp _ _, .star _
  | .star _, .zero | .star _, .epsilon | .star _, .char _ | .star _, .plus _ _
  | .star _, .comp _ _ =>
    isFalse fun heq => nomatch heq

/-- Syntactic AST node count of a regular expression. -/
@[expose] def size : RegularExpression α → ℕ
  | 0 => 1
  | 1 => 1
  | char _ => 1
  | P + Q => P.size + Q.size + 1
  | P * Q => P.size + Q.size + 1
  | star P => P.size + 1

/-! ### 2. Left-quotient semantics of `RegularExpression.deriv` -/

/-- `r.matchEpsilon` decides membership of the empty word in `r.matches'`. -/
theorem matchEpsilon_iff (r : RegularExpression α) :
    r.matchEpsilon = true ↔ [] ∈ r.matches' := by
  induction r with
  | zero => simp [matchEpsilon]
  | epsilon => simp [matchEpsilon]
  | char a => simp [matchEpsilon]
  | plus P Q ihP ihQ =>
    simp [matchEpsilon, Language.mem_add, ihP, ihQ]
  | comp P Q ihP ihQ =>
    simp only [comp_def, matchEpsilon, Bool.and_eq_true, ihP, ihQ, matches'_mul, Language.mem_mul]
    constructor
    · rintro ⟨hP, hQ⟩
      exact ⟨[], hP, [], hQ, rfl⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv
      exact ⟨hu, hv⟩
  | star P _ =>
    simp only [matchEpsilon, true_iff, matches'_star]
    exact Language.mem_kstar.mpr ⟨[], rfl, fun _ h => nomatch h⟩

/-- Iterated Brzozowski derivative of `r` along a word `w`. -/
@[expose] def derivWord [DecidableEq α] (r : RegularExpression α) (w : List α) :
    RegularExpression α :=
  w.foldl deriv r

@[simp] theorem derivWord_nil [DecidableEq α] (r : RegularExpression α) :
    r.derivWord [] = r :=
  rfl

@[simp] theorem derivWord_cons [DecidableEq α] (r : RegularExpression α) (a : α) (w : List α) :
    r.derivWord (a :: w) = (r.deriv a).derivWord w :=
  rfl

theorem derivWord_append [DecidableEq α] (r : RegularExpression α) (u v : List α) :
    r.derivWord (u ++ v) = (r.derivWord u).derivWord v :=
  List.foldl_append

theorem rmatch_eq_matchEpsilon_derivWord [DecidableEq α] (r : RegularExpression α) (w : List α) :
    r.rmatch w = (r.derivWord w).matchEpsilon := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih => exact ih (r.deriv a)

/-- The language of `r.derivWord w` is the left quotient of `r.matches'` by `w`. -/
@[simp] theorem matches'_derivWord [DecidableEq α] (r : RegularExpression α) (w : List α) :
    (r.derivWord w).matches' = r.matches'.leftQuotient w := by
  ext v
  rw [← rmatch_iff_matches', Language.mem_leftQuotient, ← rmatch_iff_matches',
    rmatch_eq_matchEpsilon_derivWord, rmatch_eq_matchEpsilon_derivWord, derivWord_append]

/-- The language of `r.deriv a` is the single-letter left quotient of `r.matches'` by `a`. -/
@[simp] theorem matches'_deriv [DecidableEq α] (r : RegularExpression α) (a : α) :
    (r.deriv a).matches' = r.matches'.leftQuotient [a] :=
  matches'_derivWord r [a]

/-! ### 3. ACI-plus normalization and normalized derivatives -/

/-- Normalize a regular expression into a finite set of summands, identifying expressions
modulo associativity, commutativity, and idempotence of `+`, additive zero `0`, left zero
annihilation `0 * Q = 0`, left unit `1 * Q = Q`, and right distributivity
`(P + Q) * R = P * R + Q * R`. -/
@[expose] def norm [DecidableEq α] : RegularExpression α → Finset (RegularExpression α)
  | 0 => ∅
  | 1 => {1}
  | char a => {char a}
  | P + Q => P.norm ∪ Q.norm
  | P * Q => P.norm.biUnion fun p => if p = 1 then Q.norm else {p * Q}
  | star P => {star P}

@[simp] theorem norm_zero [DecidableEq α] : (0 : RegularExpression α).norm = ∅ := rfl

@[simp] theorem norm_one [DecidableEq α] : (1 : RegularExpression α).norm = {1} := rfl

@[simp] theorem norm_char [DecidableEq α] (a : α) : (char a).norm = {char a} := rfl

@[simp] theorem norm_add [DecidableEq α] (P Q : RegularExpression α) :
    (P + Q).norm = P.norm ∪ Q.norm := rfl

@[simp] theorem norm_star [DecidableEq α] (P : RegularExpression α) :
    P.star.norm = {P.star} := rfl

@[simp] theorem norm_zero_mul [DecidableEq α] (Q : RegularExpression α) :
    (0 * Q).norm = ∅ := rfl

@[simp] theorem norm_one_mul [DecidableEq α] (Q : RegularExpression α) :
    (1 * Q).norm = Q.norm := by
  simp [norm]

theorem norm_add_mul [DecidableEq α] (P Q R : RegularExpression α) :
    ((P + Q) * R).norm = (P * R).norm ∪ (Q * R).norm := by
  simp [norm, Finset.union_biUnion]

/-- The language denoted by a finite set of regular-expression summands (their union). -/
@[expose] def matchesFinset (S : Finset (RegularExpression α)) : Language α :=
  { w | ∃ r ∈ S, w ∈ r.matches' }

@[simp] theorem mem_matchesFinset (S : Finset (RegularExpression α)) (w : List α) :
    w ∈ matchesFinset S ↔ ∃ r ∈ S, w ∈ r.matches' :=
  Iff.rfl

@[simp] theorem matchesFinset_empty : matchesFinset (∅ : Finset (RegularExpression α)) = 0 := by
  ext w
  simp

@[simp] theorem matchesFinset_singleton (r : RegularExpression α) :
    matchesFinset ({r} : Finset (RegularExpression α)) = r.matches' := by
  ext w
  simp

@[simp] theorem matchesFinset_union [DecidableEq α]
    (S T : Finset (RegularExpression α)) :
    matchesFinset (S ∪ T) = matchesFinset S + matchesFinset T := by
  ext w
  simp only [mem_matchesFinset, Finset.mem_union, Language.mem_add]
  exact ⟨fun ⟨r, hr, hw⟩ => hr.elim (fun h => Or.inl ⟨r, h, hw⟩) (fun h => Or.inr ⟨r, h, hw⟩),
    fun h => h.elim (fun ⟨r, hr, hw⟩ => ⟨r, Or.inl hr, hw⟩) (fun ⟨r, hr, hw⟩ => ⟨r, Or.inr hr, hw⟩)⟩

/-- Normalization preserves the language of every regular expression. -/
@[simp] theorem matchesFinset_norm [DecidableEq α] (r : RegularExpression α) :
    matchesFinset r.norm = r.matches' := by
  induction r with
  | zero => simp
  | epsilon => simp
  | char a => simp
  | plus P Q ihP ihQ =>
    simp [ihP, ihQ]
  | comp P Q ihP ihQ =>
    ext w
    simp only [comp_def, norm, mem_matchesFinset, Finset.mem_biUnion, matches'_mul,
      Language.mem_mul]
    constructor
    · rintro ⟨s, ⟨p, hp, hs⟩, hw⟩
      by_cases hp1 : p = 1
      · subst hp1
        simp only [↓reduceIte] at hs
        have hq : w ∈ Q.matches' := ihQ ▸ ⟨s, hs, hw⟩
        exact ⟨[], ihP ▸ ⟨1, hp, rfl⟩, w, hq, rfl⟩
      · simp only [hp1, ↓reduceIte, Finset.mem_singleton] at hs
        subst hs
        obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
        exact ⟨u, ihP ▸ ⟨p, hp, hu⟩, v, hv, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨p, hp, hup⟩ := (ihP ▸ hu : u ∈ matchesFinset P.norm)
      by_cases hp1 : p = 1
      · subst hp1
        have hu_nil : u = [] := (Language.mem_one u).mp hup
        subst hu_nil
        obtain ⟨q, hq, hvq⟩ := (ihQ ▸ hv : v ∈ matchesFinset Q.norm)
        exact ⟨q, ⟨1, hp, by simpa using hq⟩, hvq⟩
      · exact ⟨p * Q, ⟨p, hp, by simp [hp1]⟩, Language.mem_mul.mpr ⟨u, hup, v, hv, rfl⟩⟩
  | star P _ => simp

/-- Computable empty-word acceptance check on a finite set of normalized summands. -/
@[expose] def matchEpsilonFinset (S : Finset (RegularExpression α)) : Bool :=
  decide (∃ r ∈ S, r.matchEpsilon = true)

theorem matchEpsilonFinset_eq_true_iff (S : Finset (RegularExpression α)) :
    matchEpsilonFinset S = true ↔ [] ∈ matchesFinset S := by
  simp [matchEpsilonFinset, matchEpsilon_iff]

@[simp] theorem matchEpsilonFinset_norm [DecidableEq α] (r : RegularExpression α) :
    matchEpsilonFinset r.norm = r.matchEpsilon := by
  apply Bool.eq_iff_iff.mpr
  rw [matchEpsilonFinset_eq_true_iff, matchesFinset_norm, matchEpsilon_iff]

/-- Single-letter normalized Brzozowski derivative on finite sets of summands. -/
@[expose] def derivNorm [DecidableEq α] (S : Finset (RegularExpression α)) (a : α) :
    Finset (RegularExpression α) :=
  S.biUnion fun s => (s.deriv a).norm

private theorem derivNorm_mulElem [DecidableEq α] {Q : RegularExpression α} {a : α}
    (hQ : derivNorm Q.norm a = (Q.deriv a).norm) (p : RegularExpression α) :
    derivNorm (if p = 1 then Q.norm else {p * Q}) a =
      ((p.deriv a).norm.biUnion fun t => if t = 1 then Q.norm else {t * Q}) ∪
        if p.matchEpsilon = true then (Q.deriv a).norm else ∅ := by
  by_cases hp1 : p = 1
  · subst hp1
    simp [hQ, matchEpsilon]
  · simp only [hp1, ↓reduceIte, derivNorm, Finset.singleton_biUnion]
    change (if p.matchEpsilon = true then p.deriv a * Q + Q.deriv a else p.deriv a * Q).norm = _
    cases p.matchEpsilon
    · simp [norm]
    · simp [norm]

/-- Taking the normalized derivative of `r.norm` agrees exactly with normalizing `r.deriv a`. -/
@[simp] theorem derivNorm_norm [DecidableEq α] (r : RegularExpression α) (a : α) :
    derivNorm r.norm a = (r.deriv a).norm := by
  induction r with
  | zero => simp [derivNorm]
  | epsilon => simp [derivNorm]
  | char c => simp [derivNorm]
  | plus P Q ihP ihQ =>
    rw [plus_def, norm_add, derivNorm, Finset.union_biUnion]
    exact congrArg₂ (· ∪ ·) ihP ihQ
  | comp P Q ihP ihQ =>
    rw [comp_def]
    have hstep :
        derivNorm (P * Q).norm a =
          (P.norm.biUnion fun p =>
            (p.deriv a).norm.biUnion fun t => if t = 1 then Q.norm else {t * Q}) ∪
          (P.norm.biUnion fun p => if p.matchEpsilon = true then (Q.deriv a).norm else ∅) := by
      calc derivNorm (P * Q).norm a
        _ = P.norm.biUnion fun p => derivNorm (if p = 1 then Q.norm else {p * Q}) a := by
            simp only [norm, derivNorm, Finset.biUnion_biUnion]
        _ = P.norm.biUnion fun p =>
              ((p.deriv a).norm.biUnion fun t => if t = 1 then Q.norm else {t * Q}) ∪
              if p.matchEpsilon = true then (Q.deriv a).norm else ∅ := by
            refine Finset.biUnion_congr rfl fun p _ => derivNorm_mulElem ihQ p
        _ = _ := Finset.biUnion_union
    have hfirst :
        (P.norm.biUnion fun p =>
          (p.deriv a).norm.biUnion fun t => if t = 1 then Q.norm else {t * Q}) =
        (P.deriv a).norm.biUnion fun t => if t = 1 then Q.norm else {t * Q} := by
      rw [← Finset.biUnion_biUnion, ← derivNorm, ihP]
    have hsecond :
        (P.norm.biUnion fun p => if p.matchEpsilon = true then (Q.deriv a).norm else ∅) =
        if P.matchEpsilon = true then (Q.deriv a).norm else ∅ := by
      have hiff : (∃ p ∈ P.norm, p.matchEpsilon = true) ↔ P.matchEpsilon = true := by
        rw [← matchEpsilonFinset_norm P, matchEpsilonFinset, decide_eq_true_eq]
      ext x
      simp only [Finset.mem_biUnion, apply_ite (x ∈ ·), Finset.notMem_empty]
      constructor
      · rintro ⟨p, hp, hx⟩
        split_ifs at hx with hpe
        simp [hiff.mp ⟨p, hp, hpe⟩, hx]
      · intro hx
        split_ifs at hx with hP
        obtain ⟨p, hp, hpe⟩ := hiff.mpr hP
        exact ⟨p, hp, by simp [hpe, hx]⟩
    rw [hstep, hfirst, hsecond]
    simp only [deriv]
    cases P.matchEpsilon
    · simp [norm]
    · simp [norm]
  | star P _ =>
    simp [derivNorm]

/-- Iterating `derivNorm` along a word `w` from `r.norm` yields `(r.derivWord w).norm`. -/
@[simp] theorem foldl_derivNorm_norm [DecidableEq α] (r : RegularExpression α) (w : List α) :
    w.foldl derivNorm r.norm = (r.derivWord w).norm := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons, derivNorm_norm, derivWord_cons, ih]

/-- The language of `derivNorm S a` is the single-letter left quotient of `matchesFinset S`. -/
@[simp] theorem matchesFinset_derivNorm [DecidableEq α]
    (S : Finset (RegularExpression α)) (a : α) :
    matchesFinset (derivNorm S a) = (matchesFinset S).leftQuotient [a] := by
  ext w
  simp only [derivNorm, mem_matchesFinset, Finset.mem_biUnion, Language.mem_leftQuotient,
    List.singleton_append]
  constructor
  · rintro ⟨t, ⟨s, hs, ht⟩, hw⟩
    have hw' : w ∈ (s.deriv a).matches' := matchesFinset_norm (s.deriv a) ▸ ⟨t, ht, hw⟩
    rw [matches'_deriv, Language.mem_leftQuotient, List.singleton_append] at hw'
    exact ⟨s, hs, hw'⟩
  · rintro ⟨s, hs, hw⟩
    have hw' : w ∈ matchesFinset (s.deriv a).norm := by
      rw [matchesFinset_norm, matches'_deriv]
      exact hw
    obtain ⟨t, ht, hwt⟩ := hw'
    exact ⟨t, ⟨s, hs, ht⟩, hwt⟩

/-- Iterating `derivNorm` along `w` computes the `w`-left quotient of `matchesFinset S`. -/
theorem matchesFinset_foldl_derivNorm [DecidableEq α]
    (S : Finset (RegularExpression α)) (w : List α) :
    matchesFinset (w.foldl derivNorm S) = (matchesFinset S).leftQuotient w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons, ih, matchesFinset_derivNorm, ← Language.leftQuotient_append,
      List.singleton_append]

/-! ### 4. Explicit finite closure and Brzozowski's finiteness theorem -/

/-- Explicit finite set of regular-expression summands containing `r.norm` and closed under
`derivNorm`. Every reachable normalized derivative `(r.derivWord w).norm` is a subset of
`r.derivAtoms`. -/
@[expose] def derivAtoms [DecidableEq α] : RegularExpression α → Finset (RegularExpression α)
  | 0 => ∅
  | 1 => {1}
  | char a => {char a, 1}
  | P + Q => P.derivAtoms ∪ Q.derivAtoms
  | P * Q => (P.derivAtoms.erase 1).image (· * Q) ∪ Q.derivAtoms
  | star P => insert P.star ((P.derivAtoms.erase 1).image (· * P.star))

private theorem mulNorm_subset_comp_derivAtoms [DecidableEq α]
    {P Q : RegularExpression α} {S : Finset (RegularExpression α)}
    (hS : S ⊆ P.derivAtoms) (hQ : Q.norm ⊆ Q.derivAtoms) :
    (S.biUnion fun p => if p = 1 then Q.norm else {p * Q}) ⊆ (P * Q).derivAtoms := by
  intro t ht
  simp only [Finset.mem_biUnion] at ht
  obtain ⟨p, hp, htp⟩ := ht
  simp only [derivAtoms, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
  by_cases hp1 : p = 1
  · simp only [hp1, ↓reduceIte] at htp
    exact Or.inr (hQ htp)
  · simp only [hp1, ↓reduceIte, Finset.mem_singleton] at htp
    exact Or.inl ⟨p, ⟨hp1, hS hp⟩, htp.symm⟩

private theorem mulNorm_subset_star_derivAtoms [DecidableEq α]
    {P : RegularExpression α} {S : Finset (RegularExpression α)} (hS : S ⊆ P.derivAtoms) :
    (S.biUnion fun p => if p = 1 then P.star.norm else {p * P.star}) ⊆ P.star.derivAtoms := by
  intro t ht
  simp only [Finset.mem_biUnion] at ht
  obtain ⟨p, hp, htp⟩ := ht
  simp only [derivAtoms, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
  by_cases hp1 : p = 1
  · simp only [hp1, ↓reduceIte, norm_star, Finset.mem_singleton] at htp
    exact Or.inl htp
  · simp only [hp1, ↓reduceIte, Finset.mem_singleton] at htp
    exact Or.inr ⟨p, ⟨hp1, hS hp⟩, htp.symm⟩

/-- `r.norm` is contained in `r.derivAtoms`. -/
theorem norm_subset_derivAtoms [DecidableEq α] (r : RegularExpression α) :
    r.norm ⊆ r.derivAtoms := by
  induction r with
  | zero => exact Finset.Subset.rfl
  | epsilon => exact Finset.Subset.rfl
  | char a =>
    intro x hx
    simp_all [norm, derivAtoms]
  | plus P Q ihP ihQ =>
    exact Finset.union_subset_union ihP ihQ
  | comp P Q ihP ihQ =>
    exact mulNorm_subset_comp_derivAtoms ihP ihQ
  | star P _ =>
    intro x hx
    simp_all [norm, derivAtoms]

private theorem norm_deriv_subset_derivAtoms_of_mem [DecidableEq α] (r : RegularExpression α) :
    ∀ s ∈ r.derivAtoms, ∀ a : α, (s.deriv a).norm ⊆ r.derivAtoms := by
  induction r with
  | zero =>
    intro s hs
    exact False.elim (Finset.notMem_empty s hs)
  | epsilon =>
    intro s hs a
    simp only [derivAtoms, Finset.mem_singleton] at hs
    subst hs
    simp
  | char c =>
    intro s hs a
    simp only [derivAtoms, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp only [deriv]
      split_ifs <;> intro x hx <;> simp_all [derivAtoms]
    · simp
  | plus P Q ihP ihQ =>
    intro s hs a
    simp only [derivAtoms, Finset.mem_union] at hs
    rcases hs with hs | hs
    · exact (ihP s hs a).trans Finset.subset_union_left
    · exact (ihQ s hs a).trans Finset.subset_union_right
  | comp P Q ihP ihQ =>
    have hQderiv : ∀ a, (Q.deriv a).norm ⊆ Q.derivAtoms := by
      intro a
      rw [← derivNorm_norm]
      exact Finset.biUnion_subset.mpr fun q hq => ihQ q (norm_subset_derivAtoms Q hq) a
    intro s hs a
    simp only [derivAtoms, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hs
    rcases hs with ⟨p, ⟨_, hp⟩, rfl⟩ | hs
    · simp only [deriv]
      split_ifs
      · rw [norm_add]
        exact Finset.union_subset
          (mulNorm_subset_comp_derivAtoms (ihP p hp a) (norm_subset_derivAtoms Q))
          ((hQderiv a).trans Finset.subset_union_right)
      · exact mulNorm_subset_comp_derivAtoms (ihP p hp a) (norm_subset_derivAtoms Q)
    · exact (ihQ s hs a).trans Finset.subset_union_right
  | star P ihP =>
    have hPderiv : ∀ a, (P.deriv a).norm ⊆ P.derivAtoms := by
      intro a
      rw [← derivNorm_norm]
      exact Finset.biUnion_subset.mpr fun p hp => ihP p (norm_subset_derivAtoms P hp) a
    have hStarDeriv : ∀ a, (P.star.deriv a).norm ⊆ P.star.derivAtoms := fun a =>
      mulNorm_subset_star_derivAtoms (hPderiv a)
    intro s hs a
    simp only [derivAtoms, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hs
    rcases hs with rfl | ⟨p, ⟨_, hp⟩, rfl⟩
    · exact hStarDeriv a
    · simp only [deriv]
      split_ifs
      · rw [norm_add]
        exact Finset.union_subset (mulNorm_subset_star_derivAtoms (ihP p hp a)) (hStarDeriv a)
      · exact mulNorm_subset_star_derivAtoms (ihP p hp a)

/-- `derivNorm` preserves containment in `r.derivAtoms`. -/
theorem derivNorm_subset_derivAtoms [DecidableEq α] {r : RegularExpression α}
    {S : Finset (RegularExpression α)} (hS : S ⊆ r.derivAtoms) (a : α) :
    derivNorm S a ⊆ r.derivAtoms :=
  Finset.biUnion_subset.mpr fun s hs => norm_deriv_subset_derivAtoms_of_mem r s (hS hs) a

/-- Every iterated normalized derivative `(r.derivWord w).norm` is a subset of `r.derivAtoms`. -/
theorem norm_derivWord_subset_derivAtoms [DecidableEq α] (r : RegularExpression α) (w : List α) :
    (r.derivWord w).norm ⊆ r.derivAtoms := by
  rw [← foldl_derivNorm_norm]
  suffices ∀ S, S ⊆ r.derivAtoms → w.foldl derivNorm S ⊆ r.derivAtoms from
    this r.norm (norm_subset_derivAtoms r)
  induction w with
  | nil => exact fun _ hS => hS
  | cons a w ih =>
    intro S hS
    exact ih (derivNorm S a) (derivNorm_subset_derivAtoms hS a)

private theorem card_derivAtoms_erase_one_le_size [DecidableEq α] (r : RegularExpression α) :
    (r.derivAtoms.erase 1).card ≤ r.size := by
  induction r with
  | zero => simp [derivAtoms, size]
  | epsilon => simp [derivAtoms, size]
  | char a =>
    have hne : (char a : RegularExpression α) ≠ 1 := fun h => nomatch h
    simp [derivAtoms, size, Finset.erase_insert_of_ne hne]
  | plus P Q ihP ihQ =>
    rw [plus_def]
    calc ((P + Q).derivAtoms.erase 1).card
      _ = (P.derivAtoms.erase 1 ∪ Q.derivAtoms.erase 1).card := by
          change ((P.derivAtoms ∪ Q.derivAtoms).erase 1).card = _
          rw [Finset.erase_union_distrib]
      _ ≤ (P.derivAtoms.erase 1).card + (Q.derivAtoms.erase 1).card := Finset.card_union_le _ _
      _ ≤ P.size + Q.size := Nat.add_le_add ihP ihQ
      _ ≤ (P + Q).size := Nat.le_succ _
  | comp P Q ihP ihQ =>
    calc ((P * Q).derivAtoms.erase 1).card
      _ ≤ ((P.derivAtoms.erase 1).image (· * Q) ∪ Q.derivAtoms.erase 1).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [derivAtoms, Finset.mem_erase, Finset.mem_union] at hx ⊢
          rcases hx.2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hx.1, h⟩
      _ ≤ ((P.derivAtoms.erase 1).image (· * Q)).card + (Q.derivAtoms.erase 1).card :=
          Finset.card_union_le _ _
      _ ≤ (P.derivAtoms.erase 1).card + (Q.derivAtoms.erase 1).card :=
          Nat.add_le_add_right Finset.card_image_le _
      _ ≤ P.size + Q.size := Nat.add_le_add ihP ihQ
      _ ≤ (P * Q).size := Nat.le_succ _
  | star P ihP =>
    calc (P.star.derivAtoms.erase 1).card
      _ ≤ P.star.derivAtoms.card := Finset.card_erase_le
      _ ≤ ((P.derivAtoms.erase 1).image (· * P.star)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (P.derivAtoms.erase 1).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ P.size + 1 := Nat.add_le_add_right ihP 1

/-- Linear syntactic upper bound on the number of derivative atoms of `r`. -/
theorem card_derivAtoms_le_size_add_one [DecidableEq α] (r : RegularExpression α) :
    r.derivAtoms.card ≤ r.size + 1 := by
  have hsub : r.derivAtoms ⊆ insert 1 (r.derivAtoms.erase 1) := by
    intro x hx
    by_cases hx1 : x = 1
    · subst hx1
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx1, hx⟩)
  calc r.derivAtoms.card
    _ ≤ (insert 1 (r.derivAtoms.erase 1)).card := Finset.card_le_card hsub
    _ ≤ (r.derivAtoms.erase 1).card + 1 := Finset.card_insert_le _ _
    _ ≤ r.size + 1 := Nat.add_le_add_right (card_derivAtoms_erase_one_le_size r) 1

/-- **Brzozowski's finiteness theorem** ([Brzozowski1964]; mentioned in [Yu1997, §4.3]): the set
of all reachable normalized derivatives of `r`—modulo `RegularExpression.norm` (associativity,
commutativity, and idempotence of `+`, additive zero, `0 * Q = 0`, `1 * Q = Q`, and right
distributivity)—is finite over any alphabet with `[DecidableEq α]`. -/
theorem finite_range_norm_derivWord [DecidableEq α] (r : RegularExpression α) :
    (Set.range fun w : List α => (r.derivWord w).norm).Finite :=
  r.derivAtoms.powerset.finite_toSet.subset <| by
    rintro _ ⟨w, rfl⟩
    exact Finset.mem_powerset.mpr (norm_derivWord_subset_derivAtoms r w)

/-- Explicit exponential upper bound on the number of reachable normalized derivatives of `r`. -/
theorem ncard_range_norm_derivWord_le [DecidableEq α] (r : RegularExpression α) :
    (Set.range fun w : List α => (r.derivWord w).norm).ncard ≤ 2 ^ r.derivAtoms.card := by
  have hsub :
      (Set.range fun w : List α => (r.derivWord w).norm) ⊆ (r.derivAtoms.powerset : Set _) := by
    rintro _ ⟨w, rfl⟩
    exact Finset.mem_powerset.mpr (norm_derivWord_subset_derivAtoms r w)
  calc (Set.range fun w : List α => (r.derivWord w).norm).ncard
    _ ≤ (r.derivAtoms.powerset : Set _).ncard :=
        Set.ncard_le_ncard hsub r.derivAtoms.powerset.finite_toSet
    _ = r.derivAtoms.powerset.card := Set.ncard_coe_finset _
    _ = 2 ^ r.derivAtoms.card := Finset.card_powerset _

/-- Finiteness of semantic left quotients of `r.matches'` (the Myhill–Nerode bridge of
[Yu1997, §4.3]) directly from Brzozowski derivative finiteness. -/
theorem finite_range_leftQuotient_matches' (r : RegularExpression α) :
    (Set.range r.matches'.leftQuotient).Finite := by
  classical
  have hEq :
      Set.range r.matches'.leftQuotient =
        matchesFinset '' Set.range fun w : List α => (r.derivWord w).norm := by
    ext L
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(r.derivWord w).norm, ⟨w, rfl⟩, by rw [matchesFinset_norm, matches'_derivWord]⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, by rw [matchesFinset_norm, matches'_derivWord]⟩
  rw [hEq]
  exact (finite_range_norm_derivWord r).image matchesFinset

/-! ### 5. Certified executable residual automaton over any `[DecidableEq α]` -/

/-- A normalized Brzozowski derivative state of `r`: a finite set of summands contained in
`r.derivAtoms`. -/
@[ext]
structure BrzozowskiState [DecidableEq α] (r : RegularExpression α) where
  /-- The normalized set of regular-expression summands representing this state. -/
  summands : Finset (RegularExpression α)
  /-- Containment of every summand in the finite closure `r.derivAtoms`. -/
  subset_derivAtoms : summands ⊆ r.derivAtoms

/-- Computable decidable equality on `r.BrzozowskiState`. -/
instance instDecidableEqBrzozowskiState [DecidableEq α] (r : RegularExpression α) :
    DecidableEq r.BrzozowskiState :=
  fun p q => decidable_of_iff (p.summands = q.summands) BrzozowskiState.ext_iff.symm

/-- Equivalence between `r.BrzozowskiState` and `r.derivAtoms.powerset`. -/
@[expose] def brzozowskiStateEquivPowerset [DecidableEq α] (r : RegularExpression α) :
    r.BrzozowskiState ≃ r.derivAtoms.powerset where
  toFun q := ⟨q.summands, Finset.mem_powerset.mpr q.subset_derivAtoms⟩
  invFun s := ⟨s.val, Finset.mem_powerset.mp s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `r.BrzozowskiState`. -/
instance instFintypeBrzozowskiState [DecidableEq α] (r : RegularExpression α) :
    Fintype r.BrzozowskiState :=
  Fintype.ofEquiv r.derivAtoms.powerset (brzozowskiStateEquivPowerset r).symm

/-- Exact state count of `r.BrzozowskiState`. -/
theorem card_brzozowskiState [DecidableEq α] (r : RegularExpression α) :
    Fintype.card r.BrzozowskiState = 2 ^ r.derivAtoms.card := by
  rw [Fintype.card_congr (brzozowskiStateEquivPowerset r), Fintype.card_coe, Finset.card_powerset]

/-- The certified executable Brzozowski residual deterministic automaton (`DA.FinAcc`) of `r`,
defined over any alphabet with `[DecidableEq α]` (finite or infinite). -/
@[expose] def brzozowskiDA [DecidableEq α] (r : RegularExpression α) :
    DA.FinAcc r.BrzozowskiState α where
  tr q a := ⟨derivNorm q.summands a, derivNorm_subset_derivAtoms q.subset_derivAtoms a⟩
  start := ⟨r.norm, norm_subset_derivAtoms r⟩
  accept := { q | matchEpsilonFinset q.summands = true }

/-- Computable acceptance predicate for `r.brzozowskiDA`. -/
instance instDecidablePredMemAcceptBrzozowskiDA [DecidableEq α]
    (r : RegularExpression α) : DecidablePred (· ∈ r.brzozowskiDA.accept) :=
  fun q => inferInstanceAs (Decidable (matchEpsilonFinset q.summands = true))

theorem summands_mtr_brzozowskiDA [DecidableEq α] (r : RegularExpression α)
    (q : r.BrzozowskiState) (w : List α) :
    (r.brzozowskiDA.mtr q w).summands = w.foldl derivNorm q.summands := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (r.brzozowskiDA.tr q a)

/-- Running `r.brzozowskiDA` from its start state on `w` lands on `(r.derivWord w).norm`. -/
@[simp] theorem summands_mtr_brzozowskiDA_start [DecidableEq α] (r : RegularExpression α)
    (w : List α) :
    (r.brzozowskiDA.mtr r.brzozowskiDA.start w).summands = (r.derivWord w).norm := by
  rw [summands_mtr_brzozowskiDA]
  exact foldl_derivNorm_norm r w

/-- Residual-language invariant: from any state `q`, `r.brzozowskiDA` accepts exactly
`matchesFinset q.summands`. -/
theorem mem_accept_mtr_brzozowskiDA_iff [DecidableEq α] (r : RegularExpression α)
    (q : r.BrzozowskiState) (w : List α) :
    r.brzozowskiDA.mtr q w ∈ r.brzozowskiDA.accept ↔ w ∈ matchesFinset q.summands := by
  change matchEpsilonFinset (r.brzozowskiDA.mtr q w).summands = true ↔ _
  rw [summands_mtr_brzozowskiDA, matchEpsilonFinset_eq_true_iff, matchesFinset_foldl_derivNorm,
    Language.mem_leftQuotient, List.append_nil]

/-- **Correctness of the Brzozowski residual automaton**: `r.brzozowskiDA` accepts `r.matches'`. -/
@[simp] theorem language_brzozowskiDA [DecidableEq α] (r : RegularExpression α) :
    language r.brzozowskiDA = r.matches' := by
  ext w
  rw [mem_language]
  change r.brzozowskiDA.mtr r.brzozowskiDA.start w ∈ r.brzozowskiDA.accept ↔ w ∈ r.matches'
  rw [mem_accept_mtr_brzozowskiDA_iff]
  exact (congrArg (w ∈ ·) (matchesFinset_norm r)).to_iff

/-! ### 6. Computable reachable-state residual DFA over finite alphabets -/

/-- Computable finite set of all normalized derivatives reachable from `r.norm` over a finite
alphabet, computed by early-terminating fixed-point closure (`DFA.finsetClosure`). -/
@[expose] def reachableDerivFinset [DecidableEq α] [Fintype α] (r : RegularExpression α) :
    Finset (Finset (RegularExpression α)) :=
  DFA.finsetClosure
    (fun states => states ∪ states.biUnion fun S => Finset.univ.image (derivNorm S))
    (2 ^ r.derivAtoms.card)
    {r.norm}

/-- A normalized state lies in `r.reachableDerivFinset` iff it equals `(r.derivWord w).norm`
for some input word `w`. -/
theorem mem_reachableDerivFinset_iff [DecidableEq α] [Fintype α]
    (r : RegularExpression α) (S : Finset (RegularExpression α)) :
    S ∈ r.reachableDerivFinset ↔ ∃ w : List α, (r.derivWord w).norm = S := by
  simpa only [reachableDerivFinset, foldl_derivNorm_norm] using
    DFA.mem_finsetClosure_step_iff derivNorm r.norm (2 ^ r.derivAtoms.card)
      (fun states hstates =>
        (Finset.card_le_card fun T hT => by
          obtain ⟨w, rfl⟩ := hstates T hT
          rw [foldl_derivNorm_norm]
          exact Finset.mem_powerset.mpr (norm_derivWord_subset_derivAtoms r w)).trans_eq
          (Finset.card_powerset _)) S

theorem norm_mem_reachableDerivFinset [DecidableEq α] [Fintype α] (r : RegularExpression α) :
    r.norm ∈ r.reachableDerivFinset :=
  (mem_reachableDerivFinset_iff r r.norm).mpr ⟨[], rfl⟩

theorem derivNorm_mem_reachableDerivFinset [DecidableEq α] [Fintype α] {r : RegularExpression α}
    {S : Finset (RegularExpression α)} (hS : S ∈ r.reachableDerivFinset) (a : α) :
    derivNorm S a ∈ r.reachableDerivFinset := by
  obtain ⟨w, rfl⟩ := (mem_reachableDerivFinset_iff r S).mp hS
  exact (mem_reachableDerivFinset_iff r _).mpr
    ⟨w ++ [a], by rw [derivWord_append, derivWord_cons, derivWord_nil, derivNorm_norm]⟩

/-- The reachable normalized derivative set has size at most `2 ^ r.derivAtoms.card`. -/
theorem card_reachableDerivFinset_le [DecidableEq α] [Fintype α] (r : RegularExpression α) :
    r.reachableDerivFinset.card ≤ 2 ^ r.derivAtoms.card := by
  calc r.reachableDerivFinset.card
    _ ≤ r.derivAtoms.powerset.card := Finset.card_le_card fun S hS => by
          obtain ⟨w, rfl⟩ := (mem_reachableDerivFinset_iff r S).mp hS
          exact Finset.mem_powerset.mpr (norm_derivWord_subset_derivAtoms r w)
    _ = 2 ^ r.derivAtoms.card := Finset.card_powerset _

/-- The accessible, executable Brzozowski residual deterministic automaton (`DA.FinAcc`) over a
finite alphabet, whose state space is precisely `r.reachableDerivFinset`. -/
@[expose] def reachableDerivDA [DecidableEq α] [Fintype α] (r : RegularExpression α) :
    DA.FinAcc r.reachableDerivFinset α where
  tr q a := ⟨derivNorm q.val a, derivNorm_mem_reachableDerivFinset q.property a⟩
  start := ⟨r.norm, norm_mem_reachableDerivFinset r⟩
  accept := { q | matchEpsilonFinset q.val = true }

/-- Computable acceptance predicate for `r.reachableDerivDA`. -/
instance instDecidablePredMemAcceptReachableDerivDA [DecidableEq α] [Fintype α]
    (r : RegularExpression α) : DecidablePred (· ∈ r.reachableDerivDA.accept) :=
  fun q => inferInstanceAs (Decidable (matchEpsilonFinset q.val = true))

theorem val_mtr_reachableDerivDA [DecidableEq α] [Fintype α] (r : RegularExpression α)
    (q : r.reachableDerivFinset) (w : List α) :
    (r.reachableDerivDA.mtr q w).val = w.foldl derivNorm q.val := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (r.reachableDerivDA.tr q a)

@[simp] theorem val_mtr_reachableDerivDA_start [DecidableEq α] [Fintype α]
    (r : RegularExpression α) (w : List α) :
    (r.reachableDerivDA.mtr r.reachableDerivDA.start w).val = (r.derivWord w).norm := by
  rw [val_mtr_reachableDerivDA]
  exact foldl_derivNorm_norm r w

/-- Every state of `r.reachableDerivDA` is reachable from its start state. -/
theorem reachable_reachableDerivDA [DecidableEq α] [Fintype α] (r : RegularExpression α)
    (q : r.reachableDerivFinset) :
    ∃ w : List α, r.reachableDerivDA.mtr r.reachableDerivDA.start w = q := by
  obtain ⟨w, hw⟩ := (mem_reachableDerivFinset_iff r q.val).mp q.property
  exact ⟨w, Subtype.ext ((val_mtr_reachableDerivDA_start r w).trans hw)⟩

/-- Residual-language invariant for `r.reachableDerivDA`. -/
theorem mem_accept_mtr_reachableDerivDA_iff [DecidableEq α] [Fintype α]
    (r : RegularExpression α) (q : r.reachableDerivFinset) (w : List α) :
    r.reachableDerivDA.mtr q w ∈ r.reachableDerivDA.accept ↔ w ∈ matchesFinset q.val := by
  change matchEpsilonFinset (r.reachableDerivDA.mtr q w).val = true ↔ _
  rw [val_mtr_reachableDerivDA, matchEpsilonFinset_eq_true_iff, matchesFinset_foldl_derivNorm,
    Language.mem_leftQuotient, List.append_nil]

/-- **Correctness of the accessible Brzozowski residual automaton**: `r.reachableDerivDA` accepts
`r.matches'`. -/
@[simp] theorem language_reachableDerivDA [DecidableEq α] [Fintype α] (r : RegularExpression α) :
    language r.reachableDerivDA = r.matches' := by
  ext w
  rw [mem_language]
  change r.reachableDerivDA.mtr r.reachableDerivDA.start w ∈ r.reachableDerivDA.accept ↔
    w ∈ r.matches'
  rw [mem_accept_mtr_reachableDerivDA_iff]
  exact (congrArg (w ∈ ·) (matchesFinset_norm r)).to_iff

/-! ### 7. Concrete checked executable witnesses -/

-- Words over `Fin 2` ending in `01`: the reachable residual DFA has exactly 3 states.
private example :
    let r : RegularExpression (Fin 2) :=
      (char (0 : Fin 2) + char (1 : Fin 2)).star * char (0 : Fin 2) * char (1 : Fin 2)
    r.reachableDerivFinset.card = 3 ∧
      r.reachableDerivDA.mtr r.reachableDerivDA.start [0, 1, 0, 1] ∈ r.reachableDerivDA.accept ∧
      r.reachableDerivDA.mtr r.reachableDerivDA.start [0, 1, 0] ∉ r.reachableDerivDA.accept := by
  decide

-- Star-of-star collapse: raw `RegularExpression.deriv` grows (`derivWord [0] ≠ derivWord [0, 0]`),
-- while normalized derivatives collapse to 2 reachable states.
private example :
    let r : RegularExpression (Fin 1) := (char (0 : Fin 1)).star.star
    r.derivWord [0] ≠ r.derivWord [0, 0] ∧
      r.reachableDerivFinset.card = 2 ∧
      r.brzozowskiDA.mtr r.brzozowskiDA.start [0, 0, 0] =
        r.brzozowskiDA.mtr r.brzozowskiDA.start [0] := by
  decide

-- Boundary cases: empty language over `Empty`, empty-word language over `Fin 1`, and
-- `brzozowskiDA` over the infinite alphabet `ℕ`.
private example :
    (0 : RegularExpression Empty).reachableDerivFinset.card = 1 ∧
      (1 : RegularExpression (Fin 1)).reachableDerivFinset.card = 2 := by
  decide

private example :
    let r : RegularExpression ℕ := (char (0 : ℕ) + char (1 : ℕ)).star * char (2 : ℕ)
    r.brzozowskiDA.mtr r.brzozowskiDA.start [0, 1, 2] ∈ r.brzozowskiDA.accept ∧
      r.brzozowskiDA.mtr r.brzozowskiDA.start [0, 3, 2] ∉ r.brzozowskiDA.accept := by
  decide

end RegularExpression
