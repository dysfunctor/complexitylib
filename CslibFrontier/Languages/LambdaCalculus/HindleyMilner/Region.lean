/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Scheme

/-!
# Monomorphic regions between let bindings

The leaves of a region refer either to lambda parameters by de Bruijn index
or to results of other regions by name. A named result is universally quantified.
Each use takes an independent instance, then supplies the enclosing parameters
from the declaration site. These applications restore precisely the sharing
between uses that inference must preserve.

## Main results

* `Region.call_iff` characterizes a call in a deeper scope.
* `Region.abstract_iff` relates abstracting the surrounding parameters to currying.
* `Region.check_iff` checks even an unused declaration.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

/-- A result is a monotype with implicitly universally quantified unknowns.
Absence of a result denotes a failed dependency. -/
abbrev Results (Base : Type u) := ℕ → Option (Mono Base ℕ)

/-- Bound indices name monomorphic parameters, free names denote definitions. -/
abbrev Region := LocallyNameless.Untyped.Term ℕ

namespace Region

variable {Base : Type u} {X : Type v} {Δ : List (Mono Base X)}
  {a : Mono Base X} {r : Region} {db : Results Base}

/-- Read a fresh instance of a successfully inferred signature. -/
@[expose] def Instance (s : Option (Mono Base ℕ)) (a : Mono Base X) : Prop :=
  ∃ t, s = some t ∧ ∃ σ : ℕ → Mono Base X, t.subst σ = a

/-- Each reference is instantiated independently. A lambda parameter is shared. -/
@[expose] def Types (db : Results Base) (Δ : List (Mono Base X)) :
    Region → Mono Base X → Prop
  | .bvar i, a => Δ[i]? = some a
  | .fvar i, a => Instance (db i) a
  | .abs b, a => ∃ d c, a = .arrow d c ∧ Types db (d :: Δ) b c
  | .app f x, a => ∃ b, Types db Δ f (.arrow b a) ∧ Types db Δ x b

/-- The innermost binder becomes the final argument. -/
@[expose] def curry : List (Mono Base X) → Mono Base X → Mono Base X
  | [], a => a
  | d :: ds, a => curry ds (.arrow d a)

/-- Turn the surrounding stack into an explicit list of parameters. -/
@[expose] def abstract : ℕ → Region → Region
  | 0, t => t
  | n + 1, t => abstract n (.abs t)

/-- Instantiate a signature capturing `n` parameters, beneath `i` further binders. -/
@[expose] def call (name : ℕ) : ℕ → ℕ → Region
  | 0, _ => .fvar name
  | n + 1, i => .app (call name n (i + 1)) (.bvar i)

/-- Project the body type by `(λx y. x) body value`, retaining both checks. -/
@[expose] def check (value body : Region) : Region :=
  .app (.app (.abs (.abs (.bvar 1))) body) value

theorem call_iff (name : ℕ) {n i : ℕ} (size : Δ.length = i + n) :
    Types db Δ (call name n i) a ↔ Instance (db name) (curry (Δ.drop i) a) := by
  induction n generalizing i a with
  | zero =>
    rw [Nat.add_zero] at size
    rw [← size, List.drop_length, curry, call, Types]
  | succ n ih =>
    have hi : i < Δ.length := by omega
    rw [call, Types, List.drop_eq_getElem_cons hi, curry]
    simp only [Types, List.getElem?_eq_getElem hi, Option.some.injEq, exists_eq_right']
    exact ih (by omega)

theorem abstract_iff :
    Types db [] (abstract Δ.length r) (curry Δ a) ↔ Types db Δ r a := by
  induction Δ generalizing r a with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons, abstract, curry, ih, Types]
    simp

theorem check_iff {d b : Region} :
    Types db Δ (check d b) a ↔ Types db Δ b a ∧ ∃ x, Types db Δ d x := by
  simp [check, Types]

end Region

end Cslib.LambdaCalculus.HindleyMilner
