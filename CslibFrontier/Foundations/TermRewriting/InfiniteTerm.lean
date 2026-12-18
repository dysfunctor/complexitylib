/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.PFunctor.Univariate.M
public import Mathlib.ModelTheory.Semantics

/-!
# Possibly infinite first-order terms

A substitution can solve `x = f(x, x)` by sending `x` to the infinite binary tree
labelled by `f`. In unrestricted unification the **inputs** remain finite
[DworkKanellakisMitchell1984], §2.2, pp. 38–39.

## Main definitions

* `InfiniteTerm` admits finite and infinite trees over any first-order language.
* `IsUnrestrictedUnifier` evaluates both terms under one assignment of such trees.

## Main results

* `InfiniteTerm.func_inj` recovers the ranked symbol and all arguments from an application.
-/

public section

open FirstOrder

namespace Cslib.TermRewriting

/-- One layer of a term. The alphabet is that of `Term.listEncode`. A variable has
no children and an `n`-ary function has one child at each position in `Fin n`. -/
@[expose] def InfiniteTerm.shape (L : Language) (α : Type*) : PFunctor :=
  ⟨α ⊕ (Σ n, L.Functions n), Sum.elim (fun _ => Fin 0) (fun f => Fin f.1)⟩

/-- Possibly infinite terms over `L` with variables in `α`, as a final coalgebra. -/
abbrev InfiniteTerm (L : Language) (α : Type*) := (InfiniteTerm.shape L α).M

variable {L : Language} {α β : Type*}

namespace InfiniteTerm

/-- A variable leaf. -/
@[expose] def var (x : α) : InfiniteTerm L α :=
  PFunctor.M.mk (.mk (.inl x) Fin.elim0)

/-- Place a function symbol above its ordered arguments. -/
@[expose] def func {n : ℕ} (f : L.Functions n) (xs : Fin n → InfiniteTerm L α) : InfiniteTerm L α :=
  PFunctor.M.mk (.mk (.inr ⟨n, f⟩) xs)

/-- Interpret functions by tree formation so that `Term.realize` substitutes trees
into a finite term. Term evaluation ignores relations, which we interpret as empty. -/
scoped instance : L.Structure (InfiniteTerm L α) where
  funMap f xs := func f xs
  RelMap _ _ := False

/-- Equal applications have the same function symbol, arity and children.
Symbols at different arities may belong to different types. -/
theorem func_inj {n m : ℕ} {f : L.Functions n} {g : L.Functions m}
    {xs : Fin n → InfiniteTerm L α} {ys : Fin m → InfiniteTerm L α}
    (e : func f xs = func g ys) : HEq f g ∧ ∃ h : n = m, ∀ i, xs i = ys (i.cast h) := by
  have h := PFunctor.M.mk_inj e
  have eq : Sum.inr (α := α) (⟨n, f⟩ : Σ k, L.Functions k) = Sum.inr ⟨m, g⟩ :=
    congrArg Sigma.fst h
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj (Sum.inr.inj eq)
  exact ⟨HEq.rfl, rfl, congrFun (eq_of_heq (Sigma.mk.inj h).2)⟩

end InfiniteTerm

open scoped InfiniteTerm

/-- The same substitution into possibly infinite trees makes two finite terms equal. -/
@[expose] def IsUnrestrictedUnifier (σ : α → InfiniteTerm L β) (s t : L.Term α) : Prop :=
  s.realize σ = t.realize σ

end Cslib.TermRewriting
