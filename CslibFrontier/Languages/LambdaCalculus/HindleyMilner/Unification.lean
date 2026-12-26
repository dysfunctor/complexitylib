/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Scheme
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.RankedTermGraph

/-!
# Unifying monotypes

Transport the existing first-order unifier along the STLC type equivalence.
Fixed atoms are nullary constructors, so distinct atoms never unify.

## Main results

* `unify_sound` shows that every instance of the returned substitution solves the equations.
* `unify_complete` shows that every solution absorbs the returned substitution,
  including on unknowns absent from the equations.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open TermRewriting

universe u v w

variable {Base : Type u} {X : Type v} {Y : Type w}

/-- A simultaneous solution of a list of monotype equations. -/
@[expose] def Unifies (σ : X → Mono Base Y)
    (eqs : List (Mono Base X × Mono Base X)) : Prop :=
  ∀ p ∈ eqs, p.1.subst σ = p.2.subst σ

private def encode (eqs : List (Mono Base X × Mono Base X)) :=
  eqs.map (Prod.map typeTermEquiv typeTermEquiv)

private theorem unifies_iff {σ : X → Mono Base Y} {eqs : List (Mono Base X × Mono Base X)} :
    Unifies σ eqs ↔ IsUnifierList (fun i => typeTermEquiv (σ i)) (encode eqs) := by
  simp only [Unifies, IsUnifierList, encode, List.forall_mem_map, Prod.map,
    typeTermEquiv_subst, Equiv.apply_eq_iff_eq]

variable [DecidableEq Base] [DecidableEq X]

private instance (n : ℕ) : DecidableEq ((typeLanguage Base).Functions n) := by
  change DecidableEq (TypeSymbol Base n)
  intro a b
  cases a <;> cases b
  · rename_i a b
    exact decidable_of_iff (a = b) ⟨congrArg TypeSymbol.atom, TypeSymbol.atom.inj⟩
  · exact isTrue rfl

/-- Compute a most general solution of monotype equations when one exists. -/
def unify (eqs : List (Mono Base X × Mono Base X)) : Option (X → Mono Base X) :=
  (unifyList (encode eqs)).map fun μ i => typeTermEquiv.symm (μ i)

variable {eqs : List (Mono Base X × Mono Base X)}

theorem unify_sound {μ : X → Mono Base X} (h : unify eqs = some μ) (τ : X → Mono Base Y) :
    Unifies (fun i => (μ i).subst τ) eqs := by
  obtain ⟨θ, hθ, rfl⟩ := Option.map_eq_some_iff.mp h
  have sol : Unifies (fun i => typeTermEquiv.symm (θ i)) eqs := by
    rw [unifies_iff]
    simpa only [Equiv.apply_symm_apply] using unifyList_sound hθ
  intro p hp
  rw [← Ty.subst_subst, ← Ty.subst_subst, sol p hp]

theorem unify_complete {σ : X → Mono Base Y} (h : Unifies σ eqs) :
    ∃ μ, unify eqs = some μ ∧ ∀ i, (μ i).subst σ = σ i := by
  have sol := unifies_iff.mp h
  obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.mp (unifyList_complete sol)
  refine ⟨_, Option.map_eq_some_iff.mpr ⟨θ, hθ, rfl⟩, fun i => ?_⟩
  apply typeTermEquiv.injective
  rw [← typeTermEquiv_subst, Equiv.apply_symm_apply]
  exact unifyList_mgu_general hθ sol i

end Cslib.LambdaCalculus.HindleyMilner
