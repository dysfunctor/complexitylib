/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Scheme
public import Mathlib.Logic.Equiv.Nat

/-!
# Principal answers for open terms

An answer describes both the constraints on the initial environment and the
type inferred under those constraints. A single substitution must realize both
parts. This matters even for a variable, since its scheme may share unknowns
with other entries in the environment.

## Main results

* `Answer.fresh_iff` gives the exact instances of a fresh copy of a scheme.
* `Answer.abstract_iff` discharges a monomorphic parameter.
* `Answer.generalizes` compares every admissible scheme at a let with the
  one inferred for the definition.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

/-- All assumptions arise from one common substitution of the input unknowns. -/
@[expose] def EnvInstance {Base : Type u} {X : Type v}
    (Γ : List (Scheme Base ℕ)) (Δ : List (Scheme Base X)) : Prop :=
  ∃ σ : ℕ → Mono Base X, Γ.map (Scheme.subst σ) = Δ

/-- Inference may refine a free unknown of the input environment. The resulting
types and the root type use a common set of residual unknowns. -/
structure Answer (Base : Type u) where
  /-- How the unknowns in the environment are constrained. -/
  refineEnv : ℕ → Mono Base ℕ
  /-- Type of the term itself. -/
  type : Mono Base ℕ

namespace Answer

variable {Base : Type u} {X : Type v}

/-- Environment obtained by applying the constraints of the answer. -/
@[expose] def context (r : Answer Base) (Γ : List (Scheme Base ℕ)) :=
  Γ.map (Scheme.subst r.refineEnv)

/-- One assignment realizes the entire output, simultaneously at every
assumption and at the root. Unknowns absent from `Γ` need no constraints. -/
@[expose] def Realizes (r : Answer Base) (Γ : List (Scheme Base ℕ))
    (Δ : List (Scheme Base X)) (t : Mono Base X) : Prop :=
  ∃ ρ : ℕ → Mono Base X, (r.context Γ).map (Scheme.subst ρ) = Δ ∧ r.type.subst ρ = t

/-- Allocate even names for the free unknowns and odd names for the parameters.
This takes a new instance of the scheme, independently at each lookup. -/
@[expose] def fresh (s : Scheme Base ℕ) : Answer Base :=
  ⟨fun i => unknown (Equiv.natSumNatEquivNat (.inl i)),
   s.body.subst fun x => unknown (Equiv.natSumNatEquivNat x)⟩

theorem fresh_iff {s : Scheme Base ℕ} {Γ : List (Scheme Base ℕ)}
    {Δ : List (Scheme Base X)} {t : Mono Base X} :
    (fresh s).Realizes Γ Δ t ↔
      ∃ σ : ℕ → Mono Base X, Γ.map (Scheme.subst σ) = Δ ∧ (s.subst σ).IsInstance t := by
  simp only [Realizes, context, fresh, Scheme.subst_isInstance_iff, List.map_map,
    Function.comp_def, Scheme.subst_subst, Ty.subst_subst]
  constructor
  · rintro ⟨ρ, h, rfl⟩
    refine ⟨fun i => ρ (Equiv.natSumNatEquivNat (.inl i)), h,
      fun i => ρ (Equiv.natSumNatEquivNat (.inr i)), ?_⟩
    congr 1
    funext x
    cases x <;> rfl
  · rintro ⟨σ, rfl, θ, rfl⟩
    refine ⟨Sum.elim σ θ ∘ Equiv.natSumNatEquivNat.symm, ?_, ?_⟩
    · apply map_subst_eq_iff.mpr
      intro i _
      change Sum.elim σ θ (Equiv.natSumNatEquivNat.symm (Equiv.natSumNatEquivNat _)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · congr 1
      funext i
      exact congrArg (Sum.elim σ θ) (Equiv.symm_apply_apply _ i)

/-- Reserve unknown zero for the lambda binder and shift every old name up one. -/
@[expose] def extend (Γ : List (Scheme Base ℕ)) : List (Scheme Base ℕ) :=
  Scheme.mono (unknown 0) :: Γ.map (Scheme.subst fun i => unknown (i+1))

/-- Discharge the distinguished unknown of the extended environment. -/
@[expose] def abstract (r : Answer Base) : Answer Base :=
  ⟨fun i => r.refineEnv (i+1), .arrow (r.refineEnv 0) r.type⟩

theorem abstract_iff {r : Answer Base} {Γ : List (Scheme Base ℕ)}
    {Δ : List (Scheme Base X)} {t : Mono Base X} :
    r.abstract.Realizes Γ Δ t ↔
      ∃ a b, t = .arrow a b ∧ r.Realizes (extend Γ) (Scheme.mono a :: Δ) b := by
  simp only [Realizes, context, abstract, extend, List.map_cons, Scheme.subst_mono,
    List.cons.injEq, List.map_map, Function.comp_def, Scheme.subst_subst]
  constructor
  · rintro ⟨ρ, h, rfl⟩
    exact ⟨(r.refineEnv 0).subst ρ, r.type.subst ρ, rfl, ρ, ⟨rfl, h⟩, rfl⟩
  · rintro ⟨a, b, rfl, ρ, ⟨e, h⟩, rfl⟩
    have eq : (r.refineEnv 0).subst ρ = a := subst_free_injective (congrArg Scheme.body e)
    exact ⟨ρ, h, congrArg (fun u => Ty.arrow u _) eq⟩

/-- The inferred type scheme for use in the body of a let. -/
@[expose] def scheme (r : Answer Base) (Γ : List (Scheme Base ℕ)) : Scheme Base ℕ :=
  generalize (r.context Γ) r.type

/-- Environment for the body after solving the definition. -/
@[expose] def bindEnv (r : Answer Base) (Γ : List (Scheme Base ℕ)) :=
  let solved := r.context Γ
  generalize solved r.type :: solved

/-- Compose the constraints made by the definition and by the body. -/
@[expose] def bind (r b : Answer Base) : Answer Base :=
  ⟨fun i => (r.refineEnv i).subst b.refineEnv, b.type⟩

variable {r b : Answer Base} {Γ : List (Scheme Base ℕ)} {Δ : List (Scheme Base X)}
  {s : Scheme Base X} {a : Mono Base X}

theorem Realizes.envInstance (h : r.Realizes Γ Δ a) : EnvInstance Γ Δ := by
  obtain ⟨ρ, rfl, _⟩ := h
  refine ⟨fun i => (r.refineEnv i).subst ρ, ?_⟩
  simp only [context, List.map_map, Function.comp_def, Scheme.subst_subst]

theorem bind_iff :
    (r.bind b).Realizes Γ Δ a ↔ ∃ s, b.Realizes (r.bindEnv Γ) (s :: Δ) a := by
  simp only [Realizes, bind, bindEnv, context, List.map_cons, List.cons.injEq, List.map_map,
    Function.comp_def, Scheme.subst_subst, Ty.subst_subst]
  exact ⟨fun ⟨ρ, e, h⟩ => ⟨_, ρ, ⟨rfl, e⟩, h⟩,
    fun ⟨_, ρ, ⟨_, e⟩, h⟩ => ⟨ρ, e, h⟩⟩

theorem definition (h : EnvInstance (r.bindEnv Γ) (s :: Δ)) :
    r.Realizes Γ (Δ.map (Scheme.subst free)) s.body := by
  obtain ⟨σ, e⟩ := h
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  exact generalize_moreGeneral_iff.mp (.refl _)

theorem generalizes (h : r.Realizes Γ (Δ.map (Scheme.subst free)) s.body)
    (witness : Mono Base X) :
    ∃ t, EnvInstance (r.bindEnv Γ) (t :: Δ) ∧ t.MoreGeneral s := by
  obtain ⟨δ, e, eq⟩ := h
  let drop := Sum.elim (unknown (Base := Base) (X := X)) fun _ : ℕ => witness
  let σ i := (δ i).subst drop
  have shared : (r.context Γ).map (Scheme.subst σ) = Δ := by
    have h' := congrArg (List.map (Scheme.subst drop)) e
    have id : (fun i => (free (Base := Base) i).subst drop) = unknown := rfl
    simp only [List.map_map, Function.comp_def, Scheme.subst_subst, id, Scheme.subst_id] at h'
    exact h'.trans (List.map_id Δ)
  refine ⟨(r.scheme Γ).subst σ, ⟨σ, congrArg (List.cons _) shared⟩,
    generalize_moreGeneral_iff.mpr ⟨δ, ?_, eq⟩⟩
  rw [shared, e]

end Answer

end Cslib.LambdaCalculus.HindleyMilner
