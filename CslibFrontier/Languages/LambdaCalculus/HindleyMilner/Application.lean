/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Answer
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Unification
import Std.Data.HashSet.Lemmas

/-!
# Combining independent inferences

The function and argument receive the same environment. Each may constrain it in
a different way. Rename their residuals apart, reconcile every shared assumption,
and impose the arrow equation in a single unification problem. Unknown zero is
reserved for the result. No solution from one child is needed to start the other.

## Main results

* `Answer.apply_iff` characterizes the joint instances of the resulting answer.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

namespace Answer

variable {Base : Type u} {X : Type v}

private def left (i : ℕ) : Mono Base ℕ := unknown (Equiv.natSumNatEquivNat (.inl i) + 1)

private def right (i : ℕ) : Mono Base ℕ := unknown (Equiv.natSumNatEquivNat (.inr i) + 1)

-- A shared unknown needs one agreement equation, regardless of how often it occurs.
private def equations (Γ : List (Scheme Base ℕ)) (f x : Answer Base) :=
  let shared := Std.HashSet.ofList (envVars Γ)
  (f.type.subst left, Ty.arrow (x.type.subst right) (unknown 0)) ::
    shared.toList.map fun i => ((f.refineEnv i).subst left, (x.refineEnv i).subst right)

private def project (ρ : ℕ → Mono Base X) (side : ℕ → Mono Base ℕ) (i : ℕ) :=
  (side i).subst ρ

private theorem equations_iff {Γ : List (Scheme Base ℕ)} {f x : Answer Base}
    {ρ : ℕ → Mono Base X} :
    Unifies ρ (equations Γ f x) ↔
      f.type.subst (project ρ left) = .arrow (x.type.subst (project ρ right)) (ρ 0) ∧
      (f.context Γ).map (Scheme.subst (project ρ left)) =
        (x.context Γ).map (Scheme.subst (project ρ right)) := by
  simp only [Unifies, equations, List.forall_mem_cons, List.forall_mem_map, Std.HashSet.mem_toList,
    Std.HashSet.mem_ofList, List.contains_iff_mem, context, List.map_map, Function.comp_def,
    Scheme.subst_subst, map_subst_eq_iff, Ty.subst_subst]
  have eq (a b : Mono Base ℕ) :
      (Ty.arrow a b).subst ρ = .arrow (a.subst ρ) (b.subst ρ) := rfl
  rw [eq, Ty.subst_subst]
  rfl

private theorem combine (σ τ : ℕ → Mono Base X) (t : Mono Base X) :
    ∃ ρ : ℕ → Mono Base X, project ρ left = σ ∧ project ρ right = τ ∧ ρ 0 = t := by
  let ρ : ℕ → Mono Base X
    | 0 => t
    | i+1 => Sum.elim σ τ (Equiv.natSumNatEquivNat.symm i)
  refine ⟨ρ, ?_, ?_, rfl⟩
  · funext i
    exact congrArg (Sum.elim σ τ) (Equiv.symm_apply_apply _ (.inl i))
  · funext i
    exact congrArg (Sum.elim σ τ) (Equiv.symm_apply_apply _ (.inr i))

variable [DecidableEq Base]

/-- Unify the function and argument answers, sharing the input environment. -/
def apply (Γ : List (Scheme Base ℕ)) (f x : Answer Base) : Option (Answer Base) :=
  (unify (equations Γ f x)).map fun μ =>
    ⟨fun i => ((f.refineEnv i).subst left).subst μ, μ 0⟩

private theorem apply_solution_iff {Γ : List (Scheme Base ℕ)} {f x : Answer Base}
    {Δ : List (Scheme Base X)} {t : Mono Base X} :
    (∃ r, apply Γ f x = some r ∧ r.Realizes Γ Δ t) ↔
      ∃ ρ : ℕ → Mono Base X, Unifies ρ (equations Γ f x) ∧
        (f.context Γ).map (Scheme.subst (project ρ left)) = Δ ∧ ρ 0 = t := by
  constructor
  · rintro ⟨r, h, τ, e, rfl⟩
    obtain ⟨μ, hμ, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_, unify_sound hμ τ, ?_, rfl⟩
    simpa only [context, List.map_map, Function.comp_def, Scheme.subst_subst,
      Ty.subst_subst] using! e
  · rintro ⟨ρ, sol, rfl, rfl⟩
    obtain ⟨μ, hμ, absorbs⟩ := unify_complete sol
    refine ⟨_, Option.map_eq_some_iff.mpr ⟨μ, hμ, rfl⟩, ρ, ?_, absorbs 0⟩
    simp only [context, List.map_map, Function.comp_def, Scheme.subst_subst,
      Ty.subst_subst, absorbs]
    rfl

theorem apply_iff {Γ : List (Scheme Base ℕ)} {f x : Answer Base}
    {Δ : List (Scheme Base X)} {t : Mono Base X} :
    (∃ r, apply Γ f x = some r ∧ r.Realizes Γ Δ t) ↔
      ∃ a, f.Realizes Γ Δ (.arrow a t) ∧ x.Realizes Γ Δ a := by
  rw [apply_solution_iff]
  constructor
  · rintro ⟨ρ, sol, e, rfl⟩
    obtain ⟨arrow, agree⟩ := equations_iff.mp sol
    exact ⟨_, ⟨_, e, arrow⟩, _, agree.symm.trans e, rfl⟩
  · rintro ⟨a, ⟨σ, h, arrow⟩, τ, h', rfl⟩
    obtain ⟨ρ, l, r, rfl⟩ := combine σ τ t
    refine ⟨ρ, equations_iff.mpr ?_, l.symm ▸ h, rfl⟩
    rw [l, r, h, h']
    exact ⟨arrow, rfl⟩

end Answer

end Cslib.LambdaCalculus.HindleyMilner
