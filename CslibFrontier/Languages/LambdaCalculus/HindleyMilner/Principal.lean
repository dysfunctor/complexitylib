/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Typing
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Inference

/-!
# Principal schemes in a fixed environment

The open inference theorem permits specializing a schematic environment. A client
can also prescribe it exactly. First number its finitely many unknowns and then
specialize the inferred answer back to that instance.

## Main results

* `Typing.principal_subst` shows principality under arbitrary later substitutions.
* `Typing.principal` supplies one admissible scheme whose instances are precisely
  all types of the term in the prescribed environment.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

variable {Base : Type u} {X : Type v} {Γ : List (Scheme Base X)}
  {e : Expr} {a : Mono Base X}

private theorem number_env (Γ : List (Scheme Base X)) (a : Mono Base X) :
    ∃ Δ : List (Scheme Base ℕ), EnvInstance Δ Γ := by
  obtain ⟨enc, dec, back⟩ := Ty.number_unknowns (envVars Γ) a
  refine ⟨Γ.map (Scheme.subst enc), dec, ?_⟩
  simp only [List.map_map, Function.comp_def, Scheme.subst_subst]
  exact (map_subst_eq_iff.mpr back).trans (Scheme.map_subst_id Γ)

/-- A generic derivation of a scheme can be specialized to any one of its
instances, including ones sharing unknowns with the environment. -/
theorem Typing.specialize {s : Scheme Base X}
    (h : Typing (Γ.map (Scheme.subst free)) e s.body)
    (inst : s.IsInstance a) : Typing Γ e a := by
  obtain ⟨θ, rfl⟩ := inst
  have typed := h.subst (Sum.elim unknown θ)
  have drop : (fun x : X => (free (Base := Base) x).subst
      (Sum.elim unknown θ)) = unknown := rfl
  simp only [List.map_map, Function.comp_def, Scheme.subst_subst, drop, Scheme.subst_id] at typed
  rw [show Γ.map (fun x => x) = Γ from List.map_id Γ] at typed
  exact typed

/-- A scheme is principal under every specialization of the free variables.
This form lets the caller introduce local type parameters at a nested let. -/
@[expose] def Scheme.Principal (s : Scheme Base X) (Γ : List (Scheme Base X))
    (e : Expr) : Prop :=
  ∀ {Y : Type v} (σ : X → Mono Base Y) (t : Scheme Base Y),
    (s.subst σ).MoreGeneral t ↔ Typing ((Γ.map (Scheme.subst σ)).map (Scheme.subst free)) e t.body

namespace Scheme.Principal

variable {s : Scheme Base X}

theorem subst (h : s.Principal Γ e) {Y : Type v} (σ : X → Mono Base Y) :
    (s.subst σ).Principal (Γ.map (Scheme.subst σ)) e := by
  intro Z ρ t
  rw [Scheme.subst_subst, h, List.map_map (g := Scheme.subst ρ)]
  simp only [Function.comp_def, Scheme.subst_subst]

theorem scheme_iff (h : s.Principal Γ e) (t : Scheme Base X) :
    s.MoreGeneral t ↔ Typing (Γ.map (Scheme.subst free)) e t.body := by
  simpa only [Scheme.subst_id, Scheme.map_subst_id] using! h unknown t

theorem instance_iff (h : s.Principal Γ e) (b : Mono Base X) :
    s.IsInstance b ↔ Typing Γ e b :=
  ⟨((h.scheme_iff s).mp (.refl _)).specialize, fun ht =>
    ((h.scheme_iff (Scheme.mono b)).mpr (ht.subst free)).instance_of
      (Scheme.mono_isInstance_iff.mpr rfl)⟩

end Scheme.Principal

/-- The assignment of the free unknowns may be chosen after inference.
The same scheme stays principal under every further substitution. -/
theorem Typing.principal_subst (h : Typing Γ e a) :
    ∃ s : Scheme Base X, s.Principal Γ e := by
  classical
  obtain ⟨Δ, env⟩ := number_env Γ a
  obtain ⟨r, eq, ρ, rfl, _⟩ := infer_iff.mpr ⟨env, h⟩
  refine ⟨(r.scheme Δ).subst ρ, fun {_} σ t => ?_⟩
  rw [Scheme.subst_subst, infer_scheme_iff eq, List.map_map (g := Scheme.subst σ)]
  simp only [Function.comp_def, Scheme.subst_subst]

/-- In a fixed environment there is a most general scheme. It covers all
admissible schemes as well as all derivable monotypes. -/
theorem Typing.principal (h : Typing Γ e a) :
    ∃ s : Scheme Base X, Typing (Γ.map (Scheme.subst free)) e s.body ∧
      (∀ t : Scheme Base X, Typing (Γ.map (Scheme.subst free)) e t.body → s.MoreGeneral t) ∧
      ∀ b, s.IsInstance b ↔ Typing Γ e b := by
  obtain ⟨s, best⟩ := h.principal_subst
  exact ⟨s, (best.scheme_iff _).mp (.refl _), fun _ => (best.scheme_iff _).mpr,
    best.instance_iff⟩

/-- To discharge a let by a test on individual uses, it suffices to agree with
the body under a scheme representing all possible types of the definition.
The independent check of the definition is essential even for a constant body. -/
theorem Typing.let_iff {d b : Expr} {P : Mono Base X → Prop}
    (body : ∀ s : Scheme Base X, (∀ t, s.IsInstance t ↔ Typing Γ d t) →
      ∀ z, P z ↔ Typing (s :: Γ) b a) :
    (∃ z, P z ∧ Typing Γ d z) ↔ Typing Γ (.letE d b) a := by
  constructor
  · rintro ⟨z, hb, hd⟩
    obtain ⟨s, defn, _, inst⟩ := hd.principal
    exact .letE defn ((body s inst z).mp hb)
  · intro typed
    cases typed with
    | @letE _ _ r _ _ _ defn rest =>
      let z := r.body.subst (Sum.elim unknown fun _ => a)
      have hd : Typing Γ d z := defn.specialize (s := r) ⟨fun _ => a, rfl⟩
      obtain ⟨s, _, max, inst⟩ := hd.principal
      exact ⟨z, (body s inst z).mpr (rest.strengthen (max r defn)), hd⟩

end Cslib.LambdaCalculus.HindleyMilner
