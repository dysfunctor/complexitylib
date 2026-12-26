/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Constraints

/-!
# Rank-one type schemes

Free unknowns describe the shared part of a typing. Quantified variables are local
to a single scheme. Their names are natural numbers in a separate summand, so a
substitution for a free unknown never captures one of them.

## Main results

* `Scheme.subst_eq_iff` tests agreement of substitutions on just the free variables.
* `Scheme.MoreGeneral.instance_of` specializes a comparison of whole schemes to
  a comparison of their monotype instances.
* `generalize_moreGeneral_iff` characterizes the schemes obtainable while
  preserving a given instance of the environment.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v w z

/-- Monotypes have fixed atoms and substitutable unknowns. -/
abbrev Mono (Base : Type u) (X : Type v) := Ty (Base ⊕ X)

/-- A rank-one scheme. Right-hand variables in the body are implicitly quantified.
The same number may be used in unrelated schemes. -/
structure Scheme (Base : Type u) (X : Type v) where
  /-- A type with free unknowns from `X` and local parameters from `ℕ`. -/
  body : Mono Base (X ⊕ ℕ)

variable {Base : Type u} {X : Type v} {Y : Type w} {Z : Type z}

/-- A type variable distinct from all fixed atoms. -/
@[expose] def unknown (x : X) : Mono Base X := .base (.inr x)

/-- Embed a free variable under a scheme binder. -/
@[expose] def free (x : X) : Mono Base (X ⊕ ℕ) := unknown (.inl x)

theorem subst_free_injective :
    Function.Injective (Ty.subst (free (Base := Base) (X := X))) := by
  intro a b eq
  let f : X ⊕ ℕ → Mono Base X := Sum.elim unknown fun _ => a
  have back (t : Mono Base X) : (t.subst free).subst f = t := by
    rw [Ty.subst_subst]
    exact Ty.subst_id t
  exact (back a).symm.trans ((congrArg (Ty.subst f) eq).trans (back b))

namespace Scheme

/-- An occurrence of a monomorphic variable must preserve the entire type. -/
@[expose] def mono (a : Mono Base X) : Scheme Base X := ⟨a.subst free⟩

/-- Substitute in the shared part of a scheme, leaving its parameters alone. -/
@[expose] def lift (σ : X → Mono Base Y) : X ⊕ ℕ → Mono Base (Y ⊕ ℕ) :=
  Sum.elim (fun x => (σ x).subst free) (fun i => unknown (.inr i))

/-- Change the free unknowns of a scheme. -/
@[expose] def subst (σ : X → Mono Base Y) (s : Scheme Base X) : Scheme Base Y :=
  ⟨s.body.subst (lift σ)⟩

/-- The free variables of this scheme in left-to-right order, with repetitions. -/
@[expose] def freeVars (s : Scheme Base X) : List X :=
  s.body.unknowns.filterMap Sum.getLeft?

/-- Choose one monotype for each quantified parameter, consistently within this use. -/
@[expose] def IsInstance (s : Scheme Base X) (a : Mono Base X) : Prop :=
  ∃ θ : ℕ → Mono Base X, s.body.subst (Sum.elim unknown θ) = a

/-- The parameters of `s` can be instantiated by types mentioning the parameters of `t`. -/
@[expose] def MoreGeneral (s t : Scheme Base X) : Prop :=
  ∃ θ : ℕ → Mono Base (X ⊕ ℕ), s.body.subst (Sum.elim free θ) = t.body

/-- Instantiating after substitution amounts to substituting for the free and
quantified variables simultaneously. -/
theorem subst_isInstance_iff {s : Scheme Base X} {σ : X → Mono Base Y} {t : Mono Base Y} :
    (s.subst σ).IsInstance t ↔ ∃ θ, s.body.subst (Sum.elim σ θ) = t := by
  have eq (θ : ℕ → Mono Base Y) :
      (s.subst σ).body.subst (Sum.elim unknown θ) = s.body.subst (Sum.elim σ θ) := by
    simp only [subst, Ty.subst_subst]
    congr 1
    funext x
    cases x with
    | inr => rfl
    | inl x =>
      change ((σ x).subst free).subst _ = σ x
      rw [Ty.subst_subst]
      exact Ty.subst_id _
  simp only [IsInstance, eq]

variable (σ : X → Mono Base Y) (τ : Y → Mono Base Z) (s : Scheme Base X)

@[simp] theorem subst_mono (a : Mono Base X) :
    (mono a).subst σ = mono (a.subst σ) := by
  simp only [mono, subst, Ty.subst_subst]
  rfl

@[simp] theorem subst_id : s.subst unknown = s := by
  have h : lift (unknown (Base := Base) (X := X)) = unknown := by
    funext x
    cases x <;> rfl
  simp only [subst, h]
  exact congrArg Scheme.mk (Ty.subst_id _)

theorem map_subst_id (Γ : List (Scheme Base X)) : Γ.map (Scheme.subst unknown) = Γ :=
  (List.map_congr_left (fun s _ => s.subst_id)).trans (List.map_id _)

theorem subst_subst : (s.subst σ).subst τ = s.subst (fun x => (σ x).subst τ) := by
  simp only [subst, Ty.subst_subst]
  congr 2
  funext x
  cases x with
  | inr => rfl
  | inl x =>
    change ((σ x).subst free).subst (lift τ) = ((σ x).subst τ).subst free
    rw [Ty.subst_subst, Ty.subst_subst]
    rfl

theorem subst_eq_iff {ρ : X → Mono Base Y} :
    s.subst σ = s.subst ρ ↔ ∀ x ∈ s.freeVars, σ x = ρ x := by
  simp only [subst, Scheme.mk.injEq, Ty.subst_eq_iff, freeVars, List.mem_filterMap,
    Sum.getLeft?_eq_some_iff, exists_eq_right]
  constructor
  · exact fun h x hx => subst_free_injective (h (.inl x) hx)
  · rintro h (x | i) hx
    · exact congrArg (Ty.subst free) (h x hx)
    · rfl

@[simp] theorem mono_isInstance_iff {a b : Mono Base X} :
    (mono a).IsInstance b ↔ a = b := by
  constructor
  · rintro ⟨θ, eq⟩
    change (a.subst free).subst (Sum.elim unknown θ) = b at eq
    rw [Ty.subst_subst] at eq
    exact (Ty.subst_id a).symm.trans eq
  · rintro rfl
    refine ⟨fun _ => a, ?_⟩
    simp only [mono, Ty.subst_subst]
    exact Ty.subst_id a

namespace MoreGeneral

variable {s t : Scheme Base X}

@[refl] theorem refl (s : Scheme Base X) : s.MoreGeneral s :=
  ⟨fun i => unknown (.inr i), by
    have eq : (Sum.elim free fun i => unknown (.inr i)) =
        unknown (Base := Base) (X := X ⊕ ℕ) := by
      funext x
      cases x <;> rfl
    rw [eq]
    exact Ty.subst_id s.body⟩

theorem instance_of (h : s.MoreGeneral t) {a : Mono Base X} (ha : t.IsInstance a) :
    s.IsInstance a := by
  obtain ⟨θ, eq⟩ := h
  obtain ⟨δ, rfl⟩ := ha
  refine ⟨fun i => (θ i).subst (Sum.elim unknown δ), ?_⟩
  rw [← eq, Ty.subst_subst]
  congr 1
  funext x
  cases x <;> rfl

theorem subst (h : s.MoreGeneral t) (σ : X → Mono Base Y) :
    (s.subst σ).MoreGeneral (t.subst σ) := by
  obtain ⟨θ, eq⟩ := h
  refine ⟨fun i => (θ i).subst (lift σ), ?_⟩
  simp only [Scheme.subst, ← eq, Ty.subst_subst]
  congr 1
  funext x
  cases x with
  | inr => rfl
  | inl x =>
    change ((σ x).subst free).subst _ = (σ x).subst free
    rw [Ty.subst_subst]
    rfl

end MoreGeneral

end Scheme

/-- Free variables of the entire environment. Repetitions are harmless. -/
@[expose] def envVars (Γ : List (Scheme Base X)) : List X :=
  Γ.flatMap Scheme.freeVars

theorem map_subst_eq_iff {Γ : List (Scheme Base X)} {σ τ : X → Mono Base Y} :
    Γ.map (Scheme.subst σ) = Γ.map (Scheme.subst τ) ↔ ∀ i ∈ envVars Γ, σ i = τ i := by
  simp only [List.map_inj_left, Scheme.subst_eq_iff, envVars, List.mem_flatMap]
  exact ⟨fun h i ⟨s, hs, hi⟩ => h s hs i hi, fun h s hs i hi => h i ⟨s, hs, hi⟩⟩

/-- Close over exactly the unknowns of the inferred type absent from the environment. -/
@[expose] def generalize (Γ : List (Scheme Base ℕ)) (a : Mono Base ℕ) : Scheme Base ℕ :=
  let shared := envVars Γ
  ⟨a.subst fun i => if i ∈ shared then free i else unknown (.inr i)⟩

/-- Generalizing and then instantiating the new parameters is equivalent to
specializing the original type by a substitution that agrees on every shared unknown. -/
theorem generalize_moreGeneral_iff {Γ : List (Scheme Base ℕ)} {a : Mono Base ℕ}
    {σ : ℕ → Mono Base X} {s : Scheme Base X} :
    ((generalize Γ a).subst σ).MoreGeneral s ↔
      ∃ δ : ℕ → Mono Base (X ⊕ ℕ),
        Γ.map (Scheme.subst δ) = (Γ.map (Scheme.subst σ)).map (Scheme.subst free) ∧
        a.subst δ = s.body := by
  simp only [List.map_map, Function.comp_def, Scheme.subst_subst, map_subst_eq_iff]
  have compose (θ : ℕ → Mono Base (X ⊕ ℕ)) :
      ((generalize Γ a).subst σ).body.subst (Sum.elim free θ) =
        a.subst (fun i => if i ∈ envVars Γ then (σ i).subst free else θ i) := by
    simp only [generalize, Scheme.subst, Ty.subst_subst]
    congr 1
    funext i
    split
    · change ((σ i).subst free).subst _ = _
      rw [Ty.subst_subst]
      rfl
    · rfl
  constructor
  · rintro ⟨θ, h⟩
    rw [compose] at h
    exact ⟨_, fun i hi => ite_eq_left hi, h⟩
  · rintro ⟨δ, agree, h⟩
    refine ⟨δ, ?_⟩
    rw [compose, ← h]
    congr 1
    funext i
    split
    · exact (agree i (by assumption)).symm
    · rfl

end Cslib.LambdaCalculus.HindleyMilner
