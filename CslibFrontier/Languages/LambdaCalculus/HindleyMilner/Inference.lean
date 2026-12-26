/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Typing
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Application

/-!
# Principal inference for Hindley–Milner

Applications combine independently inferred children. A let first infers its
definition, closes the result over the solved environment, and infers the body with
that scheme. This order is used even if the bound variable never occurs.

This is an independent formulation of rank-one inference, motivated by
[DamasMilner1982], §§5–7. We combine instantiation with lookup and check
generalization at each let. Both children of an application start under the
original environment, which differs from the order in Algorithm W.

## Main results

* `infer_iff` gives all typings at once, including refinements of open assumptions.
* `infer_sound` gives a derivation for the returned types themselves.
* `infer_scheme_iff` characterizes every admissible result scheme.
* `inferClosed_iff` specializes the result to closed schemes.
* `infer_isSome_iff` characterizes acceptance, hence also rejection.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

variable {Base : Type u} {X : Type v} {Γ : List (Scheme Base ℕ)} {Δ : List (Scheme Base X)}
  {e : Expr} {a : Mono Base X}

private theorem EnvInstance.extend (h : EnvInstance Γ Δ) (a : Mono Base X) :
    EnvInstance (Answer.extend Γ) (Scheme.mono a :: Δ) := by
  obtain ⟨σ, rfl⟩ := h
  let ρ : ℕ → Mono Base X
    | 0 => a
    | i+1 => σ i
  refine ⟨ρ, ?_⟩
  simp only [Answer.extend, List.map_cons, Scheme.subst_mono, List.map_map,
    Function.comp_def, Scheme.subst_subst]
  rfl

private theorem EnvInstance.lift (h : EnvInstance Γ Δ) :
    EnvInstance Γ (Δ.map (Scheme.subst free)) := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨fun i => (σ i).subst free, ?_⟩
  simp only [List.map_map, Function.comp_def, Scheme.subst_subst]

variable [DecidableEq Base]

/-- Infer the constraints on the input environment and the type of the root
simultaneously. Failure also covers a free index missing from the input. -/
@[expose] def infer (Γ : List (Scheme Base ℕ)) : Expr → Option (Answer Base)
  | .var i => Γ[i]?.map Answer.fresh
  | .lam b => (infer (Answer.extend Γ) b).map Answer.abstract
  | .app f x => do
    let rf ← infer Γ f
    let rx ← infer Γ x
    Answer.apply Γ rf rx
  | .letE d b => do
    let r ← infer Γ d
    let rb ← infer (r.bindEnv Γ) b
    return r.bind rb

/-- Joint principality. One assignment must recover both the target context
and root type. The target may use a different type of residual unknowns. -/
theorem infer_iff :
    (∃ r, infer Γ e = some r ∧ r.Realizes Γ Δ a) ↔ EnvInstance Γ Δ ∧ Typing Δ e a := by
  induction e generalizing Γ X with
  | var i =>
    constructor
    · rintro ⟨r, h, hr⟩
      obtain ⟨s, get, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨σ, rfl, inst⟩ := Answer.fresh_iff.mp hr
      exact ⟨⟨σ, rfl⟩, .var (by simp [get]) inst⟩
    · rintro ⟨⟨σ, rfl⟩, h⟩
      cases h with
      | var get inst =>
        rw [List.getElem?_map] at get
        obtain ⟨s, eq, rfl⟩ := Option.map_eq_some_iff.mp get
        exact ⟨_, Option.map_eq_some_iff.mpr ⟨s, eq, rfl⟩, Answer.fresh_iff.mpr ⟨σ, rfl, inst⟩⟩
  | lam b ih =>
    constructor
    · rintro ⟨r, h, hr⟩
      refine ⟨hr.envInstance, ?_⟩
      obtain ⟨r, eq, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a, b, rfl, hb⟩ := Answer.abstract_iff.mp hr
      exact .lam (ih.mp ⟨r, eq, hb⟩).2
    · rintro ⟨env, ht⟩
      cases ht with
      | lam hb =>
        obtain ⟨r, eq, hr⟩ := ih.mpr ⟨env.extend _, hb⟩
        exact ⟨_, Option.map_eq_some_iff.mpr ⟨r, eq, rfl⟩,
          Answer.abstract_iff.mpr ⟨_, _, rfl, hr⟩⟩
  | app f x fn arg =>
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r, ⟨rf, hf, rx, hx, eq⟩, hr⟩
      obtain ⟨_, h, h'⟩ := Answer.apply_iff.mp ⟨_, eq, hr⟩
      exact ⟨hr.envInstance, .app (fn.mp ⟨rf, hf, h⟩).2 (arg.mp ⟨rx, hx, h'⟩).2⟩
    · rintro ⟨env, ht⟩
      cases ht with
      | app h k =>
        obtain ⟨rf, hf, hf'⟩ := fn.mpr ⟨env, h⟩
        obtain ⟨rx, hx, hx'⟩ := arg.mpr ⟨env, k⟩
        obtain ⟨r, eq, hr⟩ := Answer.apply_iff.mpr ⟨_, hf', hx'⟩
        exact ⟨r, ⟨rf, hf, rx, hx, eq⟩, hr⟩
  | letE d b value body =>
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq]
    constructor
    · rintro ⟨_, ⟨r, hd, rb, hb, rfl⟩, hr⟩
      obtain ⟨s, hs⟩ := Answer.bind_iff.mp hr
      exact ⟨hr.envInstance, .letE (s := s)
        (value.mp ⟨r, hd, Answer.definition hs.envInstance⟩).2 (body.mp ⟨rb, hb, hs⟩).2⟩
    · rintro ⟨env, ht⟩
      cases ht with
      | letE h k =>
        obtain ⟨r, hd, hr⟩ := value.mpr ⟨env.lift, h⟩
        obtain ⟨t, he, rel⟩ := Answer.generalizes hr a
        obtain ⟨rb, hb, hs⟩ := body.mpr ⟨he, k.strengthen rel⟩
        exact ⟨_, ⟨r, hd, rb, hb, rfl⟩, Answer.bind_iff.mpr ⟨t, hs⟩⟩

theorem infer_sound {r : Answer Base} (h : infer Γ e = some r) :
    Typing (r.context Γ) e r.type := by
  exact (infer_iff.mp ⟨r, h, unknown, Scheme.map_subst_id _, Ty.subst_id _⟩).2

/-- After choosing any instance of the solved environment, precisely the schemes
below the inferred one can be used for a binding of this term. -/
theorem infer_scheme_iff {r : Answer Base} (h : infer Γ e = some r)
    (σ : ℕ → Mono Base X) {s : Scheme Base X} :
    ((r.scheme Γ).subst σ).MoreGeneral s ↔
      Typing (((r.context Γ).map (Scheme.subst σ)).map (Scheme.subst free)) e s.body := by
  have env : EnvInstance Γ ((r.context Γ).map (Scheme.subst σ)) :=
    Answer.Realizes.envInstance (r := r) (a := r.type.subst σ) ⟨σ, rfl, rfl⟩
  rw [Answer.scheme, generalize_moreGeneral_iff]
  constructor
  · exact fun hr => (infer_iff.mp ⟨r, h, hr⟩).2
  · intro typed
    obtain ⟨r', h', hr⟩ := infer_iff.mpr ⟨env.lift, typed⟩
    obtain rfl := Option.some.inj (h'.symm.trans h)
    exact hr

/-- Infer a closed scheme with no free variable names. In the empty environment
every residual is eligible, even when the language has no fixed atoms. -/
@[expose] def inferClosed (Base : Type u) [DecidableEq Base] (e : Expr) :
    Option (Scheme Base Empty) :=
  (infer (Base := Base) [] e).map fun r => ⟨r.type.subst fun i => unknown (.inr i)⟩

/-- The result contains exactly the admissible schemes of a closed term. There
is no need to pick an inhabitant of the type of ground monotypes. -/
theorem inferClosed_iff {s : Scheme Base Empty} :
    (∃ p, inferClosed Base e = some p ∧ p.MoreGeneral s) ↔ Typing [] e s.body := by
  have h := infer_iff (Γ := ([] : List (Scheme Base ℕ))) (Δ := []) (e := e) (a := s.body)
  have hi : EnvInstance (Base := Base) [] ([] : List (Scheme Base (Empty ⊕ ℕ))) :=
    ⟨fun _ => unknown (.inr 0), rfl⟩
  simp only [hi, true_and] at h
  rw [← h]
  unfold inferClosed
  cases infer (Base := Base) [] e with
  | none => simp
  | some r =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left',
      Scheme.MoreGeneral, Ty.subst_subst, Answer.Realizes, Answer.context, List.map_nil, true_and]
    rfl

theorem infer_isSome_iff :
    (infer Γ e).isSome ↔
      ∃ (σ : ℕ → Mono Base ℕ) (t : Mono Base ℕ), Typing (Γ.map (Scheme.subst σ)) e t := by
  constructor
  · intro h
    obtain ⟨r, eq⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, _, infer_sound eq⟩
  · rintro ⟨σ, t, h⟩
    obtain ⟨r, eq, _⟩ := infer_iff.mpr ⟨⟨σ, rfl⟩, h⟩
    exact Option.isSome_iff_exists.mpr ⟨r, eq⟩

end Cslib.LambdaCalculus.HindleyMilner
