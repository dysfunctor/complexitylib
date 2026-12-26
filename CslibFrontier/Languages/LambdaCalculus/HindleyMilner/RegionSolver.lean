/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Instances
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Inference

/-!
# Solving a single region

Turn the reference occurrences into independent inputs of an open monomorphic
problem. Only the root type is needed by later regions. Here we implement the
solver interface with executable unification. A graph solver can supply the
same interface without choosing the same residual names.

## Main results

* `Region.Solver` specifies exactly which types a solver result admits.
* `Region.solve_iff` verifies the executable implementation.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

namespace Region

universe u v

variable {Base : Type u} {X : Type v} {db : Results Base} {k : ℕ} {r : Region}
  {Δ : List (Mono Base X)} {a : Mono Base X}

/-- The machine may represent the optional solution by a shared graph.
The interface describes its mathematical interpretation at all result types. -/
@[expose] def Solver (solve : Results Base → Region → Option (Mono Base ℕ))
    (X : Type v) : Prop :=
  ∀ {db : Results Base} {k : ℕ} {r : Region}, r.Scoped 0 k →
    ∀ a : Mono Base X, Instance (solve db r) a ↔ Types db [] r a

private def embed : Term Empty → Expr
  | .fvar x => nomatch x
  | .bvar i => .var i
  | .abs b => .lam (embed b)
  | .app f x => .app (embed f) (embed x)

private theorem embed_iff {t : Term Empty} :
    Typing (Δ.map Scheme.mono) (embed t) a ↔ HasAssignment [] Δ t a := by
  induction t generalizing Δ a with
  | fvar x => nomatch x
  | bvar i =>
    rw [embed, hasAssignment_bvar]
    constructor
    · intro typed
      cases typed with
      | var get inst =>
        rw [List.getElem?_map] at get
        obtain ⟨_, eq, rfl⟩ := Option.map_eq_some_iff.mp get
        rwa [← Scheme.mono_isInstance_iff.mp inst]
    · intro get
      exact .var (by rw [List.getElem?_map, get]; rfl) (Scheme.mono_isInstance_iff.mpr rfl)
  | abs b ih =>
    rw [embed, hasAssignment_abs]
    constructor
    · intro typed
      cases typed with
      | lam h => exact ⟨_, _, rfl, (ih (Δ := _ :: Δ)).mp h⟩
    · rintro ⟨_, _, rfl, h⟩
      exact .lam ((ih (Δ := _ :: Δ)).mpr h)
  | app f x fn arg =>
    rw [embed, hasAssignment_app]
    constructor
    · intro typed
      cases typed with
      | app hf hx => exact ⟨_, fn.mp hf, arg.mp hx⟩
    · rintro ⟨_, hf, hx⟩
      exact .app (fn.mpr hf) (arg.mpr hx)

variable [DecidableEq Base]

-- Keep specialization of the public solver from exporting its private inference dependency.
@[nospecialize]
private def solveTerm (stack : List (Mono Base ℕ)) (t : Term Empty) : Option (Mono Base ℕ) :=
  (infer (stack.map Scheme.mono) (embed t)).map Answer.type

private theorem solveTerm_iff {stack : List (Mono Base ℕ)} {t : Term Empty} :
    Instance (solveTerm stack t) a ↔
      ∃ Δ, StackInstance stack Δ ∧ HasAssignment [] Δ t a := by
  constructor
  · rintro ⟨_, eq, σ, rfl⟩
    obtain ⟨res, ok, rfl⟩ := Option.map_eq_some_iff.mp eq
    let δ i := (res.refineEnv i).subst σ
    refine ⟨_, ⟨δ, rfl⟩, embed_iff.mp (infer_iff.mp ⟨res, ok, σ, ?_, rfl⟩).2⟩
    simp only [Answer.context, List.map_map, Function.comp_def, Scheme.subst_mono,
      Ty.subst_subst]
    rfl
  · rintro ⟨_, ⟨δ, rfl⟩, valid⟩
    have env : EnvInstance (stack.map Scheme.mono)
        ((stack.map (Ty.subst δ)).map Scheme.mono) := by
      exact ⟨δ, by simp only [List.map_map, Function.comp_def, Scheme.subst_mono]⟩
    obtain ⟨res, ok, σ, _, eq⟩ := infer_iff.mpr ⟨env, embed_iff.mpr valid⟩
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨res, ok, rfl⟩, σ, eq⟩

/-- Solve the let-free problem with the executable first-order unifier. -/
def solve (db : Results Base) (r : Region) : Option (Mono Base ℕ) := do
  let stack ← inputs db r.reads
  solveTerm stack (term 0 0 r)

theorem solve_iff (X : Type v) : Solver (solve (Base := Base)) X := by
  intro db k r scopeOK a
  rw [types_iff_assignment scopeOK, solve]
  cases inputs db r.reads with
  | none => simp [Instance]
  | some stack => simp [solveTerm_iff]

end Region

end Cslib.LambdaCalculus.HindleyMilner
