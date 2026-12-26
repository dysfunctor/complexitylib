/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Scheme
import Mathlib.Logic.Equiv.Nat

/-!
# Hindley–Milner typing

Terms have de Bruijn indices. In `letE e b`, only `b` sees the new variable.
The let rule checks a proposed scheme by typing its definition with distinct new
type variables. These variables cannot occur free in the surrounding environment.
The rule permits arbitrary right-hand sides, even a let inside another definition.

## Main results

* `Typing.subst` preserves derivations when all free unknowns are specialized.
* `Typing.moreGeneral` allows strengthening the available schemes.
* `Typing.let_iff_generalize` recovers the usual let rule on numbered unknowns.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v w

/-- Untyped syntax for nonrecursive rank-one let polymorphism. -/
inductive Expr
  /-- Index zero names the innermost binder. -/
  | var (index : ℕ)
  /-- A single monomorphic parameter. -/
  | lam (body : Expr)
  /-- Function application. -/
  | app (fn arg : Expr)
  /-- A polymorphic binding, with scope restricted to the body. -/
  | letE (value body : Expr)

/-- Number of occurrences, counting a let once and including its definition. -/
@[expose] def Expr.nodes : Expr → ℕ
  | .var _ => 1
  | .lam b => b.nodes + 1
  | .app f x => f.nodes + x.nodes + 1
  | .letE d b => d.nodes + b.nodes + 1

/-- Each de Bruijn index must find an enclosing binder or input entry. -/
@[expose] def Expr.Scoped (n : ℕ) : Expr → Prop
  | .var i => i < n
  | .lam b => b.Scoped (n + 1)
  | .app f x => f.Scoped n ∧ x.Scoped n
  | .letE d b => d.Scoped n ∧ b.Scoped (n + 1)

variable {Base : Type u} {X : Type v} {Y : Type w}

/-- Every lookup of a let-bound variable can choose its own instance. In the
definition of a let, the right summand is reserved for arbitrary parameters of the
proposed scheme. Free unknowns in the outer environment stay in the left summand. -/
inductive Typing {Base : Type u} :
    {X : Type v} → List (Scheme Base X) → Expr → Mono Base X → Prop where
  /-- Take an instance of the scheme found at the given index. -/
  | var {X : Type v} {Γ : List (Scheme Base X)} {i s a} :
      Γ[i]? = some s → s.IsInstance a → Typing Γ (.var i) a
  /-- Every occurrence of a parameter has the same type. -/
  | lam {X : Type v} {Γ : List (Scheme Base X)} {a b t} :
      Typing (Scheme.mono a :: Γ) t b → Typing Γ (.lam t) (.arrow a b)
  /-- The argument has the domain type of the function. -/
  | app {X : Type v} {Γ : List (Scheme Base X)} {a b t u} :
      Typing Γ t (.arrow a b) → Typing Γ u a → Typing Γ (.app t u) b
  /-- Check the definition under fresh type parameters and make its scheme
  available in the body. The definition must type even if the body ignores it. -/
  | letE {X : Type v} {Γ : List (Scheme Base X)} {s : Scheme Base X} {t u a} :
      Typing (Γ.map (Scheme.subst free)) t s.body →
      Typing (s :: Γ) u a → Typing Γ (.letE t u) a

theorem Typing.scoped {Γ : List (Scheme Base X)} {t : Expr} {a : Mono Base X}
    (h : Typing Γ t a) : t.Scoped Γ.length := by
  induction h with
  | var get => exact (List.getElem?_eq_some_iff.mp get).choose
  | lam _ ih => exact ih
  | app _ _ f x => exact ⟨f, x⟩
  | letE _ _ hd hb => exact ⟨by simpa using hd, hb⟩

namespace Typing

variable {Γ Δ : List (Scheme Base X)} {t : Expr} {a : Mono Base X}

theorem var_iff_of_get {i : ℕ} {s : Scheme Base X} (get : Γ[i]? = some s) :
    Typing Γ (.var i) a ↔ s.IsInstance a := by
  refine ⟨?_, .var get⟩
  intro typed
  cases typed with
  | var found inst =>
    obtain rfl := Option.some.inj (found.symm.trans get)
    exact inst

/-- Substitution is simultaneous across the whole environment and result. -/
theorem subst (h : Typing Γ t a) (σ : X → Mono Base Y) :
    Typing (Γ.map (Scheme.subst σ)) t (a.subst σ) := by
  induction h generalizing Y with
  | @var _ _ _ s _ get inst =>
    obtain ⟨θ, rfl⟩ := inst
    refine .var (s := s.subst σ) (by simp [get]) ?_
    refine Scheme.subst_isInstance_iff.mpr ⟨fun i => (θ i).subst σ, ?_⟩
    rw [Ty.subst_subst]
    congr 1
    funext x
    cases x <;> rfl
  | lam _ ih =>
    apply Typing.lam
    simpa only [List.map_cons, Scheme.subst_mono] using! ih σ
  | app _ _ fn arg => exact .app (fn σ) (arg σ)
  | @letE _ _ s _ _ _ _ _ value body =>
    refine .letE (s := s.subst σ) ?_ (body σ)
    simpa only [List.map_map, Function.comp_def, Scheme.subst_subst] using!
      value (Scheme.lift σ)

private theorem get_of_moreGeneral (h : List.Forall₂ Scheme.MoreGeneral Γ Δ)
    {i : ℕ} {s : Scheme Base X} (get : Δ[i]? = some s) :
    ∃ r, Γ[i]? = some r ∧ r.MoreGeneral s := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
  have hj : i < Γ.length := h.length_eq.symm ▸ hi
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩, h.get hj hi⟩

private theorem map_moreGeneral (h : List.Forall₂ Scheme.MoreGeneral Γ Δ)
    (σ : X → Mono Base Y) :
    List.Forall₂ Scheme.MoreGeneral (Γ.map (Scheme.subst σ)) (Δ.map (Scheme.subst σ)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ r => r.subst σ

/-- More general assumptions suffice for the same result at the same term. -/
theorem moreGeneral (h : Typing Δ t a) (rel : List.Forall₂ Scheme.MoreGeneral Γ Δ) :
    Typing Γ t a := by
  induction h with
  | var get inst =>
    obtain ⟨_, eq, r⟩ := get_of_moreGeneral rel get
    exact .var eq (r.instance_of inst)
  | lam _ ih => exact .lam (ih (.cons (.refl _) rel))
  | app _ _ fn arg => exact .app (fn rel) (arg rel)
  | letE _ _ value body =>
    exact .letE (value (map_moreGeneral rel free)) (body (.cons (.refl _) rel))

/-- A more general scheme can be used throughout the body of a let. -/
theorem strengthen {s r : Scheme Base X} (h : Typing (s :: Δ) t a)
    (rel : r.MoreGeneral s) : Typing (r :: Δ) t a :=
  h.moreGeneral (.cons rel (List.forall₂_same.mpr fun x _ => .refl x))

/-- There is room for fresh parameters while fixing any finite set of names. -/
private theorem reserveNames (xs : List ℕ) :
    ∃ (enc : ℕ ⊕ ℕ → ℕ) (dec : ℕ → ℕ ⊕ ℕ),
      Function.LeftInverse dec enc ∧ ∀ i ∈ xs, enc (.inl i) = i := by
  let n := (0 :: xs).max (by simp) + 1
  let fresh (x : ℕ ⊕ ℕ) := n + Equiv.natSumNatEquivNat x
  let dec (i : ℕ) : ℕ ⊕ ℕ :=
    if i < n then .inl i else Equiv.natSumNatEquivNat.symm (i - n)
  have cancel (x) : dec (fresh x) = x := by
    have ge : n ≤ fresh x := Nat.le_add_right _ _
    unfold dec
    rw [ite_eq_right (Nat.not_lt.mpr ge)]
    simp only [fresh, Nat.add_sub_cancel_left, Equiv.symm_apply_apply]
  refine ⟨Sum.elim (fun i => if i < n then i else fresh (.inl i))
    (fun i => fresh (.inr i)), dec, ?_, ?_⟩
  · rintro (i | i)
    · by_cases lt : i < n
      · simp [lt, dec]
      · simp [lt, cancel]
    · exact cancel _
  · intro i hi
    have lt : i < n := Nat.lt_succ_of_le (List.le_max_of_mem (List.mem_cons_of_mem 0 hi))
    exact ite_eq_left lt

/-- The fresh-parameter rule for a let is equivalent to closing a type of its
definition over all variables absent from the environment. This formulation uses
natural numbers for unknowns so that fresh names are always available. -/
theorem let_iff_generalize {Γ : List (Scheme Base ℕ)} {d b : Expr} {a : Mono Base ℕ} :
    Typing Γ (.letE d b) a ↔ ∃ t, Typing Γ d t ∧ Typing (generalize Γ t :: Γ) b a := by
  have close (t : Mono Base ℕ) (s : Scheme Base ℕ) :=
    generalize_moreGeneral_iff (Γ := Γ) (a := t) (s := s) (σ := unknown)
  simp only [Scheme.subst_id, Scheme.map_subst_id] at close
  constructor
  · intro typed
    cases typed with
    | @letE _ _ s _ _ _ defn body =>
      -- Number the generic derivation without changing the environment.
      obtain ⟨enc, dec, cancel, keep⟩ := reserveNames (envVars Γ)
      let σ (x) := unknown (Base := Base) (enc x)
      have hd := defn.subst σ
      simp only [List.map_map, Function.comp_def, Scheme.subst_subst] at hd
      have env : Γ.map (Scheme.subst fun i => σ (.inl i)) = Γ :=
        (map_subst_eq_iff.mpr fun i hi => congrArg unknown (keep i hi)).trans
          (Scheme.map_subst_id Γ)
      change Typing (Γ.map (Scheme.subst fun i => σ (.inl i))) d _ at hd
      rw [env] at hd
      -- Decoding shows that closing the numbered type recovers at least the chosen scheme.
      refine ⟨_, hd, body.strengthen ((close _ _).mpr ?_)⟩
      refine ⟨fun i => unknown (dec i), map_subst_eq_iff.mpr ?_, ?_⟩
      · intro i hi
        exact congrArg unknown ((congrArg dec (keep i hi)).symm.trans (cancel _))
      · rw [Ty.subst_subst]
        change s.body.subst (fun x => unknown (dec (enc x))) = _
        simp only [cancel _]
        exact Ty.subst_id _
  · rintro ⟨t, hd, hb⟩
    obtain ⟨σ, env, body⟩ := (close t _).mp (.refl _)
    have typed := hd.subst σ
    rw [env, body] at typed
    exact .letE typed hb

end Typing

end Cslib.LambdaCalculus.HindleyMilner
