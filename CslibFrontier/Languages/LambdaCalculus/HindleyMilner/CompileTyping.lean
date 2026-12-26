/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Compile
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Principal

/-!
# Correctness of abstracting the captured stack

The invariant fixes the types of the surrounding lambda parameters. A reference
to a definition is a *fresh* instance of a closed signature, applied to those
parameters. At the fixed stack its result types are exactly the possible types
of the definition. This holds also under additional lambda binders.

## Main results

* `compile_types_iff` states correctness under a general environment of bindings.
* `plan_types_iff` specializes it to a monomorphic stack.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

variable {Base : Type u} {X : Type v} {Δ : List (Mono Base X)}
  {Γ : List (Scheme Base X)} {db : Results Base} {env : List Binding}
  {p : Plan} {next : ℕ} {e : Expr} {a : Mono Base X}

/-- A signature at the given index has exactly the types of its closed region.
With `none`, the region has no typing. -/
@[expose] def Region.Solved (db : Results Base) (X : Type v) (i : ℕ) (r : Region) : Prop :=
  ∀ a : Mono Base X, Instance (db i) a ↔ Types db [] r a

/-- The environment represents each scheme even below further binders. -/
@[expose] def Represents (db : Results Base) (Δ : List (Mono Base X))
    (env : List Binding) (Γ : List (Scheme Base X)) : Prop :=
  List.Forall₂ (fun b s => ∀ (pre : List (Mono Base X)) a,
    Region.Types db (pre ++ Δ) (b.read (pre ++ Δ).length) a ↔ s.IsInstance a) env Γ

theorem Represents.param (h : Represents db Δ env Γ) (x : Mono Base X) :
    Represents db (x :: Δ) (.param Δ.length :: env) (Scheme.mono x :: Γ) := by
  refine List.Forall₂.cons (fun pre a => ?_) ?_
  · simp only [List.length_append, List.length_cons, Binding.read, Region.Types,
      Nat.add_sub_cancel, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq, Scheme.mono_isInstance_iff]
  · unfold Represents at *
    exact h.imp fun _ _ hb pre a => by simpa using hb (pre ++ [x]) a

private theorem Represents.lookup {i : ℕ} {x : Binding} (h : Represents db Δ env Γ)
    (get : env[i]? = some x) :
    Region.Types db Δ (x.read Δ.length) a ↔ Typing Γ (.var i) a := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
  unfold Represents at h
  have hj : i < Γ.length := h.length_eq ▸ hi
  have eq : Γ[i]? = some Γ[i] := List.getElem?_eq_getElem hj
  exact (h.get hi hj [] a).trans (Typing.var_iff_of_get eq).symm

theorem Represents.decl {name : ℕ} {r : Region} {s : Scheme Base X}
    (h : Represents db Δ env Γ) (solved : Region.Solved db X name (.abstract Δ.length r))
    (inst : ∀ t, Region.Types db Δ r t ↔ s.IsInstance t) :
    Represents db Δ (.decl name Δ.length :: env) (s :: Γ) := by
  refine List.Forall₂.cons (fun pre a => ?_) h
  rw [Binding.read, List.length_append, Nat.add_sub_cancel,
    Region.call_iff _ (List.length_append ..), List.drop_left, solved, Region.abstract_iff, inst]

private theorem let_iff {d b : Expr} {r v : Region} {name : ℕ}
    (h : Represents db Δ env Γ)
    (solved : Region.Solved db X name (.abstract Δ.length r))
    (value : ∀ x, Region.Types db Δ r x ↔ Typing Γ d x)
    (body : ∀ s, Represents db Δ (.decl name Δ.length :: env) (s :: Γ) →
      (Region.Types db Δ v a ↔ Typing (s :: Γ) b a)) :
    Region.Types db Δ (.check (.call name Δ.length 0) v) a ↔ Typing Γ (.letE d b) a := by
  rw [Region.check_iff, ← exists_and_left]
  refine Iff.trans ?_ (Typing.let_iff (P := fun _ => Region.Types db Δ v a) (fun s inst => ?_))
  · refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [Region.call_iff _ (Nat.zero_add _).symm, List.drop_zero, solved,
      Region.abstract_iff, value]
  · exact fun _ => body s (h.decl solved (fun t => (value t).trans (inst t).symm))

theorem compile_types_iff (h : Represents db Δ env Γ)
    (eq : compile env Δ.length next e = some p)
    (solved : Plan.Each (Region.Solved db X) next p.defs) :
    Region.Types db Δ p.root a ↔ Typing Γ e a := by
  induction e generalizing Γ env Δ next p a with
  | var i =>
    obtain ⟨x, get, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact h.lookup get
  | lam b ih =>
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [Region.Types]
    constructor
    · rintro ⟨d, c, rfl, valid⟩
      exact .lam ((ih (h.param d) hq solved).mp valid)
    · intro typed
      cases typed with
      | lam hb => exact ⟨_, _, rfl, (ih (h.param _) hq solved).mpr hb⟩
  | app f x fn arg =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨p, hp, q, hq, rfl⟩ := eq
    obtain ⟨left, right⟩ := Plan.each_append.mp solved
    rw [Region.Types]
    constructor
    · rintro ⟨_, tf, tx⟩
      exact .app ((fn h hp left).mp tf) ((arg h hq right).mp tx)
    · intro typed
      cases typed with
      | app tf tx => exact ⟨_, (fn h hp left).mpr tf, (arg h hq right).mpr tx⟩
  | letE d b value body =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨p, hp, q, hq, rfl⟩ := eq
    obtain ⟨first, tail⟩ := Plan.each_append.mp solved
    obtain ⟨entry, last⟩ := Plan.each_cons.mp tail
    exact let_iff h entry (fun _ => value h hp first) fun _ h' => body h' hq last

theorem Represents.stack (db : Results Base) (Δ : List (Mono Base X)) :
    Represents db Δ ((List.range Δ.length).reverse.map Binding.param) (Δ.map Scheme.mono) := by
  rw [Represents, List.forall₂_iff_get]
  refine ⟨by simp, fun i hi hj pre t => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_reverse, List.length_range,
    List.getElem_range, Binding.read, Region.Types, List.length_append, Scheme.mono_isInstance_iff]
  have lt : i < Δ.length := by simpa using hj
  rw [show pre.length + Δ.length - (Δ.length - 1 - i + 1) = pre.length + i by omega,
    List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem lt, Option.some.injEq]

theorem plan_types_iff (eq : plan Δ.length e = some p)
    (solved : Plan.Each (Region.Solved db X) 0 p.defs) :
    Region.Types db Δ p.root a ↔ Typing (Δ.map Scheme.mono) e a :=
  compile_types_iff (.stack db Δ) eq solved

end Cslib.LambdaCalculus.HindleyMilner
