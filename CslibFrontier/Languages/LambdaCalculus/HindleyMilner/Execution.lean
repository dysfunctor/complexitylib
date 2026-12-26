/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Schedule
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.CompileTyping
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RegionSolver
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Inference

/-!
# Synchronous evaluation of a region table

All declarations scheduled for a round see the same snapshot. Each such entry
is solved exactly once. Failed prerequisites propagate through the same schedule.
A failed region need not abort unrelated regions.

## Main results

* `Plan.execute_solved` proves every final entry has exactly the types of its
  definition, with references interpreted using the final table.
* `Plan.result_iff` recovers all HM typings from the last region.
* `run_iff` specializes the construction to executable inference.
* `run_closed_iff` and `run_isSome_iff` compare it with closed principal inference.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v w

variable {Base : Type u} {X : Type v} {db db' : Results Base}
  {a : Mono Base X} {Δ : List (Mono Base X)} {r : Region}

private theorem Region.types_congr (h : ∀ i ∈ r.reads, db i = db' i) :
    Types db Δ r a ↔ Types db' Δ r a := by
  induction r generalizing Δ a with
  | bvar => rfl
  | fvar i => rw [Types, Types, h i (by simp [reads])]
  | abs b ih => simp only [Types, ih h]
  | app f x fn arg =>
    obtain ⟨l, r⟩ := List.forall_mem_append.mp h
    simp only [Types, fn l, arg r]

namespace Plan

open Schedule

section

variable {α : Type w} (solve : (ℕ → Option α) → Region → Option α)
  {snapshot : ℕ → Option α}
  {rs : List Region} {i k : ℕ}

/-- Look up the result of a declaration in a materialized table. -/
@[expose] def lookup (table : List (Option α)) : ℕ → Option α :=
  fun i => table.getD i none

/-- All entries consume one snapshot. Produce a list so a second lookup
of a declaration does not repeat its inference. -/
@[expose] def step (rs : List Region) (clock : List ℕ) (round : ℕ) (db : ℕ → Option α) :
    List (Option α) :=
  rs.mapIdx fun i s => if clock.getD i 0 = round then solve db s else db i

/-- Execute `k` synchronous rounds on a precomputed schedule. -/
@[expose] def execute (rs : List Region) (clock : List ℕ) : ℕ → List (Option α)
  | 0 => []
  | k + 1 => step solve rs clock (k + 1) (lookup (execute rs clock k))

/-- Evaluate the table on its earliest legal schedule. -/
@[expose] def results (rs : List Region) : ℕ → Option α :=
  let clock := times rs
  lookup (execute solve rs clock (clock.foldl max 0))

theorem step_get (get : rs[i]? = some r) (round : ℕ) :
    lookup (step solve rs (times rs) round snapshot) i =
      if time rs i = round then solve snapshot r else snapshot i := by
  simp only [lookup, step, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, get,
    Option.map_some, Option.getD_some, time]

variable (get : rs[i]? = some r)

include get in
theorem execute_at (done : time rs i ≤ k) :
    lookup (execute solve rs (times rs) k) i =
      solve (lookup (execute solve rs (times rs) (time rs i - 1))) r := by
  induction k with
  | zero => have := positive get; omega
  | succ k ih =>
    rw [execute, step_get solve get]
    split
    · rename_i eq
      rw [eq, Nat.add_sub_cancel]
    · exact ih (by omega)

include get in
theorem results_at :
    results solve rs i = solve (lookup (execute solve rs (times rs) (time rs i - 1))) r :=
  execute_at solve get le_rounds

include get in
/-- A job observes the final value of each prerequisite in its input snapshot. -/
theorem read_eq {j : ℕ} (hj : j ∈ r.reads) (lt : j < i) :
    lookup (execute solve rs (times rs) (time rs i - 1)) j = results solve rs j := by
  have prev := before get hj lt
  have hj' := lt.trans (List.getElem?_eq_some_iff.mp get).choose
  rw [execute_at solve (List.getElem?_eq_getElem hj') (by omega),
    results_at solve (List.getElem?_eq_getElem hj')]

/-- After solving the declarations, solve the root once with the input parameters
abstracted. A caller can specialize the resulting signature to its stack. -/
def result (p : Plan) (n : ℕ) : Option α :=
  solve (results solve p.defs) (.abstract n p.root)

end

variable (solve : Results Base → Region → Option (Mono Base ℕ))
  {rs : List Region} (ordered : Each (Region.Scoped 0) 0 rs)

include ordered in
theorem execute_solved (valid : Region.Solver solve X) :
    Each (Region.Solved (results solve rs) X) 0 rs := by
  intro i r get a
  rw [Nat.zero_add, results_at solve get,
    valid (ordered i r get)]
  have scopeOK : r.Scoped 0 i := by simpa using ordered i _ get
  exact Region.types_congr fun j hj => read_eq solve get hj (scopeOK.read_lt j hj)

include ordered in
/-- An ordered job table has a simultaneous solution of its declaration
equations, including entries that have no instances. -/
theorem exists_solved (Base : Type u) (X : Type v) :
    ∃ db : Results Base, Each (Region.Solved db X) 0 rs := by
  classical
  exact ⟨_, execute_solved Region.solve ordered (Region.solve_iff X)⟩

variable {p : Plan} {e : Expr}

theorem result_iff (valid : Region.Solver solve X) (eq : plan Δ.length e = some p) :
    Region.Instance (p.result solve Δ.length) (Region.curry Δ a) ↔
      Typing (Δ.map Scheme.mono) e a := by
  obtain ⟨ord, scopeOK⟩ := plan_ordered eq
  rw [result, valid (Region.scope_abstract scopeOK), Region.abstract_iff,
    plan_types_iff eq (execute_solved solve ord valid)]

end Plan

/-- Compute a universally quantified signature for a term with `n` monomorphic
parameters. The first argument of this type corresponds to the outermost entry. -/
def run (Base : Type u) [DecidableEq Base] (n : ℕ) (e : Expr) : Option (Mono Base ℕ) :=
  (plan n e).bind fun p => p.result Region.solve n

theorem run_iff [DecidableEq Base] {e : Expr} :
    Region.Instance (run Base Δ.length e) (Region.curry Δ a) ↔
      Typing (Δ.map Scheme.mono) e a := by
  unfold run
  cases eq : plan Δ.length e with
  | some p => exact Plan.result_iff _ (Region.solve_iff X) eq
  | none =>
    constructor
    · rintro ⟨_, h, _⟩
      cases h
    · intro typed
      have scopeOK := typed.scoped
      simp [← plan_iff, eq] at scopeOK

/-- Interpreting the residual names as universally quantified variables gives
exactly the same closed schemes as principal inference. -/
theorem run_closed_iff [DecidableEq Base] {e : Expr} {s : Scheme Base Empty} :
    Region.Instance (run Base 0 e) s.body ↔
      ∃ p, inferClosed Base e = some p ∧ p.MoreGeneral s := by
  rw [inferClosed_iff]
  exact run_iff (Δ := []) (e := e)

/-- Both algorithms also agree on rejection, including ill-scoped inputs. -/
theorem run_isSome_iff [DecidableEq Base] {e : Expr} :
    (run Base 0 e).isSome ↔ (inferClosed Base e).isSome := by
  constructor
  · intro h
    obtain ⟨a, eq⟩ := Option.isSome_iff_exists.mp h
    let s : Scheme Base Empty := ⟨a.subst fun i => unknown (.inr i)⟩
    obtain ⟨p, ok, _⟩ := (run_closed_iff (s := s)).mp ⟨a, eq, _, rfl⟩
    exact Option.isSome_iff_exists.mpr ⟨p, ok⟩
  · intro h
    obtain ⟨s, ok⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨a, eq, _⟩ := run_closed_iff.mpr ⟨s, ok, .refl _⟩
    exact Option.isSome_iff_exists.mpr ⟨a, eq⟩

end Cslib.LambdaCalculus.HindleyMilner
