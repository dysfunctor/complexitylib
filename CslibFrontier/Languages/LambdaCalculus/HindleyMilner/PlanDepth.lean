/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Mandatory
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Instances
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Execution
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Principal depth of the let-free jobs of an HM term

The plan is determined by the source and the number of outer parameters.
Give each job a typing using instances of the final declarations. Measure
the greatest arrow depth at any syntax occurrence, binder or input type.
Minimize this number over the typings. Uses can choose different instances.
The types of the explicit arguments in each job enforce shared captures.
The measure includes the mandatory check at each let. Such checks may
require deeper types than the final result.

A witness supplies a table satisfying the declaration equations. Each
job uses the open STLC depth of its syntax with one fresh input per read.
This leaves the choice of solver, capacity and machine open. A single type
variable suffices for measuring depth.

## Main results

* `Region.hasDepth_iff` characterizes a bound by independent input instances.
* `Plan.principalDepth_le_iff` characterizes finite upper bounds.
* `Plan.depth_finite_iff` relates finiteness to ordinary HM typability.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

namespace Region

/-- The call signatures must be available. Their fresh copies form the
enclosing stack of the open STLC depth problem. -/
def HasDepth (db : Results Empty) (r : Region) (d : ℕ) : Prop :=
  ∃ stack, inputs db r.reads = some stack ∧ openPrincipalDepth stack (term 0 0 r) ≤ d

variable {db : Results Empty} {r : Region} {k d d' : ℕ}

private theorem HasDepth.mono (h : HasDepth db r d) (le : d ≤ d') : HasDepth db r d' := by
  obtain ⟨stack, read, bound⟩ := h
  exact ⟨stack, read, bound.trans (Nat.cast_le.mpr le)⟩

/-- Each use can specialize its own copy. Both the input instances and
the assignment to the job's syntax must satisfy the same bound. -/
theorem hasDepth_iff :
    HasDepth db r d ↔
      ∃ ts : List (Mono Empty Unit), Instances db r.reads ts ∧
        (∀ t ∈ ts, t.arrowDepth ≤ d) ∧
        ∃ ann : TypeAssignment (Empty ⊕ Unit) (term 0 0 r),
          ann.Satisfies [] ts ∧ ∀ s, (ann.atSlot s).arrowDepth ≤ d := by
  constructor
  · rintro ⟨stack, read, bound⟩
    obtain ⟨ts, ann, inst, typed, small, slots⟩ := openPrincipalDepth_le_iff.mp bound
    exact ⟨ts, (inputs_iff (unknown ())).mp ⟨stack, read, inst⟩, small, ann, typed, slots⟩
  · rintro ⟨ts, inst, small, ann, typed, slots⟩
    obtain ⟨stack, read, ok⟩ := (inputs_iff (unknown ())).mpr inst
    exact ⟨stack, read, openPrincipalDepth_le ok typed small slots⟩

theorem HasDepth.root (h : HasDepth db r d) (ok : r.Scoped 0 k) :
    ∃ a : Mono Empty Unit, Types db [] r a ∧ a.arrowDepth ≤ d := by
  obtain ⟨ts, reads, _, ann, typed, bound⟩ := hasDepth_iff.mp h
  refine ⟨ann.root, (types_iff (Δ := []) ok).mpr ⟨ts, reads, ann, rfl, typed⟩, ?_⟩
  simpa only [TypeAssignment.atSlot_result] using bound .result

private theorem exists_depth {a : Mono Empty Unit} (ok : r.Scoped 0 k) (h : Types db [] r a) :
    ∃ d, HasDepth db r d := by
  obtain ⟨stack, read, _, inst, _, _, valid⟩ := (types_iff_assignment ok).mp h
  have finite := openPrincipalDepth_lt_top_of_satisfies inst valid
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp finite.ne
  exact ⟨d, stack, read, hd.ge⟩

private theorem exists_stack {a : Mono Empty Unit} {n : ℕ} (ok : Types db [] (abstract n r) a) :
    ∃ Δ : List (Mono Empty Unit), Δ.length = n ∧ ∃ t, a = curry Δ t := by
  induction n generalizing r with
  | zero => exact ⟨[], rfl, a, rfl⟩
  | succ n ih =>
    obtain ⟨Δ, len, t, rfl⟩ := ih (r := .abs r) ok
    rw [abstract, ← len, abstract_iff, Types] at ok
    obtain ⟨x, y, rfl, _⟩ := ok
    exact ⟨x :: Δ, by simp [len], y, rfl⟩

end Region

namespace Plan

variable {p : Plan} {e : Expr} {n d : ℕ}

/-- All jobs can be typed to depth `d` in the principal families. -/
@[expose] def HasDepth (p : Plan) (n d : ℕ) : Prop :=
  ∃ db : Results Empty, Each (Region.Solved db Unit) 0 (p.jobs n) ∧
    ∀ j : Fin (p.jobs n).length, Region.HasDepth db ((p.jobs n).get j) d

/-- Minimum joint depth, infinite if any job is untypable. -/
noncomputable def principalDepth (p : Plan) (n : ℕ) : ℕ∞ :=
  ⨅ d : {d // p.HasDepth n d}, (d.val : ℕ∞)

theorem principalDepth_le_iff : p.principalDepth n ≤ d ↔ p.HasDepth n d := by
  rw [principalDepth, ENat.iInf_subtype_natCast_le_natCast_iff (d := fun x : ℕ => x)]
  exact ⟨fun ⟨_, ⟨db, solved, ok⟩, le⟩ => ⟨db, solved, fun j => (ok j).mono le⟩,
    fun h => ⟨d, h, le_rfl⟩⟩

theorem depth_finite_iff (eq : plan n e = some p) :
    p.principalDepth n ≠ ⊤ ↔
      ∃ Δ : List (Mono Empty Unit), Δ.length = n ∧ ∃ a, Typing (Δ.map Scheme.mono) e a := by
  have jobs := ordered_jobs (plan_ordered eq)
  rw [principalDepth, ENat.iInf_subtype_natCast_ne_top_iff (d := fun x : ℕ => x)]
  constructor
  · rintro ⟨_, db, solved, all⟩
    have get := p.last_job n
    obtain ⟨hi, job⟩ := List.getElem?_eq_some_iff.mp get
    have root := all ⟨_, hi⟩
    rw [List.get_eq_getElem, job] at root
    obtain ⟨t, typed, _⟩ := root.root (jobs _ _ get)
    obtain ⟨Δ, len, t, rfl⟩ := Region.exists_stack typed
    subst n
    exact ⟨Δ, rfl, t, (plan_types_iff eq (each_append.mp solved).1).mp
      (Region.abstract_iff.mp typed)⟩
  · rintro ⟨Δ, rfl, a, typed⟩
    obtain ⟨db, solved⟩ := exists_solved jobs Empty Unit
    have each (j : Fin (p.jobs Δ.length).length) :
        ∃ k, Region.HasDepth db ((p.jobs Δ.length).get j) k := by
      have get := List.getElem?_eq_getElem j.isLt
      obtain ⟨_, ok⟩ := all_typed eq typed solved get
      exact Region.exists_depth (jobs _ _ get) ok
    choose depths valid using each
    obtain ⟨d, bound⟩ := (Set.finite_range depths).bddAbove
    exact ⟨d, db, solved, fun j => (valid j).mono (bound ⟨j, rfl⟩)⟩

end Plan

end Cslib.LambdaCalculus.HindleyMilner
