/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RegionInputs
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.OpenTyping

/-!
# Independent copies of the referenced signatures

For a batch of `n` uses, number the unknowns of use `i` by numbers congruent
to `i` modulo `n`. Every occurrence gets a separate set of unknowns, even for
repeated calls to the same signature.

## Main results

* `Region.inputs_iff` proves that one substitution on the input stack gives
  exactly the independent instances, including the case of a failed dependency.
* `Region.types_iff_assignment` reduces a closed region to an open STLC problem.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace Region

universe u v

variable {Base : Type u} {X : Type v} {db : Results Base}
  {Δ : List (Mono Base X)} {a : Mono Base X} {r : Region} {k : ℕ}

/-- Use a disjoint set of unknowns per reference occurrence. -/
@[expose] def fresh (count i : ℕ) (t : Mono Base ℕ) : Mono Base ℕ :=
  t.subst (fun j => unknown (i + count * j))

/-- One input per occurrence, or failure if any dependency failed. -/
@[expose] def inputs (db : Results Base) (ids : List ℕ) : Option (List (Mono Base ℕ)) :=
  (ids.mapM db).map (List.mapIdx (fresh ids.length))

private theorem copies (fallback : Mono Base X) {ts : List (Mono Base ℕ)} :
    StackInstance (ts.mapIdx (fresh ts.length)) Δ ↔
      List.Forall₂ (fun t a => ∃ σ : ℕ → Mono Base X, t.subst σ = a) ts Δ := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨by simp, fun i hi hj => ⟨fun j => σ (i + ts.length * j), ?_⟩⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_mapIdx,
      fresh, Ty.subst_subst]
    rfl
  · rintro ⟨size, all⟩
    choose subst eq using all
    let σ (x : ℕ) : Mono Base X :=
      if h : x % ts.length < ts.length then
        subst (x % ts.length) h (by omega) (x / ts.length)
      else
        fallback
    refine ⟨σ, List.ext_getElem (by simp [size]) ?_⟩
    intro i hi hj
    have lt : i < ts.length := by omega
    rw [List.getElem_map, List.getElem_mapIdx, fresh, Ty.subst_subst]
    refine Eq.trans ?_ (eq i lt hj)
    congr 1
    funext j
    change σ (i + ts.length * j) = _
    simp only [σ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt, dite_eq_left lt,
      Nat.add_mul_div_left _ _ (by omega : 0 < ts.length), Nat.div_eq_of_lt lt, Nat.zero_add]

theorem inputs_iff (fallback : Mono Base X) {ids : List ℕ} :
    (∃ stack, inputs db ids = some stack ∧ StackInstance stack Δ) ↔ Instances db ids Δ := by
  have eq : (∃ stack, inputs db ids = some stack ∧ StackInstance stack Δ) ↔
      ∃ ts, ids.mapM db = some ts ∧ StackInstance (ts.mapIdx (fresh ts.length)) Δ := by
    rw [inputs]
    cases h : ids.mapM db with
    | none => simp
    | some ts =>
      have len := (List.mapM_eq_some_iff_forall₂.mp h).length_eq
      simp only [Option.map_some, Option.some.injEq, exists_eq_left', len]
  rw [eq]
  simp only [List.mapM_eq_some_iff_forall₂, copies fallback]
  clear eq
  induction ids generalizing Δ with
  | nil =>
    cases Δ <;> simp [Instances]
  | cons i ids ih =>
    cases Δ with
    | nil => simp [Instances]
    | cons a ts =>
      constructor
      · rintro ⟨xs, hs, valid⟩
        cases hs with
        | cons get rest =>
          cases valid with
          | cons inst tail => exact .cons ⟨_, get, inst⟩ (ih.mp ⟨_, rest, tail⟩)
      · intro h
        cases h with
        | cons inst tail =>
          obtain ⟨u, get, hu⟩ := inst
          obtain ⟨us, hs, hts⟩ := ih.mpr tail
          exact ⟨u :: us, .cons get hs, .cons hu hts⟩

theorem types_iff_assignment (scopeOK : r.Scoped 0 k) :
    Types db [] r a ↔
      ∃ stack, inputs db r.reads = some stack ∧ ∃ ts,
        StackInstance stack ts ∧ HasAssignment [] ts (term 0 0 r) a := by
  rw [types_iff (Δ := []) scopeOK]
  constructor
  · rintro ⟨ts, valid, body⟩
    obtain ⟨stack, get, inst⟩ := (inputs_iff a).mpr valid
    exact ⟨_, get, ts, inst, body⟩
  · rintro ⟨stack, get, ts, inst, body⟩
    exact ⟨ts, (inputs_iff a).mp ⟨_, get, inst⟩, body⟩

end Region

end Cslib.LambdaCalculus.HindleyMilner
