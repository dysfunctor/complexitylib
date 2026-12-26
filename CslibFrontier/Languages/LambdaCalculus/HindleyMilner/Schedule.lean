/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Compile

/-!
# Dependency recurrences and scheduling a plan

A declaration runs one round after the latest earlier declaration it reads,
or at time one if there are no such reads. Every reference in a compiled
plan points to an earlier entry. Independent declarations can run in the
same round, even when one occurs in the body of another let.

## Main results

* `Plan.weight_eq` solves a recurrence over the list of predecessors.
* `Schedule.before` puts every earlier dependency strictly before its consumer.
* `Schedule.earliest` shows that no other legal assignment of positive times
  can run a declaration earlier.
* `Schedule.bounded` bounds each time by the number of declarations up to it.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

variable {r : Region} {n k : ℕ}

theorem Region.Scoped.read_lt (h : r.Scoped n k) : ∀ i ∈ r.reads, i < k := by
  induction r generalizing n with
  | bvar => simp [reads]
  | fvar i => simpa only [reads, List.mem_singleton, forall_eq] using! h
  | abs _ ih => exact ih h
  | app _ _ f x => simpa only [reads, List.forall_mem_append] using! And.intro (f h.1) (x h.2)

namespace Plan

/-- Evaluate a recurrence in declaration order. Each read contributes its
previously computed value, or zero for an absent or forward reference. -/
@[expose] def weights (step : Region → List ℕ → ℕ) (rs : List Region) : List ℕ :=
  rs.foldl (fun xs r => xs ++ [step r (r.reads.map fun i => xs.getD i 0)]) []

/-- Weight of a declaration, with a zero default outside the plan. -/
@[expose] def weight (step : Region → List ℕ → ℕ) (rs : List Region) (i : ℕ) :=
  (weights step rs).getD i 0

variable (step : Region → List ℕ → ℕ) {rs : List Region} {i : ℕ}

private theorem weights_snoc (rs : List Region) (t : Region) :
    weights step (rs ++ [t]) = weights step rs ++ [step t (t.reads.map (weight step rs))] := by
  rw [weights, List.foldl_append]
  rfl

@[simp] theorem length_weights (rs : List Region) : (weights step rs).length = rs.length := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs t ih => simp [weights_snoc, ih]

/-- Only reads of earlier entries contribute a non-default value. -/
theorem weight_eq (get : rs[i]? = some r) :
    weight step rs i =
      step r (r.reads.map fun j => if j < i then weight step rs j else 0) := by
  induction rs using List.reverseRecOn with
  | nil => simp at get
  | append_singleton rs t ih =>
    by_cases lt : i < rs.length
    · rw [List.getElem?_append_left lt] at get
      have same (j : ℕ) (hj : j < rs.length) :
          weight step (rs ++ [t]) j = weight step rs j := by
        rw [weight, weights_snoc, List.getD_append _ _ _ _ (by simpa using hj)]
        rfl
      rw [same i lt, ih get]
      congr 1
      apply List.map_congr_left
      intro j _
      split
      · exact (same j (by omega)).symm
      · rfl
    · have eq : i = rs.length := by
        have := (List.getElem?_eq_some_iff.mp get).choose
        simp only [List.length_append, List.length_singleton] at this
        omega
      subst i
      rw [List.getElem?_concat_length, Option.some.injEq] at get
      subst t
      simp only [weight, weights_snoc, List.getD_append_singleton, length_weights,
        lt_self_iff_false, ↓reduceIte]
      congr 1
      apply List.map_congr_left
      intro j _
      split
      · rfl
      · exact List.getD_eq_default _ _ (by rw [length_weights]; omega)

end Plan

namespace Schedule

/-- One positive execution time for each entry in declaration order. -/
@[expose] def times := Plan.weights (fun _ xs => xs.foldr max 0 + 1)

/-- Execution time of entry `i`. Zero is reserved for absent entries. -/
@[expose] def time (rs : List Region) (i : ℕ) := (times rs).getD i 0

/-- No declarations need to run after this time. -/
@[expose] def rounds (rs : List Region) := (times rs).foldl max 0

variable {rs : List Region} {i j : ℕ}

@[simp] theorem length_times (rs : List Region) : (times rs).length = rs.length :=
  Plan.length_weights _ _

theorem time_eq_zero_of_length_le (h : rs.length ≤ i) : time rs i = 0 :=
  List.getD_eq_default _ _ (by simpa using h)

variable (get : rs[i]? = some r)

include get in
private theorem at_decl :
    time rs i = (r.reads.map fun j => if j < i then time rs j else 0).foldr max 0 + 1 :=
  Plan.weight_eq (fun _ xs => xs.foldr max 0 + 1) get

include get in
theorem positive : 0 < time rs i := by rw [at_decl get]; omega

include get in
theorem ready {k : ℕ} :
    time rs i ≤ k + 1 ↔ ∀ j ∈ r.reads, j < i → time rs j ≤ k := by
  rw [at_decl get, Nat.succ_le_succ_iff, List.foldr_map_max_le_iff]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  by_cases h : j < i <;> simp [h]

include get in
theorem before (read : j ∈ r.reads) (lt : j < i) : time rs j < time rs i := by
  have pos := positive get
  have le := (ready get (k := time rs i - 1)).mp (by omega) j read lt
  omega

/-- Among positive schedules respecting every backward reference, the
computed schedule minimizes the time of every entry. -/
theorem earliest (f : ℕ → ℕ)
    (legal : ∀ j s, rs[j]? = some s → 0 < f j ∧ ∀ l ∈ s.reads, l < j → f l < f j) :
    time rs i ≤ f i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.lt_or_ge i rs.length with hi | hi
    · have get := List.getElem?_eq_getElem hi
      obtain ⟨pos, deps⟩ := legal i _ get
      rw [← Nat.sub_add_cancel pos, ready get]
      exact fun j hj lt => Nat.le_sub_one_of_lt ((ih j lt).trans_lt (deps j hj lt))
    · rw [time_eq_zero_of_length_le hi]
      exact Nat.zero_le _

theorem bounded : time rs i ≤ i + 1 :=
  earliest (· + 1) fun _ _ _ => ⟨Nat.succ_pos _, fun _ _ => Nat.succ_lt_succ⟩

theorem le_rounds : time rs i ≤ rounds rs :=
  ForMathlib.List.getD_le_foldl_max _ _ _

theorem rounds_le : rounds rs ≤ rs.length := by
  apply List.foldl_max_le (Nat.zero_le _)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have lt : i < rs.length := by simpa using hi
  have le := (bounded (rs := rs)).trans lt
  simpa only [time, List.getD_eq_getElem _ _ hi] using le

end Schedule

end Cslib.LambdaCalculus.HindleyMilner
