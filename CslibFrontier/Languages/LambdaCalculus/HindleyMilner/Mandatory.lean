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
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanSize

/-!
# When may a batch abort?

A combined solver rejects the entire table when any block has no solution.
For compiled HM this is sound even if the failed declaration has no uses in
the source. Its enclosing job contains a mandatory check at the binding.
Following these checks through nested declarations reaches the final job.

## Main results

* `Plan.covered` supplies a later use for every declaration.
* `Plan.all_typed` specializes that property to the computed principal types.
  A type for the final answer implies that every region is solvable.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

namespace Region

variable {Base : Type u} {X : Type v} {a : Mono Base X} {db : Results Base}
  {Δ : List (Mono Base X)} {i : ℕ} {r : Region}

theorem Types.input (ok : Types db Δ r a) (read : i ∈ r.reads) :
    ∃ t : Mono Base X, Instance (db i) t := by
  induction r generalizing a Δ with
  | bvar => cases read
  | fvar j =>
    obtain rfl := List.mem_singleton.mp read
    exact ⟨_, ok⟩
  | abs _ ih =>
    obtain ⟨_, _, _, h⟩ := ok
    exact ih h read
  | app _ _ left right =>
    obtain ⟨_, fn, arg⟩ := ok
    rcases List.mem_append.mp read with x | x
    · exact left fn x
    · exact right arg x

end Region

namespace Plan

variable {p : Plan} {next depth n i : ℕ} {e : Expr} {env : List Binding}

private theorem occurs (eq : compile env depth next e = some p)
    (lo : next ≤ i) (hi : i < next + p.defs.length) :
    i ∈ p.root.reads ∨ ∃ r ∈ p.defs, i ∈ r.reads := by
  induction e generalizing env next depth p with
  | var j =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    simp only [List.length_nil, Nat.add_zero] at hi
    omega
  | lam b body =>
    obtain ⟨q, get, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact body (p := q) get lo hi
  | app f x fn arg =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨l, left, r, right, rfl⟩ := eq
    simp only [List.length_append] at hi
    simp only [Region.reads, List.mem_append]
    by_cases before : i < next + l.defs.length
    · rcases fn left lo before with root | ⟨t, mem, h⟩
      · exact .inl (.inl root)
      · exact .inr ⟨t, .inl mem, h⟩
    · rcases arg right (by omega) (by omega) with root | ⟨t, mem, h⟩
      · exact .inl (.inr root)
      · exact .inr ⟨t, .inr mem, h⟩
  | letE d b value body =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨l, left, r, right, rfl⟩ := eq
    simp only [List.length_append, List.length_cons] at hi
    simp only [Region.check, Region.reads, Region.reads_call, List.nil_append,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases lt_trichotomy i (next + l.defs.length) with before | same | after
    · rcases value left lo before with root | ⟨t, mem, h⟩
      · exact .inr ⟨_, .inr (.inl rfl), by rwa [Region.reads_abstract]⟩
      · exact .inr ⟨t, .inl mem, h⟩
    · exact .inl (.inr same)
    · rcases body right after (by omega) with root | ⟨t, mem, h⟩
      · exact .inl (.inl root)
      · exact .inr ⟨t, .inr (.inr mem), h⟩

theorem ordered_jobs (ord : p.Ordered n 0) : Each (Region.Scoped 0) 0 (p.jobs n) := by
  rw [jobs, each_append, each_cons]
  exact ⟨ord.1, Region.scope_abstract ord.2, fun j r h => by simp at h⟩

theorem last_job (p : Plan) (n : ℕ) :
    (p.jobs n)[p.defs.length]? = some (.abstract n p.root) := by simp [jobs]

theorem covered (eq : plan n e = some p) (hi : i < p.defs.length) :
    ∃ j r, (p.jobs n)[j]? = some r ∧ i ∈ r.reads ∧ i < j := by
  have ord := ordered_jobs (plan_ordered eq)
  rcases occurs eq (Nat.zero_le i) (by omega) with root | ⟨r, mem, read⟩
  · exact ⟨_, _, last_job p n, by rwa [Region.reads_abstract], hi⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
    have get : (p.jobs n)[j]? = some p.defs[j] := by
      rw [jobs, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have scopeOK : Region.Scoped 0 j p.defs[j] := by simpa using ord j _ get
    exact ⟨_, _, get, read, scopeOK.read_lt i read⟩

/-- An induction starting at the final job and following mandatory reads backwards. -/
theorem of_root (eq : plan n e = some p) (P : ℕ → Region → Prop)
    (last : P p.defs.length (.abstract n p.root))
    (inheritRead : ∀ {i r j s}, (p.jobs n)[i]? = some r → (p.jobs n)[j]? = some s →
      i ∈ s.reads → i < j → P j s → P i r) {r : Region}
    (get : (p.jobs n)[i]? = some r) : P i r := by
  have bound : i ≤ p.defs.length := by
    have := (List.getElem?_eq_some_iff.mp get).choose
    simpa [jobs] using this
  induction dist : p.defs.length - i using Nat.strong_induction_on generalizing i r with
  | ind k ih =>
    rcases bound.eq_or_lt with same | before
    · subst i
      obtain rfl := Option.some.inj ((p.last_job n).symm.trans get)
      exact last
    · obtain ⟨j, s, lookup, read, lt⟩ := covered eq before
      have up : j ≤ p.defs.length := by
        have := (List.getElem?_eq_some_iff.mp lookup).choose
        simpa [jobs] using this
      exact inheritRead get lookup read lt (ih _ (by omega) lookup up rfl)

theorem time_le_root (eq : plan n e = some p) :
    Schedule.time (p.jobs n) i ≤ Schedule.time (p.jobs n) p.defs.length := by
  rcases Nat.lt_or_ge i (p.jobs n).length with hi | hi
  · refine of_root eq (fun j _ => Schedule.time (p.jobs n) j ≤
      Schedule.time (p.jobs n) p.defs.length) le_rfl ?_ (List.getElem?_eq_getElem hi)
    exact fun _ lookup read lt up => (Schedule.before lookup read lt).le.trans up
  · rw [Schedule.time_eq_zero_of_length_le hi]
    exact Nat.zero_le _

variable {Base : Type u} {X : Type v} {db : Results Base} {Δ : List (Mono Base X)}
  {r : Region} {a : Mono Base X}

theorem last_iff (eq : plan Δ.length e = some p)
    (solved : Each (Region.Solved db X) 0 (p.jobs Δ.length)) :
    Region.Instance (db p.defs.length) (Region.curry Δ a) ↔
      Typing (Δ.map Scheme.mono) e a := by
  have last := solved _ _ (p.last_job Δ.length)
  rw [Nat.zero_add] at last
  rw [last, Region.abstract_iff]
  exact plan_types_iff eq (each_append.mp solved).1

theorem all_typed (eq : plan Δ.length e = some p) (typed : Typing (Δ.map Scheme.mono) e a)
    (solved : Each (Region.Solved db X) 0 (p.jobs Δ.length))
    (get : (p.jobs Δ.length)[i]? = some r) : ∃ t : Mono Base X, Region.Types db [] r t := by
  refine of_root eq (fun _ r => ∃ t : Mono Base X, Region.Types db [] r t) ?_ ?_ get
  · have ok := solved _ _ (p.last_job Δ.length)
    rw [Nat.zero_add] at ok
    exact ⟨_, (ok _).mp ((last_iff eq solved).mpr typed)⟩
  · rintro i r j s found _ read _ ⟨_, job⟩
    obtain ⟨t, inst⟩ := job.input read
    have ok := solved _ _ found
    rw [Nat.zero_add] at ok
    exact ⟨t, (ok _).mp inst⟩

end Plan

end Cslib.LambdaCalculus.HindleyMilner
