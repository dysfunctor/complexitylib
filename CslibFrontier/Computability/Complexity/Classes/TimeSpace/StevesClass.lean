/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Space.PolyLog
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Steve's Class (`SC` and `SCᵏ`)

Steve's Class `SC` (named after Stephen Cook) consists of the decision problems solvable by a
deterministic multi-tape Turing machine running simultaneously in polynomial time and
polylogarithmic space (`SCk k = ⋃ c, TISP ((n + 1) ^ c) ((log₂ n + 1) ^ k)` and `SC = ⋃ k, SCk k`)
[AroraBarak09].

This module defines `Cslib.Complexity.SCk` and `Cslib.Complexity.SC` on top of canonical
`Cslib.Complexity.TISP` (`Turing.MultiTapeTM`), and establishes the basic hierarchy and closure
properties:
* Monotonicity across levels (`Cslib.Complexity.SCk_mono`, `Cslib.Complexity.SCk_subset_SC`).
* `L ⊆ SC¹` (`Cslib.Complexity.L_subset_SCk_one`), via configuration counting on a single
  halting logarithmic-space machine (`ComputableInTimeAndSpace.exists_time_two_pow`).
* `SC ⊆ P ∩ PolyL` (`Cslib.Complexity.SC_subset_P`, `Cslib.Complexity.SC_subset_PolyL`,
  `Cslib.Complexity.SC_subset_P_inter_PolyL`).
* Closure under complement (`Cslib.Complexity.compl_mem_SCk`, `Cslib.Complexity.compl_mem_SC`).

## Main definitions

* `Cslib.Complexity.SCk`: simultaneous polynomial time and `O((log₂ n + 1) ^ k)` space.
* `Cslib.Complexity.SC`: Steve's Class, `⋃ k, SCk k`.

## Main results

* `Cslib.Complexity.SCk_mono`, `Cslib.Complexity.SCk_subset_SC`: level inclusions.
* `Cslib.Complexity.L_subset_SCk_one`: `L ⊆ SC¹`.
* `Cslib.Complexity.SCk_subset_P`, `Cslib.Complexity.SC_subset_P`: `SC ⊆ P`.
* `Cslib.Complexity.SCk_subset_DSPACE_log2_pow`, `Cslib.Complexity.SC_subset_PolyL`,
  `Cslib.Complexity.SC_subset_P_inter_PolyL`: `SC ⊆ P ∩ PolyL`.
* `Cslib.Complexity.compl_mem_SCk`, `Cslib.Complexity.compl_mem_SC`: closure under complement.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

private theorem succ_pow_le_two_pow_mul_add (m k : ℕ) :
    (m + 1) ^ k ≤ 2 ^ k * m ^ k + 2 ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [zero_add, one_pow]
    exact Nat.one_le_two_pow.trans (Nat.le_add_left _ _)
  · have hle : m + 1 ≤ 2 * m := by omega
    calc (m + 1) ^ k ≤ (2 * m) ^ k := Nat.pow_le_pow_left hle k
      _ = 2 ^ k * m ^ k := mul_pow 2 m k
      _ ≤ 2 ^ k * m ^ k + 2 ^ k := Nat.le_add_right _ _

/-- **Level `k` of Steve's Class (`SCᵏ`)**: problems decided by one deterministic multi-tape Turing
machine simultaneously in polynomial time `O((n + 1) ^ c)` (for some `c : ℕ`) and space
`O((log₂ n + 1) ^ k)` [AroraBarak09]. -/
def SCk (k : ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, TISP enc (fun n => (n + 1) ^ c) (fun n => (Nat.log2 n + 1) ^ k)

/-- **Steve's Class (`SC`)**: problems decided by one deterministic multi-tape Turing machine
simultaneously in polynomial time and polylogarithmic space, `⋃ k, SCk k` [AroraBarak09]. -/
def SC (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, SCk k enc

/-- Membership in `SCk k`: simultaneous `O((n + 1) ^ c)` time and `O((log₂ n + 1) ^ k)` space. -/
theorem mem_SCk {k : ℕ} {A : Set α} :
    A ∈ SCk k enc ↔
      ∃ c : ℕ, A ∈ TISP enc (fun n => (n + 1) ^ c) (fun n => (Nat.log2 n + 1) ^ k) :=
  Set.mem_iUnion

/-- Membership in `SC`: membership in `SCk k` for some `k : ℕ`. -/
theorem mem_SC {A : Set α} : A ∈ SC enc ↔ ∃ k : ℕ, A ∈ SCk k enc :=
  Set.mem_iUnion

/-- Every level `SCk k` is contained in `SC`. -/
theorem SCk_subset_SC (k : ℕ) : SCk k enc ⊆ SC enc :=
  Set.subset_iUnion (fun k => SCk k enc) k

/-- `SCk` is monotone in the polylogarithmic space exponent `k`. -/
theorem SCk_mono {j k : ℕ} (h : j ≤ k) : SCk j enc ⊆ SCk k enc := by
  intro A hA
  obtain ⟨c, hc⟩ := mem_SCk.mp hA
  refine mem_SCk.mpr ⟨c, TISP_mono (fun _ => le_rfl) (fun n => ?_) hc⟩
  exact Nat.pow_le_pow_right (Nat.succ_pos _) h

/-- **`L ⊆ SC¹`**: every halting logarithmic-space machine automatically runs within a polynomial
clock (`exists_time_two_pow`) while preserving its `O(log₂ n + 1)` space bound. -/
theorem L_subset_SCk_one : L enc ⊆ SCk 1 enc := by
  rintro A ⟨f, ⟨t, cs, hf⟩, hA⟩
  obtain ⟨c, hts⟩ := hf.exists_time_two_pow (s := fun n => cs * (Nat.log2 n + 1))
  refine mem_SCk.mpr ⟨c * cs + 1, mem_TISP_iff_computableInO.mpr ?_⟩
  rw [indicator_eq_iff.mpr hA]
  let C : ℕ := max (2 * c * 2 ^ (c * cs)) (cs + 1)
  refine ⟨C, hts.mono (fun a => ?_) (fun a => ?_), fun a => ?_⟩
  · dsimp only
    set n := (enc a).length
    have hlog : 2 ^ (c * (cs * (Nat.log2 n + 1))) ≤ 2 ^ (c * cs) * (n + 1) ^ (c * cs) := by
      rw [← Nat.mul_assoc, mul_comm (c * cs), pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (Nat.two_pow_log2_succ_le n) (c * cs)
    have h1 : (n + 2) * c ≤ (2 * c) * (n + 1) := by nlinarith
    have h2 : (n + 2) * c * 2 ^ (c * (cs * (Nat.log2 n + 1))) ≤
        (2 * c * 2 ^ (c * cs)) * (n + 1) ^ (c * cs + 1) := by
      calc (n + 2) * c * 2 ^ (c * (cs * (Nat.log2 n + 1)))
          ≤ (2 * c * (n + 1)) * (2 ^ (c * cs) * (n + 1) ^ (c * cs)) :=
            Nat.mul_le_mul h1 hlog
        _ = (2 * c * 2 ^ (c * cs)) * (n + 1) ^ (c * cs + 1) := by rw [pow_succ]; ring
    exact h2.trans (Nat.mul_le_mul (le_max_left _ _) (Nat.le_succ _))
  · dsimp only
    rw [pow_one]
    exact Nat.mul_le_mul ((Nat.le_succ cs).trans (le_max_right _ _)) (Nat.le_succ _)
  · simp only [encBool_apply, List.length_singleton]
    have hC1 : 1 ≤ C := (Nat.succ_pos cs).trans_le (le_max_right _ _)
    exact hC1.trans (Nat.le_mul_of_pos_right C (Nat.succ_pos _))

/-- Every level `SCk k` is contained in `P`. -/
theorem SCk_subset_P (k : ℕ) : SCk k enc ⊆ P enc := by
  intro A hA
  obtain ⟨c, hc⟩ := mem_SCk.mp hA
  refine mem_P_iff_exists_mem_DTIME.mpr ⟨c, ?_⟩
  exact DTIME_mono_of_le_mul_add (C := 2 ^ c) (fun n => succ_pow_le_two_pow_mul_add n c)
    (TISP_subset_DTIME hc)

/-- **`SC ⊆ P`**: Steve's Class is contained in polynomial time. -/
theorem SC_subset_P : SC enc ⊆ P enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_SC.mp hA
  exact SCk_subset_P k hk

/-- Every level `SCk k` is contained in `DSPACE(log₂ n ^ k)`. -/
theorem SCk_subset_DSPACE_log2_pow (k : ℕ) : SCk k enc ⊆ DSPACE enc (fun n => Nat.log2 n ^ k) := by
  intro A hA
  obtain ⟨c, hc⟩ := mem_SCk.mp hA
  exact DSPACE_mono_of_le_mul_add (C := 2 ^ k)
    (fun n => succ_pow_le_two_pow_mul_add (Nat.log2 n) k) (TISP_subset_DSPACE hc)

/-- **`SC ⊆ PolyL`**: Steve's Class is contained in polylogarithmic space. -/
theorem SC_subset_PolyL : SC enc ⊆ PolyL enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_SC.mp hA
  exact DSPACE_log2_pow_subset_PolyL k (SCk_subset_DSPACE_log2_pow k hk)

/-- **`SC ⊆ P ∩ PolyL`**: Steve's Class is contained in the intersection of polynomial time and
polylogarithmic space. -/
theorem SC_subset_P_inter_PolyL : SC enc ⊆ P enc ∩ PolyL enc :=
  Set.subset_inter SC_subset_P SC_subset_PolyL

/-- Each level `SCk k` is closed under complement. -/
theorem compl_mem_SCk {k : ℕ} {A : Set α} (h : A ∈ SCk k enc) : Aᶜ ∈ SCk k enc := by
  obtain ⟨c, hc⟩ := mem_SCk.mp h
  exact mem_SCk.mpr ⟨c, compl_mem_TISP hc⟩

/-- Steve's Class `SC` is closed under complement. -/
theorem compl_mem_SC {A : Set α} (h : A ∈ SC enc) : Aᶜ ∈ SC enc := by
  obtain ⟨k, hk⟩ := mem_SC.mp h
  exact mem_SC.mpr ⟨k, compl_mem_SCk hk⟩

end Cslib.Complexity
