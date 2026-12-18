/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Deterministic quasi-polynomial time (`QP` and `PromiseQP`)

`Cslib.Complexity.QP enc` is the union of the classes
`Cslib.Complexity.DTIME enc (fun n => 2 ^ (Nat.log 2 n + 1) ^ c)` over `c : ℕ`: the decision
problems decidable in deterministic time `2 ^ O((log n) ^ c)` for some `c`, on instances whose
encoding under `enc` has length `n` ([AroraBarak09]; parallel to `Cslib.Complexity.NQuasiP`).
Because `Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n` for `n ≥ 2` (absorbing the `+ 1` shift into an
incremented exponent `c + 1` and a constant factor on short inputs), this matches the inline
`⋃ c, DTIME enc (fun n => 2 ^ Nat.log 2 n ^ c)` form used in
`CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.GeneralTime` and
`CslibFrontier.Computability.Complexity.Classes.BPP.HardnessTradeoffs`.
`Cslib.Complexity.PromiseQP enc` is its promise-problem lift `promiseClass (QP enc)`
(matching `PromiseP` and `PromiseNP` in `Promise.Basic`).

## Main definitions

* `Cslib.Complexity.QP`: deterministic quasi-polynomial time (with interface lemmas
  `mem_QP_iff`, `DTIME_subset_QP`).
* `Cslib.Complexity.PromiseQP`: promise problems solved in deterministic quasi-polynomial time
  (with interface lemmas `mem_PromiseQP_iff`, `ofSet_mem_PromiseQP`).

## Main results

* `Cslib.Complexity.P_subset_QP`: `P enc ⊆ QP enc`.
* `Cslib.Complexity.QP_subset_NQuasiP`: `QP enc ⊆ NQuasiP enc`.
* `Cslib.Complexity.PromiseP_subset_PromiseQP`: `PromiseP enc ⊆ PromiseQP enc`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

variable {α : Type*} {enc : α ↪ List Bool} {A : Set α} {Q : PromiseProblem α}

/-- **Deterministic quasi-polynomial time `QP`**:
`⋃ c, DTIME enc (fun n => 2 ^ (Nat.log 2 n + 1) ^ c)` [AroraBarak09]. -/
def QP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, DTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ c

/-- A problem is in `QP` iff it lies in `DTIME (2 ^ (log₂ n + 1) ^ c)` for some `c`. -/
theorem mem_QP_iff : A ∈ QP enc ↔ ∃ c : ℕ, A ∈ DTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ c :=
  Set.mem_iUnion

/-- Each class `DTIME (2 ^ (log₂ n + 1) ^ c)` is contained in `QP`. -/
theorem DTIME_subset_QP (c : ℕ) : (DTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ c) ⊆ QP enc :=
  Set.subset_iUnion (fun c => DTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ c) c

/-- Deterministic polynomial time is contained in deterministic quasi-polynomial time. -/
theorem P_subset_QP : P enc ⊆ QP enc := fun _ hA =>
  let ⟨k, hk⟩ := mem_P_iff_exists_mem_DTIME.1 hA
  mem_QP_iff.2 ⟨k + 1, DTIME_mono_of_le_mul_add (C := 2 ^ k) (fun n =>
    ((Nat.pow_le_pow_left (Nat.le_succ n) k).trans (pow_succ_le_mul_two_pow_log k n)).trans
      (Nat.le_add_right _ _)) hk⟩

/-- Deterministic quasi-polynomial time is contained in nondeterministic quasi-polynomial time. -/
theorem QP_subset_NQuasiP : QP enc ⊆ NQuasiP enc := fun _ hA =>
  let ⟨c, hc⟩ := mem_QP_iff.1 hA
  mem_NQuasiP_iff.2 ⟨c, DTIME_subset_NTIME hc⟩

/-- **Deterministic quasi-polynomial-time promise class `PromiseQP`**:
the promise-problem lift `promiseClass (QP enc)`. -/
def PromiseQP (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  promiseClass (QP enc)

/-- A promise problem lies in `PromiseQP` iff it is solved by a `DTIME (2 ^ (log₂ n + 1) ^ c)`
decider for some `c`. -/
theorem mem_PromiseQP_iff :
    Q ∈ PromiseQP enc ↔
      ∃ c : ℕ, Q ∈ promiseClass (DTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ c) := by
  simp only [PromiseQP, promiseClass, QP, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨A, ⟨c, hA⟩, hy, hn⟩ => ⟨c, A, hA, hy, hn⟩,
    fun ⟨c, A, hA, hy, hn⟩ => ⟨A, ⟨c, hA⟩, hy, hn⟩⟩

/-- On decision problems, `PromiseQP` agrees with `QP`. -/
@[simp] theorem ofSet_mem_PromiseQP : PromiseProblem.ofSet A ∈ PromiseQP enc ↔ A ∈ QP enc :=
  ofSet_mem_promiseClass

/-- `PromiseP` is contained in `PromiseQP`. -/
theorem PromiseP_subset_PromiseQP : PromiseP enc ⊆ PromiseQP enc :=
  promiseClass_mono P_subset_QP

end Cslib.Complexity
