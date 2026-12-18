/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.HousingMarket.TopTradingCycles
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cycle-selection order independence of top trading cycles

In each round on a nonempty remaining submarket `R`, `Instance.ttc` (`TopTradingCycles.lean`)
removes all simultaneous top-trading cycles `I.cycleAgents R` at once, following
[SchummerVohra2007], Definition 10.5. Standard presentations of Gale's top trading cycles algorithm
([ShapleyScarf1974]; [Roughgarden2013CS364A], Lecture 9, §3) instead pick *one* directed cycle in
each step, assign its members their pointed houses, remove them, and repeat.

This module builds single-cycle `Instance.CycleSelector` rules on top of the general
`CycleSelector` infrastructure in `TopTradingCycles.lean` (where `CycleSelector.inStrictCore_ttc`
and `CycleSelector.ttc_eq_ttc` establish that any cycle-selection rule computes `I.ttc`). In
particular, sequential single-cycle elimination (`Instance.ttcSingleCycle`, removing only the
directed cycle of the smallest-indexed cycle agent at each step) equals `I.ttc`
(`Instance.ttcSingleCycle_eq_ttc`).

## Main definitions

* `Instance.cycleOf`, `Instance.CycleSelector.ofSeed`: directed top-trading cycle of a seed agent
  and single-cycle selector constructor from any seed rule on `I.cycleAgents R`.
* `Instance.singleCycle`, `Instance.singleCycleSelector`, `Instance.ttcSingleCycle`: canonical
  computable single-cycle TTC eliminating one directed cycle per step.

## Main results

* `Instance.ttcSingleCycle_eq_ttc`: sequential single-cycle TTC equals `I.ttc`.

## References

* [ShapleyScarf1974]
* [RothPostlewaite1977]
* [SchummerVohra2007]
* [Roughgarden2013CS364A]
-/

public section

namespace Cslib.Algorithms.Lean.HousingMarket

open Function

namespace Instance

variable {n : ℕ} (I : Instance n)

/-! ### Directed single-cycle orbits and canonical single-cycle TTC -/

/-- The directed `topChoice R`-orbit of `i₀` within `n` steps. When `i₀ ∈ I.cycleAgents R`, this is
the unique directed top-trading cycle through `i₀` in submarket `R`. -/
@[expose] def cycleOf (R : Finset (Fin n)) (i₀ : Fin n) : Finset (Fin n) :=
  (Finset.range n).image fun k => (I.topChoice R)^[k] i₀

variable {I} in
theorem iterate_mem_cycleAgents {R : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ I.cycleAgents R) : ∀ k : ℕ, (I.topChoice R)^[k] i ∈ I.cycleAgents R
  | 0 => hi
  | k + 1 => by
    rw [iterate_succ_apply']
    exact I.topChoice_mem_cycleAgents (iterate_mem_cycleAgents hi k)

variable {I} in
theorem cycleOf_subset_cycleAgents {R : Finset (Fin n)} {i₀ : Fin n}
    (hi₀ : i₀ ∈ I.cycleAgents R) : I.cycleOf R i₀ ⊆ I.cycleAgents R :=
  Finset.image_subset_iff.2 fun k _ => I.iterate_mem_cycleAgents hi₀ k

theorem mem_cycleOf_self (R : Finset (Fin n)) (i₀ : Fin n) : i₀ ∈ I.cycleOf R i₀ :=
  Finset.mem_image.2 ⟨0, Finset.mem_range.2 i₀.pos, rfl⟩

variable {I} in
theorem topChoice_mem_cycleOf {R : Finset (Fin n)} {i₀ i : Fin n} (hR : R.Nonempty)
    (hi₀ : i₀ ∈ I.cycleAgents R) (hi : i ∈ I.cycleOf R i₀) :
    I.topChoice R i ∈ I.cycleOf R i₀ := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
  have hp_pos := minimalPeriod_pos_of_mem_periodicPts ((I.mem_cycleAgents hR).1 hi₀)
  have hp_le : minimalPeriod (I.topChoice R) i₀ ≤ n := by
    simpa only [Fintype.card_fin] using minimalPeriod_le_card (f := I.topChoice R) (x := i₀)
  rw [← iterate_succ_apply' (I.topChoice R), ← Function.iterate_mod_minimalPeriod_eq]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.2 ((Nat.mod_lt _ hp_pos).trans_le hp_le))

variable {I} in
/-- Constructs a single-cycle `CycleSelector` from any rule picking one seed agent inside
`I.cycleAgents R` for each nonempty submarket `R`. -/
@[expose] def CycleSelector.ofSeed (seed : ∀ R : Finset (Fin n), R.Nonempty → Fin n)
    (hseed : ∀ (R : Finset (Fin n)) (hR : R.Nonempty), seed R hR ∈ I.cycleAgents R) :
    I.CycleSelector where
  select R := if hR : R.Nonempty then I.cycleOf R (seed R hR) else ∅
  select_subset_cycleAgents {R} hR := by
    rw [dite_eq_left hR]
    exact I.cycleOf_subset_cycleAgents (hseed R hR)
  select_nonempty {R} hR := by
    rw [dite_eq_left hR]
    exact ⟨seed R hR, I.mem_cycleOf_self R (seed R hR)⟩
  topChoice_mem_select {R i} hR hi := by
    rw [dite_eq_left hR] at hi ⊢
    exact I.topChoice_mem_cycleOf hR (hseed R hR) hi

/-- The single directed cycle in `R` starting at `(I.cycleAgents R).min'` (`∅` when `R = ∅`). -/
@[expose] def singleCycle (R : Finset (Fin n)) : Finset (Fin n) :=
  if hR : R.Nonempty then
    I.cycleOf R ((I.cycleAgents R).min' (I.cycleAgents_nonempty hR))
  else ∅

/-- The canonical `CycleSelector` eliminating one directed cycle (`I.singleCycle R`) per step. -/
@[expose] def singleCycleSelector : I.CycleSelector :=
  CycleSelector.ofSeed (fun R hR => (I.cycleAgents R).min' (I.cycleAgents_nonempty hR))
    (fun R hR => (I.cycleAgents R).min'_mem (I.cycleAgents_nonempty hR))

/-- Sequential single-cycle top trading cycles allocation, eliminating one directed cycle per step.
-/
@[expose] def ttcSingleCycle : Allocation n :=
  I.singleCycleSelector.ttc

/-- Removing top-trading cycles one at a time yields the same allocation as removing all cycles of
each round simultaneously. -/
theorem ttcSingleCycle_eq_ttc : I.ttcSingleCycle = I.ttc :=
  I.singleCycleSelector.ttc_eq_ttc

end Instance

end Cslib.Algorithms.Lean.HousingMarket
