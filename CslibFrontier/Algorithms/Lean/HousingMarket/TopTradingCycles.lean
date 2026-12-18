/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.HousingMarket.Basic
public import CslibFrontier.Algorithms.Lean.StableMatching.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Dynamics.PeriodicPts.Defs
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph

/-!
# Gale's top trading cycles

This module implements Gale's top trading cycles algorithm (TTC) for the Shapley–Scarf housing
market ([ShapleyScarf1974], where it is credited to David Gale) as a total, `decide`-evaluable
Lean function, and proves that its allocation is the unique allocation in the strict core
([RothPostlewaite1977]; [SchummerVohra2007], Theorem 10.6, whose core is defined by weak blocking)
and the unique competitive allocation.

[Roughgarden2013CS364A], Lecture 9, Theorem 3.2, states that TTC is the unique core allocation for
a core defined by strict blocking (`Instance.InCore`). Only the existence half holds for that
notion (`inCore_ttc`): the test module `CslibFrontierTests.HousingMarket` exhibits a three-agent
market with a second allocation in the core, so uniqueness is stated for the strict core only.

While agents remain, every remaining agent points to the owner of its favourite remaining house,
`topChoice R i`. Each agent has one outgoing pointer, so the pointer graph has a cycle; any
cycle-selection rule (`CycleSelector`) removes a nonempty `topChoice`-closed subset of the cycle
agents `cycleAgents R` (the periodic points of `topChoice R`) in each round, assigning each removed
agent the house it points to. Every round removes at least one agent, so `n` rounds suffice.
Simultaneous TTC (`allCyclesSelector`, `ttcRounds`, `ttc`) removes all cycles of a round together,
as in [SchummerVohra2007], Definition 10.5; any `CycleSelector` produces an allocation in the strict
core (`CycleSelector.inStrictCore_ttc`) and hence yields the same allocation `I.ttc`
(`CycleSelector.ttc_eq_ttc`).

`ttcPrice h` is the number of agents present in the round in which house `h` leaves. These prices
decrease from round to round, every agent receives a house of the same price as its own, and at
these prices TTC is a competitive allocation (`isCompetitive_ttc`).

## Main definitions

* `Instance.topChoice`: an agent's favourite house among the remaining ones.
* `Instance.cycleAgents`: the agents on cycles of the pointer map.
* `Instance.cyclePerm`: the allocation trading along any `topChoice`-closed subset of
  `I.cycleAgents R` and leaving all other agents with their endowments.
* `Instance.CycleSelector`, `Instance.allCyclesSelector`: a rule choosing a nonempty
  `topChoice`-closed subset of `I.cycleAgents R` in every nonempty submarket `R`, and the
  simultaneous all-cycles selector.
* `Instance.CycleSelector.ttcRounds`, `Instance.CycleSelector.ttc`: rounds and full allocation of
  TTC driven by a `CycleSelector`.
* `Instance.ttcRounds`, `Instance.ttc`: rounds of simultaneous TTC and the TTC allocation.
* `Instance.ttcPriceRounds`, `Instance.ttcPrice`: the round size at which a house leaves.

## Main results

* `Instance.mem_cycleAgents`, `Instance.cycleAgents_nonempty`: the agents removed in a round are
  the periodic points of the pointer map, and some agent is removed.
* `Instance.CycleSelector.inStrictCore_ttc`, `Instance.CycleSelector.ttc_eq_ttc`: any
  `CycleSelector` execution lies in the strict core and equals `I.ttc`.
* `Instance.inStrictCore_ttc`, `Instance.inCore_ttc`, `Instance.isIndividuallyRational_ttc`,
  `Instance.isParetoEfficient_ttc`: the TTC allocation is in the strict core, hence in the core,
  individually rational and Pareto efficient.
* `Instance.InStrictCore.eq_ttc`, `Instance.inStrictCore_iff`: it is the only strict-core
  allocation ([RothPostlewaite1977]).
* `Instance.isCompetitive_ttc`, `Instance.exists_isCompetitive_iff`: TTC is competitive at the
  prices `ttcPrice`, and it is the only allocation that is competitive at some prices
  ([ShapleyScarf1974]; [RothPostlewaite1977]).
* `Instance.rank_ttcRounds_le_of_iterate`: an agent reached along pointers from house `h` receives a
  house it weakly prefers to `h`; this drives strategy-proofness in
  `CslibFrontier.Algorithms.Lean.HousingMarket.Incentives`.

## Cost model

No running time is certified: `ttcRounds` recomputes cycles from scratch each round and is meant
for specification and kernel evaluation on small instances, not as an efficient implementation.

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

/-! ### Pointers and cycles -/

/-- Agent `i`'s favourite house among the houses `R` (agent `i` itself when `R` is empty). -/
@[expose] def topChoice (R : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : R.Nonempty then I.pref i ((R.image (I.rank i)).min' (h.image _)) else i

/-- The agents of `R` on a cycle of the pointer map `topChoice R`: those that return to themselves
after following at most `n` pointers. -/
@[expose] def cycleAgents (R : Finset (Fin n)) : Finset (Fin n) :=
  R.filter fun i => ∃ k : Fin n, (I.topChoice R)^[k.val + 1] i = i

/-- The number of remaining agents in the round, among at most `k` rounds started from `R`, in
which house `h` leaves (`0` if it does not leave). -/
@[expose] def ttcPriceRounds : ℕ → Finset (Fin n) → Fin n → ℕ
  | 0, _, _ => 0
  | k + 1, R, h =>
    if h ∈ I.cycleAgents R then R.card else ttcPriceRounds k (R \ I.cycleAgents R) h

/-- The TTC price of house `h`: the number of agents present in the round in which `h` leaves. -/
@[expose] def ttcPrice (h : Fin n) : ℕ := I.ttcPriceRounds n Finset.univ h

variable {I}

theorem topChoice_mem {R : Finset (Fin n)} (hR : R.Nonempty) (i : Fin n) : I.topChoice R i ∈ R := by
  rw [topChoice, dite_eq_left hR]
  obtain ⟨h, hh, hmin⟩ := Finset.mem_image.1 ((R.image (I.rank i)).min'_mem (hR.image _))
  rwa [← hmin, pref_rank]

/-- An agent weakly prefers its favourite house in `R` to every house in `R`. -/
theorem rank_topChoice_le {R : Finset (Fin n)} {h : Fin n} (hh : h ∈ R) (i : Fin n) :
    I.rank i (I.topChoice R i) ≤ I.rank i h := by
  rw [topChoice, dite_eq_left ⟨h, hh⟩, rank_pref]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hh)

theorem topChoice_eq_of_forall {R : Finset (Fin n)} {i h : Fin n} (hh : h ∈ R)
    (hmin : ∀ h' ∈ R, I.rank i h ≤ I.rank i h') : I.topChoice R i = h :=
  I.rank_injective i (le_antisymm (rank_topChoice_le hh i) (hmin _ (topChoice_mem ⟨h, hh⟩ i)))

/-- Removing houses other than an agent's favourite does not change its favourite. -/
theorem topChoice_of_subset {R R' : Finset (Fin n)} (hRR' : R' ⊆ R) {i : Fin n}
    (hi : I.topChoice R i ∈ R') : I.topChoice R' i = I.topChoice R i :=
  topChoice_eq_of_forall hi fun _ hh' => rank_topChoice_le (hRR' hh') i

theorem cycleAgents_subset (R : Finset (Fin n)) : I.cycleAgents R ⊆ R :=
  Finset.filter_subset _ _

/-- The agents removed in a round are exactly the periodic points of the pointer map. -/
theorem mem_cycleAgents {R : Finset (Fin n)} (hR : R.Nonempty) {i : Fin n} :
    i ∈ I.cycleAgents R ↔ i ∈ periodicPts (I.topChoice R) := by
  rw [cycleAgents, Finset.mem_filter]
  refine ⟨fun ⟨_, k, hk⟩ => mk_mem_periodicPts k.val.succ_pos hk, fun hi => ?_⟩
  have hpos := minimalPeriod_pos_of_mem_periodicPts hi
  have hle : minimalPeriod (I.topChoice R) i ≤ n :=
    (minimalPeriod_le_card (f := I.topChoice R) (x := i)).trans_eq (Fintype.card_fin n)
  have hk : (I.topChoice R)^[minimalPeriod (I.topChoice R) i - 1 + 1] i = i :=
    Nat.sub_add_cancel hpos ▸ iterate_minimalPeriod (f := I.topChoice R) (x := i)
  exact ⟨hk ▸ iterate_succ_apply' _ _ i ▸ topChoice_mem hR _, ⟨_, by omega⟩, hk⟩

/-- An agent on a cycle points to an agent on a cycle. -/
theorem topChoice_mem_cycleAgents {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ I.cycleAgents R) :
    I.topChoice R i ∈ I.cycleAgents R := by
  have hR : R.Nonempty := ⟨i, cycleAgents_subset R hi⟩
  rw [mem_cycleAgents hR] at hi ⊢
  exact (bijOn_periodicPts _).mapsTo hi

/-- No two agents on cycles point to the same house. -/
theorem topChoice_injOn_cycleAgents (R : Finset (Fin n)) :
    Set.InjOn (I.topChoice R) (I.cycleAgents R) := by
  intro a ha b hb hab
  have hR : R.Nonempty := ⟨a, cycleAgents_subset R ha⟩
  rw [Finset.mem_coe, mem_cycleAgents hR] at ha hb
  exact (bijOn_periodicPts _).injOn ha hb hab

/-- Every round removes some agent. -/
theorem cycleAgents_nonempty {R : Finset (Fin n)} (hR : R.Nonempty) :
    (I.cycleAgents R).Nonempty := by
  obtain ⟨i, -⟩ := id hR
  exact (Cslib.FunctionalGraph.exists_iterate_mem_periodicPts (I.topChoice R) i).elim
    fun _ ht => ⟨_, (mem_cycleAgents hR).2 ht⟩

theorem card_sdiff_cycleAgents_lt {R : Finset (Fin n)} (hR : R.Nonempty) :
    (R \ I.cycleAgents R).card < R.card :=
  Finset.card_lt_card (Finset.sdiff_ssubset (cycleAgents_subset R) (cycleAgents_nonempty hR))

/-! ### Cycle permutations and cycle-selection rules -/

/-- An allocation that maps a finite set `C` into itself maps it onto itself, so it sends no agent
outside `C` into `C`. -/
theorem mem_of_apply_mem {C : Finset (Fin n)} (ν : Allocation n)
    (hC : ∀ b ∈ C, ν b ∈ C) {a : Fin n} (ha : ν a ∈ C) : a ∈ C := by
  obtain ⟨b, hb, hba⟩ := ((Set.Finite.injOn_iff_bijOn_of_mapsTo (Finset.finite_toSet C) hC).1
    ν.injective.injOn).surjOn (Finset.mem_coe.2 ha)
  exact ν.injective hba ▸ hb

variable (I)

/-- Reallocation that trades along a `topChoice`-closed subset `C ⊆ I.cycleAgents R` and fixes all
agents outside `C`. -/
@[expose] def cyclePerm {R C : Finset (Fin n)} (hC : C ⊆ I.cycleAgents R)
    (hclosed : ∀ a ∈ C, I.topChoice R a ∈ C) : Allocation n :=
  StableMatching.permOfInjective (fun a => if a ∈ C then I.topChoice R a else a) <| by
    intro a b hab
    dsimp only at hab
    split_ifs at hab with ha hb hb
    · exact I.topChoice_injOn_cycleAgents R (hC ha) (hC hb) hab
    · exact absurd (hab ▸ hclosed a ha) hb
    · exact absurd (hab ▸ hclosed b hb) ha
    · exact hab

theorem cyclePerm_apply_of_mem {R C : Finset (Fin n)} (hC : C ⊆ I.cycleAgents R)
    (hclosed : ∀ a ∈ C, I.topChoice R a ∈ C) {a : Fin n} (ha : a ∈ C) :
    I.cyclePerm hC hclosed a = I.topChoice R a :=
  ite_eq_left ha

theorem cyclePerm_apply_of_notMem {R C : Finset (Fin n)} (hC : C ⊆ I.cycleAgents R)
    (hclosed : ∀ a ∈ C, I.topChoice R a ∈ C) {a : Fin n} (ha : a ∉ C) :
    I.cyclePerm hC hclosed a = a :=
  ite_eq_right ha

/-- A rule selecting, in every nonempty remaining submarket `R`, a nonempty subset of
`I.cycleAgents R` closed under `I.topChoice R` (for example, a single directed cycle or all
simultaneous cycles). -/
structure CycleSelector where
  /-- Agents on cycles selected to trade and exit from submarket `R`. -/
  select : Finset (Fin n) → Finset (Fin n)
  select_subset_cycleAgents : ∀ {R : Finset (Fin n)}, R.Nonempty → select R ⊆ I.cycleAgents R
  select_nonempty : ∀ {R : Finset (Fin n)}, R.Nonempty → (select R).Nonempty
  topChoice_mem_select :
    ∀ {R : Finset (Fin n)} {i : Fin n}, R.Nonempty → i ∈ select R →
      I.topChoice R i ∈ select R

namespace CycleSelector

variable {I} (sel : I.CycleSelector)

theorem select_subset {R : Finset (Fin n)} (hR : R.Nonempty) : sel.select R ⊆ R :=
  (sel.select_subset_cycleAgents hR).trans (I.cycleAgents_subset R)

theorem topChoice_injOn_select {R : Finset (Fin n)} (hR : R.Nonempty) :
    Set.InjOn (I.topChoice R) (sel.select R) :=
  (I.topChoice_injOn_cycleAgents R).mono (sel.select_subset_cycleAgents hR)

theorem card_sdiff_select_lt {R : Finset (Fin n)} (hR : R.Nonempty) :
    (R \ sel.select R).card < R.card :=
  Finset.card_lt_card (Finset.sdiff_ssubset (sel.select_subset hR) (sel.select_nonempty hR))

private theorem card_sdiff_select_le {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k + 1)
    (hR : R.Nonempty) : (R \ sel.select R).card ≤ k := by
  have := sel.card_sdiff_select_lt hR
  omega

/-- At most `k` steps of TTC driven by `sel` on remaining submarket `R`. -/
@[expose] def ttcRounds : ℕ → Finset (Fin n) → Fin n → Fin n
  | 0, _, i => i
  | k + 1, R, i =>
    if R.Nonempty then
      if i ∈ sel.select R then I.topChoice R i else ttcRounds k (R \ sel.select R) i
    else i

theorem ttcRounds_succ_of_mem {k : ℕ} {R : Finset (Fin n)} (hR : R.Nonempty) {i : Fin n}
    (hi : i ∈ sel.select R) : sel.ttcRounds (k + 1) R i = I.topChoice R i := by
  rw [ttcRounds, ite_eq_left hR, ite_eq_left hi]

theorem ttcRounds_succ_of_notMem {k : ℕ} {R : Finset (Fin n)} (hR : R.Nonempty) {i : Fin n}
    (hi : i ∉ sel.select R) :
    sel.ttcRounds (k + 1) R i = sel.ttcRounds k (R \ sel.select R) i := by
  rw [ttcRounds, ite_eq_left hR, ite_eq_right hi]

theorem ttcRounds_of_notMem {k : ℕ} {R : Finset (Fin n)} {i : Fin n} (hi : i ∉ R) :
    sel.ttcRounds k R i = i := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    by_cases hR : R.Nonempty
    · rw [sel.ttcRounds_succ_of_notMem hR fun h => hi (sel.select_subset hR h)]
      exact ih fun h => hi (Finset.sdiff_subset h)
    · rw [ttcRounds, ite_eq_right hR]

theorem ttcRounds_mem {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k) {i : Fin n} (hi : i ∈ R) :
    sel.ttcRounds k R i ∈ R := by
  induction k generalizing R with
  | zero => simp_all
  | succ k ih =>
    have hR : R.Nonempty := ⟨i, hi⟩
    by_cases hiS : i ∈ sel.select R
    · simpa only [sel.ttcRounds_succ_of_mem hR hiS] using I.topChoice_mem hR i
    · simpa only [sel.ttcRounds_succ_of_notMem hR hiS] using Finset.sdiff_subset
        (ih (sel.card_sdiff_select_le hk hR) (Finset.mem_sdiff.2 ⟨hi, hiS⟩))

theorem ttcRounds_injOn {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k) :
    Set.InjOn (sel.ttcRounds k R) R := by
  induction k generalizing R with
  | zero => simp_all
  | succ k ih =>
    intro a ha b hb hab
    have hR : R.Nonempty := ⟨a, ha⟩
    have hk' := sel.card_sdiff_select_le hk hR
    have hmem {x : Fin n} (hx : x ∈ R) (hxC : x ∉ sel.select R) :
        sel.ttcRounds k (R \ sel.select R) x ∉ sel.select R :=
      (Finset.mem_sdiff.1 (sel.ttcRounds_mem hk' (Finset.mem_sdiff.2 ⟨hx, hxC⟩))).2
    rw [ttcRounds, ttcRounds, ite_eq_left hR, ite_eq_left hR] at hab
    split_ifs at hab with hCa hCb hCb
    · exact sel.topChoice_injOn_select hR hCa hCb hab
    · exact absurd (hab ▸ sel.topChoice_mem_select hR hCa) (hmem hb hCb)
    · exact absurd (hab ▸ sel.topChoice_mem_select hR hCb) (hmem ha hCa)
    · exact ih hk' (Finset.mem_sdiff.2 ⟨ha, hCa⟩) (Finset.mem_sdiff.2 ⟨hb, hCb⟩) hab

theorem ttcRounds_injective {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k) :
    Injective (sel.ttcRounds k R) := by
  intro a b hab
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
  · exact sel.ttcRounds_injOn hk ha hb hab
  · exact absurd ((sel.ttcRounds_of_notMem hb ▸ hab) ▸ sel.ttcRounds_mem hk ha) hb
  · exact absurd ((sel.ttcRounds_of_notMem ha ▸ hab.symm) ▸ sel.ttcRounds_mem hk hb) ha
  · rwa [sel.ttcRounds_of_notMem ha, sel.ttcRounds_of_notMem hb] at hab

/-- The full allocation computed by `n` steps of `sel` starting from `Finset.univ`. -/
@[expose] def ttc : Allocation n :=
  StableMatching.permOfInjective (sel.ttcRounds n Finset.univ)
    (sel.ttcRounds_injective (by rw [Finset.card_univ, Fintype.card_fin]))

@[simp] theorem ttc_apply (i : Fin n) : sel.ttc i = sel.ttcRounds n Finset.univ i := rfl

private theorem eq_ttcRounds_of_le {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k)
    (ν : Allocation n) (S : Finset (Fin n)) (hSR : S ⊆ R) (hS : ∀ i ∈ S, ν i ∈ S)
    (hle : ∀ i ∈ S, I.rank i (ν i) ≤ I.rank i (sel.ttcRounds k R i)) :
    ∀ i ∈ S, ν i = sel.ttcRounds k R i := by
  induction k generalizing R S with
  | zero => simp_all
  | succ k ih =>
    intro i hi
    have hR : R.Nonempty := ⟨i, hSR hi⟩
    set C := sel.select R
    have hC (a : Fin n) (ha : a ∈ S) (haC : a ∈ C) : ν a = I.topChoice R a :=
      I.rank_injective a <| le_antisymm (sel.ttcRounds_succ_of_mem hR haC ▸ hle a ha)
        (rank_topChoice_le (hSR (hS a ha)) a)
    by_cases hiC : i ∈ C
    · rw [hC i hi hiC, sel.ttcRounds_succ_of_mem hR hiC]
    rw [sel.ttcRounds_succ_of_notMem hR hiC]
    have hmaps : ∀ a ∈ S ∩ C, ν a ∈ S ∩ C := fun a ha => by
      obtain ⟨haS, haC⟩ := Finset.mem_inter.1 ha
      exact Finset.mem_inter.2 ⟨hS a haS, hC a haS haC ▸ sel.topChoice_mem_select hR haC⟩
    refine ih (sel.card_sdiff_select_le hk hR) (S \ C) (Finset.sdiff_subset_sdiff hSR le_rfl)
      (fun a ha => ?_) (fun a ha => ?_) i (Finset.mem_sdiff.2 ⟨hi, hiC⟩)
    · obtain ⟨haS, haC⟩ := Finset.mem_sdiff.1 ha
      exact Finset.mem_sdiff.2 ⟨hS a haS, fun hνC =>
        haC (Finset.mem_inter.1 (mem_of_apply_mem ν hmaps (Finset.mem_inter.2 ⟨hS a haS, hνC⟩))).2⟩
    · exact sel.ttcRounds_succ_of_notMem hR (Finset.mem_sdiff.1 ha).2 ▸
        hle a (Finset.sdiff_subset ha)

/-- Any `CycleSelector` execution produces an allocation in the strict core. -/
theorem inStrictCore_ttc : I.InStrictCore sel.ttc := by
  rintro S ⟨ν, hS, hle, i, hi, hlt⟩
  exact lt_irrefl _ (sel.eq_ttcRounds_of_le (by simp) ν S (Finset.subset_univ S) hS hle i hi ▸ hlt)

end CycleSelector

/-! ### Simultaneous TTC rounds -/

/-- The canonical `CycleSelector` removing all simultaneous top-trading cycles `I.cycleAgents R`
in each round. -/
@[expose] def allCyclesSelector : I.CycleSelector where
  select := I.cycleAgents
  select_subset_cycleAgents _ := Finset.Subset.rfl
  select_nonempty hR := I.cycleAgents_nonempty hR
  topChoice_mem_select _ hi := I.topChoice_mem_cycleAgents hi

/-- At most `k` rounds of simultaneous top trading cycles on the remaining agents `R`: each agent
on a cycle of the pointer map receives the house it points to, and the rest continue with the
remaining houses. Agents outside `R` keep their own houses. -/
@[expose] def ttcRounds (k : ℕ) (R : Finset (Fin n)) (i : Fin n) : Fin n :=
  I.allCyclesSelector.ttcRounds k R i

/-- The top trading cycles allocation: `n` rounds of TTC starting from all agents. -/
@[expose] def ttc : Allocation n :=
  I.allCyclesSelector.ttc

theorem ttc_apply (i : Fin n) : I.ttc i = I.ttcRounds n Finset.univ i := rfl

variable {I}

/-- Agents that are no longer present keep their own houses. -/
theorem ttcRounds_of_notMem {k : ℕ} {R : Finset (Fin n)} {i : Fin n} (hi : i ∉ R) :
    I.ttcRounds k R i = i :=
  I.allCyclesSelector.ttcRounds_of_notMem hi

theorem ttcRounds_succ_of_mem {k : ℕ} {R : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ I.cycleAgents R) : I.ttcRounds (k + 1) R i = I.topChoice R i :=
  I.allCyclesSelector.ttcRounds_succ_of_mem ⟨i, cycleAgents_subset R hi⟩ hi

theorem ttcRounds_succ_of_notMem {k : ℕ} {R : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ I.cycleAgents R) :
    I.ttcRounds (k + 1) R i = I.ttcRounds k (R \ I.cycleAgents R) i := by
  by_cases hR : R.Nonempty
  · exact I.allCyclesSelector.ttcRounds_succ_of_notMem hR hi
  · rw [Finset.not_nonempty_iff_eq_empty.1 hR, Finset.empty_sdiff,
      ttcRounds_of_notMem (Finset.notMem_empty i), ttcRounds_of_notMem (Finset.notMem_empty i)]

theorem ttcPriceRounds_succ_of_mem {k : ℕ} {R : Finset (Fin n)} {h : Fin n}
    (hh : h ∈ I.cycleAgents R) : I.ttcPriceRounds (k + 1) R h = R.card :=
  ite_eq_left hh

theorem ttcPriceRounds_succ_of_notMem {k : ℕ} {R : Finset (Fin n)} {h : Fin n}
    (hh : h ∉ I.cycleAgents R) :
    I.ttcPriceRounds (k + 1) R h = I.ttcPriceRounds k (R \ I.cycleAgents R) h :=
  ite_eq_right hh

theorem ttcRounds_mem {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k) {i : Fin n} (hi : i ∈ R) :
    I.ttcRounds k R i ∈ R :=
  I.allCyclesSelector.ttcRounds_mem hk hi

theorem ttcRounds_injOn {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k) :
    Set.InjOn (I.ttcRounds k R) R :=
  I.allCyclesSelector.ttcRounds_injOn hk

variable (I)

theorem ttcRounds_injective {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k) :
    Injective (I.ttcRounds k R) :=
  I.allCyclesSelector.ttcRounds_injective hk

/-! ### The strict core -/

/-- The TTC allocation is in the strict core: no coalition weakly blocks it
([RothPostlewaite1977]; [SchummerVohra2007], Theorem 10.6). -/
theorem inStrictCore_ttc : I.InStrictCore I.ttc :=
  I.allCyclesSelector.inStrictCore_ttc

/-- The TTC allocation is in the core ([ShapleyScarf1974]; the existence half of
[Roughgarden2013CS364A], Lecture 9, Theorem 3.2). That theorem also claims uniqueness for this
strict-blocking core, which fails: see `CslibFrontierTests.HousingMarket`. -/
theorem inCore_ttc : I.InCore I.ttc := I.inStrictCore_ttc.inCore

/-- The TTC allocation is individually rational. -/
theorem isIndividuallyRational_ttc : I.IsIndividuallyRational I.ttc :=
  I.inStrictCore_ttc.isIndividuallyRational

/-- The TTC allocation is Pareto efficient. -/
theorem isParetoEfficient_ttc : I.IsParetoEfficient I.ttc :=
  I.inStrictCore_ttc.isParetoEfficient

variable {I}

/-- A strict-core allocation that maps a submarket `R` into itself agrees with TTC on `R`. -/
private theorem eq_ttcRounds_of_inStrictCore {μ : Allocation n} (hμ : I.InStrictCore μ) {k : ℕ}
    {R : Finset (Fin n)} (hk : R.card ≤ k) (hR : ∀ i ∈ R, μ i ∈ R) :
    ∀ i ∈ R, μ i = I.ttcRounds k R i := by
  induction k generalizing R with
  | zero => simp_all
  | succ k ih =>
    intro i hi
    have hk' := I.allCyclesSelector.card_sdiff_select_le hk ⟨i, hi⟩
    set C := I.cycleAgents R
    let ν : Allocation n :=
      I.cyclePerm (R := R) (C := C) Finset.Subset.rfl fun _ ha => topChoice_mem_cycleAgents ha
    have hνC : ∀ a ∈ C, ν a = I.topChoice R a := fun _ ha => I.cyclePerm_apply_of_mem _ _ ha
    -- unless `C` weakly blocks `μ`, every agent on a cycle gets its favourite house in `R`
    have hμC : ∀ a ∈ C, μ a = I.topChoice R a := fun a ha => by
      have hle : ∀ b ∈ C, I.rank b (I.topChoice R b) ≤ I.rank b (μ b) :=
        fun b hb => rank_topChoice_le (hR b (cycleAgents_subset R hb)) b
      by_contra hne
      exact hμ C ⟨ν, fun b hb => hνC b hb ▸ topChoice_mem_cycleAgents hb,
        fun b hb => hνC b hb ▸ hle b hb, a, ha, hνC a ha ▸
          lt_of_le_of_ne (hle a ha) fun h => hne (I.rank_injective a h).symm⟩
    by_cases hiC : i ∈ C
    · rw [hμC i hiC, ttcRounds_succ_of_mem hiC]
    rw [ttcRounds_succ_of_notMem hiC]
    -- `μ` maps `C` onto itself, hence `R \ C` into itself
    refine ih hk' (fun a ha => ?_) i (Finset.mem_sdiff.2 ⟨hi, hiC⟩)
    obtain ⟨haR, haC⟩ := Finset.mem_sdiff.1 ha
    exact Finset.mem_sdiff.2 ⟨hR a haR, fun hμa =>
      haC (mem_of_apply_mem μ (fun b hb => hμC b hb ▸ topChoice_mem_cycleAgents hb) hμa)⟩

/-- The TTC allocation is the only allocation in the strict core ([RothPostlewaite1977];
[SchummerVohra2007], Theorem 10.6). -/
theorem InStrictCore.eq_ttc {μ : Allocation n} (hμ : I.InStrictCore μ) : μ = I.ttc := by
  ext i
  rw [ttc_apply, eq_ttcRounds_of_inStrictCore hμ (k := n) (by simp)
    (fun _ _ => Finset.mem_univ _) i (Finset.mem_univ i)]

/-- **Cycle-selection order independence of TTC**: any `CycleSelector` execution yields the unique
strict-core allocation `I.ttc`. -/
theorem CycleSelector.ttc_eq_ttc (sel : I.CycleSelector) : sel.ttc = I.ttc :=
  sel.inStrictCore_ttc.eq_ttc

variable (I)

/-- The strict core consists of the TTC allocation alone. Uniqueness needs weak blocking: the
core, defined by strict blocking, can contain other allocations (see the test module
`CslibFrontierTests.HousingMarket`). -/
theorem inStrictCore_iff (μ : Allocation n) : I.InStrictCore μ ↔ μ = I.ttc :=
  ⟨InStrictCore.eq_ttc, fun h => h ▸ I.inStrictCore_ttc⟩

variable {I}

/-! ### Following pointers -/

/-- An agent `i` reached from house `h ∈ R` by following pointers in `R` receives a house it weakly
prefers to `h`. In particular (`m = 0`) TTC is individually rational on every submarket. -/
theorem rank_ttcRounds_le_of_iterate {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k)
    {i h : Fin n} (hh : h ∈ R) {m : ℕ} (hm : (I.topChoice R)^[m] h = i) :
    I.rank i (I.ttcRounds k R i) ≤ I.rank i h := by
  induction k generalizing R h m with
  | zero => simp_all
  | succ k ih =>
    have hR : R.Nonempty := ⟨h, hh⟩
    have hk' := I.allCyclesSelector.card_sdiff_select_le hk hR
    by_cases hiC : i ∈ I.cycleAgents R
    · rw [ttcRounds_succ_of_mem hiC]
      exact rank_topChoice_le hh i
    rw [ttcRounds_succ_of_notMem hiC]
    -- the path from `h` to `i` avoids the cycles, since the cycles are closed under pointers
    have hout (j : ℕ) (hj : j ≤ m) : (I.topChoice R)^[j] h ∉ I.cycleAgents R := fun hjC => by
      rw [← hm, ← Nat.sub_add_cancel hj, iterate_add_apply] at hiC
      exact hiC (Nat.rec hjC (fun _ ihl =>
        iterate_succ_apply' _ _ _ ▸ topChoice_mem_cycleAgents ihl) (m - j))
    -- so it is a path of pointers in the next round
    have hpath (j : ℕ) (hj : j ≤ m) :
        (I.topChoice (R \ I.cycleAgents R))^[j] h = (I.topChoice R)^[j] h := by
      induction j with
      | zero => rfl
      | succ j ihj =>
        rw [iterate_succ_apply', iterate_succ_apply', ihj (by omega)]
        exact topChoice_of_subset Finset.sdiff_subset
          (Finset.mem_sdiff.2 ⟨topChoice_mem hR _, iterate_succ_apply' (I.topChoice R) j h ▸
            hout _ hj⟩)
    exact ih hk' (Finset.mem_sdiff.2 ⟨hh, hout 0 (Nat.zero_le _)⟩) ((hpath m le_rfl).trans hm)

/-! ### Competitive prices -/

theorem ttcPriceRounds_le_card {k : ℕ} {R : Finset (Fin n)} (h : Fin n) :
    I.ttcPriceRounds k R h ≤ R.card := by
  induction k generalizing R with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases hh : h ∈ I.cycleAgents R
    · simp [ttcPriceRounds_succ_of_mem hh]
    · exact ttcPriceRounds_succ_of_notMem hh ▸ ih.trans (Finset.card_le_card Finset.sdiff_subset)

/-- Every agent receives its house in the round in which its own house leaves. -/
theorem ttcPriceRounds_ttcRounds {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k) {i : Fin n}
    (hi : i ∈ R) : I.ttcPriceRounds k R (I.ttcRounds k R i) = I.ttcPriceRounds k R i := by
  induction k generalizing R with
  | zero => simp_all
  | succ k ih =>
    have hk' : (R \ I.cycleAgents R).card ≤ k :=
      I.allCyclesSelector.card_sdiff_select_le hk ⟨i, hi⟩
    by_cases hiC : i ∈ I.cycleAgents R
    · rw [ttcRounds_succ_of_mem hiC, ttcPriceRounds_succ_of_mem (topChoice_mem_cycleAgents hiC),
        ttcPriceRounds_succ_of_mem hiC]
    · have hmem := ttcRounds_mem (I := I) hk' (Finset.mem_sdiff.2 ⟨hi, hiC⟩)
      rw [ttcRounds_succ_of_notMem hiC, ttcPriceRounds_succ_of_notMem (Finset.mem_sdiff.1 hmem).2,
        ttcPriceRounds_succ_of_notMem hiC]
      exact ih hk' (Finset.mem_sdiff.2 ⟨hi, hiC⟩)

/-- A house leaving no earlier than agent `i` is still available to `i` when `i` receives its
house. -/
theorem rank_ttcRounds_le_of_ttcPriceRounds_le {k : ℕ} {R : Finset (Fin n)} (hk : R.card ≤ k)
    {i h : Fin n} (hi : i ∈ R) (hh : h ∈ R)
    (hp : I.ttcPriceRounds k R h ≤ I.ttcPriceRounds k R i) :
    I.rank i (I.ttcRounds k R i) ≤ I.rank i h := by
  induction k generalizing R with
  | zero => simp_all
  | succ k ih =>
    have hR : R.Nonempty := ⟨i, hi⟩
    have hk' := I.allCyclesSelector.card_sdiff_select_le hk hR
    by_cases hiC : i ∈ I.cycleAgents R
    · exact ttcRounds_succ_of_mem hiC ▸ rank_topChoice_le hh i
    rw [ttcPriceRounds_succ_of_notMem hiC] at hp
    have hhC : h ∉ I.cycleAgents R := fun hhC =>
      not_lt_of_ge (ttcPriceRounds_succ_of_mem hhC ▸ hp) <|
        (ttcPriceRounds_le_card i).trans_lt (card_sdiff_cycleAgents_lt hR)
    rw [ttcPriceRounds_succ_of_notMem hhC] at hp
    exact ttcRounds_succ_of_notMem hiC ▸
      ih hk' (Finset.mem_sdiff.2 ⟨hi, hiC⟩) (Finset.mem_sdiff.2 ⟨hh, hhC⟩) hp

variable (I)

/-- The TTC allocation is competitive at the TTC prices: every agent's house costs as much as its
own, and it is the agent's favourite among the houses it can afford ([ShapleyScarf1974]). -/
theorem isCompetitive_ttc : I.IsCompetitive I.ttc I.ttcPrice := fun i =>
  ⟨(ttcPriceRounds_ttcRounds (by simp) (Finset.mem_univ i)).le, fun h =>
    rank_ttcRounds_le_of_ttcPriceRounds_le (by simp) (Finset.mem_univ i) (Finset.mem_univ h)⟩

variable {I} in
/-- An allocation that is competitive at some prices, in any linear order, is the TTC allocation:
competitive allocations are unique ([RothPostlewaite1977]). -/
theorem IsCompetitive.eq_ttc {α : Type*} [LinearOrder α] {μ : Allocation n} {p : Fin n → α}
    (h : I.IsCompetitive μ p) : μ = I.ttc :=
  h.inStrictCore.eq_ttc

/-- An allocation is competitive at some natural-number prices iff it is the TTC allocation. -/
theorem exists_isCompetitive_iff (μ : Allocation n) :
    (∃ p : Fin n → ℕ, I.IsCompetitive μ p) ↔ μ = I.ttc :=
  ⟨fun ⟨_, hp⟩ => hp.eq_ttc, fun h => ⟨I.ttcPrice, h ▸ I.isCompetitive_ttc⟩⟩

end Instance

end Cslib.Algorithms.Lean.HousingMarket
