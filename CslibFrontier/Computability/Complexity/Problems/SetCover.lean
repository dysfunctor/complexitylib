/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD

/-!
# Set Cover

Finite set systems (`Cslib.Complexity.SetSystem`) and weighted set systems
(`Cslib.Complexity.WeightedSetSystem`) over natural-number elements, encoded with binary
element labels and frame delimiters (`encSetSystem`, `encWeightedSetSystem`).

An unweighted instance `x : Cslib.Complexity.SetCoverInstance` belongs to
`Cslib.Complexity.SetCover` when at most `x.budget` sets from `x.system.sets` (selected by index
`Fin x.system.sets.length`) cover every element of `x.system.ground`. A weighted instance
`x : Cslib.Complexity.WeightedSetCoverInstance` belongs to `Cslib.Complexity.WeightedSetCover` when
a covering selection of sets has total weight at most `x.budget`. Both problems lie in `NP`
(`SetCover_mem_NP`, `WeightedSetCover_mem_NP`) via subset witnesses
(`Cslib.Complexity.mem_NP_of_subsetWitness`), and connect directly to the library's greedy
algorithm (`Cslib.Algorithms.Lean.SetCover.greedy`).

This set-system encoding is designed to be shared with related problems (`HittingSet` and
Karp's set-system problems).

## Main definitions

* `Cslib.Complexity.SetSystem`, `Cslib.Complexity.encSetSystem`: finite set systems and their
  binary-labeled encoding.
* `Cslib.Complexity.SetSystem.IsCover`, `Cslib.Complexity.SetSystem.optCoverSize`: covering
  predicates and minimum cover cardinality on coverable set systems.
* `Cslib.Complexity.SetCoverInstance`, `Cslib.Complexity.encSetCover`,
  `Cslib.Complexity.SetCover`: unweighted Set Cover instances, their encoding, and the decision
  problem.
* `Cslib.Complexity.WeightedSet`, `Cslib.Complexity.WeightedSetSystem`,
  `Cslib.Complexity.encWeightedSetSystem`, `Cslib.Complexity.WeightedSetCoverInstance`,
  `Cslib.Complexity.encWeightedSetCover`, `Cslib.Complexity.WeightedSetCover`: weighted set
  systems, minimum cover weight (`optCoverWeight`), and the weighted Set Cover decision problem.

## Main results

* `Cslib.Complexity.SetCover_mem_NP`, `Cslib.Complexity.WeightedSetCover_mem_NP`: membership in
  `NP`.
* `Cslib.Complexity.SetSystem.greedyIndices_isCover`,
  `Cslib.Complexity.SetSystem.greedyIndices_length_le_one_add_log`,
  `Cslib.Complexity.WeightedSetSystem.greedyIndices_isCover`,
  `Cslib.Complexity.WeightedSetSystem.greedyWeight_le_one_add_log`: bridge to the greedy algorithm.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Unweighted set systems -/

/-- A finite set system over natural-number elements: a ground list `ground` together with a list
of candidate subsets `sets`. Duplicates in `ground` or a candidate set are harmless, while distinct
indices in `S.sets` are kept distinct. -/
structure SetSystem where
  /-- Elements of the ground set that must be covered. -/
  ground : List ℕ
  /-- Candidate subsets available for covering `ground`. -/
  sets : List (List ℕ)
  deriving DecidableEq, Repr

/-- Framed binary encoding of a list of natural-number subsets. -/
abbrev encNatSetList : List (List ℕ) ↪ List Bool := encList (encList encNat)

/-- Framed encoding of a `SetSystem` with binary element labels. -/
enc_structure encSetSystem : SetSystem where
  ground : (encList encNat),
  sets : encNatSetList

attribute [fun_prop] encSetSystem_ground_polyTime encSetSystem_sets_polyTime
  encSetSystem_mk_polyTime

/-- An instance `(system, budget)` of unweighted **Set Cover**: a finite set system `system`
together with a cardinality budget `budget`. -/
@[ext]
structure SetCoverInstance where
  /-- The finite set system whose ground set is to be covered. -/
  system : SetSystem
  /-- The maximum number of sets allowed in the cover. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Framed `encSetSystem` followed by binary `encNat`, encoding `SetCoverInstance`. -/
enc_structure encSetCover : SetCoverInstance where
  system : encSetSystem,
  budget : encNat

attribute [fun_prop] encSetCover_system_polyTime encSetCover_budget_polyTime
  encSetCover_mk_polyTime

namespace SetSystem

/-- A selection of indices `C` covers `S` when every element of `S.ground` belongs to `S.sets[i]`
for some `i ∈ C`. -/
@[expose] def IsCover (S : SetSystem) (C : Finset (Fin S.sets.length)) : Prop :=
  ∀ u ∈ S.ground, ∃ i ∈ C, u ∈ S.sets[i]

/-- A set system is coverable when some finite index selection covers its ground set. -/
@[expose] def Coverable (S : SetSystem) : Prop :=
  ∃ C : Finset (Fin S.sets.length), S.IsCover C

/-- Boolean test for whether every element of `S.ground` appears in at least one candidate set. -/
@[expose] def coverableBool (S : SetSystem) : Bool :=
  S.ground.all fun u => S.sets.any fun A => decide (u ∈ A)

theorem coverableBool_eq_true_iff (S : SetSystem) : S.coverableBool = true ↔ S.Coverable := by
  simp only [coverableBool, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Coverable,
    IsCover]
  constructor
  · intro h
    refine ⟨Finset.univ, fun u hu => ?_⟩
    obtain ⟨A, hA, huA⟩ := h u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hA
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, huA⟩
  · rintro ⟨C, hC⟩ u hu
    obtain ⟨i, -, hui⟩ := hC u hu
    exact ⟨S.sets[i], List.getElem_mem i.isLt, hui⟩

@[fun_prop] theorem computableInPolyTime_coverableBool :
    ComputableInPolyTime coverableBool encSetSystem encBool := by
  fun_prop [coverableBool]

/-- Boolean check that a list `I` of natural-number indices specifies a valid cover of `S`. -/
@[expose] def isCoverList (S : SetSystem) (I : List ℕ) : Bool :=
  I.all (fun i => decide (i < S.sets.length)) &&
    S.ground.all fun u => I.any fun i => decide (u ∈ S.sets.getD i [])

theorem isCoverList_eq_true_iff (S : SetSystem) (I : List ℕ) :
    S.isCoverList I = true ↔
      (∀ i ∈ I, i < S.sets.length) ∧
        ∀ u ∈ S.ground, ∃ i ∈ I, ∃ hi : i < S.sets.length, u ∈ S.sets[i]'hi := by
  simp only [isCoverList, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hbound, hcov⟩
    refine ⟨hbound, fun u hu => ?_⟩
    obtain ⟨i, hiI, hui⟩ := hcov u hu
    have hi := hbound i hiI
    rw [List.getD_eq_getElem _ _ hi] at hui
    exact ⟨i, hiI, hi, hui⟩
  · rintro ⟨hbound, hcov⟩
    refine ⟨hbound, fun u hu => ?_⟩
    obtain ⟨i, hiI, hi, hui⟩ := hcov u hu
    exact ⟨i, hiI, by rwa [List.getD_eq_getElem _ _ hi]⟩

private theorem isCoverList_toFinset_iff (S : SetSystem) {I : List ℕ}
    (hI : ∀ i ∈ I, i < S.sets.length) :
    S.isCoverList I = true ↔
      S.IsCover (Finset.univ.filter fun i : Fin S.sets.length => (i : ℕ) ∈ I.toFinset) := by
  rw [isCoverList_eq_true_iff]
  refine ⟨fun ⟨_, hcov⟩ u hu => ?_, fun hcov => ⟨hI, fun u hu => ?_⟩⟩
  · obtain ⟨i, hiI, hi, hui⟩ := hcov u hu
    exact ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 hiI⟩, hui⟩
  · obtain ⟨i, hiC, hui⟩ := hcov u hu
    exact ⟨i, List.mem_toFinset.1 (Finset.mem_filter.1 hiC).2, i.isLt, hui⟩

@[fun_prop] theorem computableInPolyTime_isCoverList :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => p.1.isCoverList p.2)
      (encProd encSetSystem (encList encUnary)) encBool := by
  fun_prop [isCoverList]

/-- The minimum number of sets needed to cover `S` when `S.Coverable` holds (and `0` otherwise). -/
noncomputable def optCoverSize (S : SetSystem) : ℕ :=
  open Classical in
  if h : S.Coverable then
    Nat.find (⟨S.sets.length, h.choose, h.choose_spec,
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)⟩ :
      ∃ n : ℕ, ∃ C : Finset (Fin S.sets.length), S.IsCover C ∧ C.card ≤ n)
  else 0

theorem optCoverSize_le {S : SetSystem} {C : Finset (Fin S.sets.length)} (hC : S.IsCover C) :
    S.optCoverSize ≤ C.card := by
  classical
  have hS : S.Coverable := ⟨C, hC⟩
  rw [optCoverSize]
  split_ifs
  exact Nat.find_min' _ ⟨C, hC, le_rfl⟩

theorem optCoverSize_eq_zero_of_not_coverable {S : SetSystem} (hS : ¬ S.Coverable) :
    S.optCoverSize = 0 := by
  classical
  rw [optCoverSize]
  split_ifs
  rfl

theorem exists_isCover_optCoverSize {S : SetSystem} (hS : S.Coverable) :
    ∃ C : Finset (Fin S.sets.length), S.IsCover C ∧ C.card = S.optCoverSize := by
  classical
  rw [optCoverSize]
  split_ifs
  generalize_proofs h
  obtain ⟨C, hC, hcard⟩ := Nat.find_spec h
  exact ⟨C, hC, le_antisymm hcard (Nat.find_min' h ⟨C, hC, le_rfl⟩)⟩

theorem optCoverSize_le_iff {S : SetSystem} (hS : S.Coverable) {k : ℕ} :
    S.optCoverSize ≤ k ↔ ∃ C : Finset (Fin S.sets.length), S.IsCover C ∧ C.card ≤ k := by
  refine ⟨fun h => ?_, fun ⟨C, hC, hk⟩ => (optCoverSize_le hC).trans hk⟩
  obtain ⟨C, hC, hcard⟩ := exists_isCover_optCoverSize hS
  exact ⟨C, hC, hcard ▸ h⟩

theorem le_optCoverSize_iff {S : SetSystem} (hS : S.Coverable) {k : ℕ} :
    k ≤ S.optCoverSize ↔ ∀ C : Finset (Fin S.sets.length), S.IsCover C → k ≤ C.card := by
  refine ⟨fun hk C hC => hk.trans (optCoverSize_le hC), fun h => ?_⟩
  obtain ⟨C, hC, hcard⟩ := exists_isCover_optCoverSize hS
  rw [← hcard]
  exact h C hC

/-- Indices chosen by `Cslib.Algorithms.Lean.SetCover.greedy` on `S` with unit weights. -/
@[expose] noncomputable def greedyIndices (S : SetSystem) : List (Fin S.sets.length) :=
  Cslib.Algorithms.Lean.SetCover.greedy (fun i : Fin S.sets.length => S.sets[i].toFinset)
    (fun _ => (1 : ℝ)) (List.finRange S.sets.length) S.ground.toFinset

theorem greedyIndices_isCover {S : SetSystem} (hS : S.Coverable) :
    S.IsCover S.greedyIndices.toFinset := by
  intro u hu
  have hcov := Cslib.Algorithms.Lean.SetCover.greedy_covers
    (S := fun i : Fin S.sets.length => S.sets[i].toFinset)
    (w := fun _ => (1 : ℝ)) (J := List.finRange S.sets.length) (U := S.ground.toFinset)
    (fun a ha => by
      obtain ⟨C, hC⟩ := hS
      obtain ⟨i, -, hui⟩ := hC a (List.mem_toFinset.1 ha)
      exact ⟨i, List.mem_finRange i, List.mem_toFinset.2 hui⟩)
    u (List.mem_toFinset.2 hu)
  obtain ⟨i, hi, hui⟩ := hcov
  exact ⟨i, List.mem_toFinset.2 hi, List.mem_toFinset.1 hui⟩

theorem greedyIndices_length_le_one_add_log {S : SetSystem} (hS : S.Coverable)
    (hground : S.ground ≠ []) :
    (S.greedyIndices.length : ℝ) ≤ (1 + Real.log S.ground.toFinset.card) * S.optCoverSize := by
  obtain ⟨C, hC, hcard⟩ := exists_isCover_optCoverSize hS
  have hcard_pos : 1 ≤ S.ground.toFinset.card := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil S.ground hground
    exact Finset.card_pos.2 ⟨a, List.mem_toFinset.2 ha⟩
  have h := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul
    (S := fun i : Fin S.sets.length => S.sets[i].toFinset) (w := fun _ => (1 : ℝ))
    (J := List.finRange S.sets.length) (U := S.ground.toFinset) (C := C)
    (d := S.ground.toFinset.card) hcard_pos (fun _ _ => zero_le_one)
    (fun j _ => List.mem_finRange j)
    (fun a ha => by
      obtain ⟨i, hi, hai⟩ := hC a (List.mem_toFinset.1 ha)
      exact ⟨i, hi, List.mem_toFinset.2 hai⟩)
    (fun j _ => Finset.card_le_card Finset.inter_subset_right)
  simpa only [greedyIndices, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
    Finset.sum_const, ← hcard] using h

end SetSystem

/-- **Unweighted Set Cover**: instances `x` such that at most `x.budget` candidate sets in
`x.system` cover `x.system.ground`. -/
@[expose] def SetCover : Set SetCoverInstance :=
  {x | ∃ C : Finset (Fin x.system.sets.length), x.system.IsCover C ∧ C.card ≤ x.budget}

theorem mem_SetCover_iff {x : SetCoverInstance} :
    x ∈ SetCover ↔
      ∃ C : Finset (Fin x.system.sets.length), x.system.IsCover C ∧ C.card ≤ x.budget :=
  Iff.rfl

theorem mem_SetCover_iff_optCoverSize {x : SetCoverInstance} :
    x ∈ SetCover ↔ x.system.Coverable ∧ x.system.optCoverSize ≤ x.budget := by
  refine ⟨fun ⟨C, hC, hk⟩ => ⟨⟨C, hC⟩, (SetSystem.optCoverSize_le hC).trans hk⟩,
    fun ⟨hS, hk⟩ => (SetSystem.optCoverSize_le_iff hS).1 hk⟩

theorem card_filter_mem_le_card {n : ℕ} (I : Finset ℕ) :
    (Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ I).card ≤ I.card :=
  Finset.card_le_card_of_injOn Fin.val
    (fun _ hi => (Finset.mem_filter.1 hi).2) (fun _ _ _ _ h => Fin.ext h)

private theorem filter_image_val_eq {n : ℕ} (C : Finset (Fin n)) :
    Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ C.image Fin.val) = C := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨fun ⟨j, hj, hij⟩ => Fin.ext hij ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem exists_fin_witness_iff {n : ℕ} {C_pred : Finset (Fin n) → Prop}
    {I_pred : Finset ℕ → Prop}
    (h_fwd : ∀ C, C_pred C → I_pred (C.image Fin.val))
    (h_bwd : ∀ I, (∀ v ∈ I, v ∈ List.range n) → I_pred I →
      C_pred (Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ I)) :
    (∃ C, C_pred C) ↔
      ∃ I : Finset ℕ, (∀ v ∈ I, v ∈ List.range n) ∧ I_pred I := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C.image Fin.val, fun x hx => ?_, h_fwd C hC⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact List.mem_range.2 i.isLt
  · rintro ⟨I, hmem, hI⟩
    exact ⟨_, h_bwd I hmem hI⟩

/-- Unweighted Set Cover is in `NP` via subset witnesses over `List.range x.system.sets.length`. -/
theorem SetCover_mem_NP : SetCover ∈ NP encSetCover := by
  let vs : SetCoverInstance → List ℕ := fun x => List.range x.system.sets.length
  let check : SetCoverInstance × List ℕ → Bool := fun q =>
    decide (q.2.length ≤ q.1.budget) && q.1.system.isCoverList q.2
  have hvs : ComputableInPolyTime vs encSetCover (encList encUnary) := by fun_prop
  have hcheck : ComputableInPolyTime check
      (encProd encSetCover (encList encUnary)) encBool := by fun_prop
  let P : SetCoverInstance → Finset ℕ → Prop := fun x I =>
    x.system.IsCover (Finset.univ.filter fun i : Fin x.system.sets.length => (i : ℕ) ∈ I) ∧
      I.card ≤ x.budget
  have hP : ∀ (x : SetCoverInstance) (l : List ℕ), l.Nodup → (∀ i ∈ l, i ∈ vs x) →
      (check (x, l) = true ↔ P x l.toFinset) := by
    intro x l hnd hmem
    have hlt : ∀ i ∈ l, i < x.system.sets.length := fun i hi => List.mem_range.1 (hmem i hi)
    simp only [check, P, Bool.and_eq_true, decide_eq_true_eq,
      SetSystem.isCoverList_toFinset_iff x.system hlt, List.toFinset_card_of_nodup hnd, and_comm]
  have hmem := mem_NP_of_subsetWitness (encγ := encUnary) (P := P) hvs hcheck hP
  have hEq : SetCover = {x | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ vs x) ∧ P x S} := by
    ext ⟨S, k⟩
    exact exists_fin_witness_iff
      (fun C ⟨hcov, hcard⟩ => ⟨by rwa [filter_image_val_eq], Finset.card_image_le.trans hcard⟩)
      (fun I _ ⟨hcov, hcard⟩ => ⟨hcov, (card_filter_mem_le_card I).trans hcard⟩)
  rwa [hEq]

/-! ### Weighted set systems -/

/-- A candidate subset together with its nonnegative integer weight. -/
structure WeightedSet where
  /-- Elements contained in this candidate subset. -/
  elements : List ℕ
  /-- Weight incurred when selecting this subset. -/
  weight : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of a `WeightedSet` with binary elements and binary weight. -/
enc_structure encWeightedSet : WeightedSet where
  elements : (encList encNat),
  weight : encNat

attribute [fun_prop] encWeightedSet_elements_polyTime encWeightedSet_weight_polyTime
  encWeightedSet_mk_polyTime

/-- A finite weighted set system over natural-number elements. -/
structure WeightedSetSystem where
  /-- Elements of the ground set that must be covered. -/
  ground : List ℕ
  /-- Weighted candidate subsets available for covering `ground`. -/
  sets : List WeightedSet
  deriving DecidableEq, Repr

/-- Framed encoding of a `WeightedSetSystem`. -/
enc_structure encWeightedSetSystem : WeightedSetSystem where
  ground : (encList encNat),
  sets : (encList encWeightedSet)

attribute [fun_prop] encWeightedSetSystem_ground_polyTime encWeightedSetSystem_sets_polyTime
  encWeightedSetSystem_mk_polyTime

/-- An instance `(system, budget)` of **Weighted Set Cover**: a finite weighted set system
`system` together with a total-weight budget `budget`. -/
@[ext]
structure WeightedSetCoverInstance where
  /-- The finite weighted set system whose ground set is to be covered. -/
  system : WeightedSetSystem
  /-- The maximum total weight allowed in the cover. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Framed `encWeightedSetSystem` followed by binary `encNat`, encoding
`WeightedSetCoverInstance`. -/
enc_structure encWeightedSetCover : WeightedSetCoverInstance where
  system : encWeightedSetSystem,
  budget : encNat

attribute [fun_prop] encWeightedSetCover_system_polyTime encWeightedSetCover_budget_polyTime
  encWeightedSetCover_mk_polyTime

namespace WeightedSetSystem

/-- Forget the weights of a `WeightedSetSystem` to obtain an unweighted `SetSystem`. -/
@[expose] def toSetSystem (W : WeightedSetSystem) : SetSystem :=
  ⟨W.ground, W.sets.map WeightedSet.elements⟩

@[fun_prop] theorem computableInPolyTime_toSetSystem :
    ComputableInPolyTime toSetSystem encWeightedSetSystem encSetSystem := by
  fun_prop [toSetSystem]

/-- A selection of indices `C` covers `W` when every element of `W.ground` belongs to
`W.sets[i].elements` for some `i ∈ C`. -/
@[expose] def IsCover (W : WeightedSetSystem) (C : Finset (Fin W.sets.length)) : Prop :=
  ∀ u ∈ W.ground, ∃ i ∈ C, u ∈ W.sets[i].elements

/-- A weighted set system is coverable when some finite index selection covers its ground set. -/
@[expose] def Coverable (W : WeightedSetSystem) : Prop :=
  ∃ C : Finset (Fin W.sets.length), W.IsCover C

/-- Total weight of a selection `C` of sets in `W`. -/
@[expose] def coverWeight (W : WeightedSetSystem) (C : Finset (Fin W.sets.length)) : ℕ :=
  ∑ i ∈ C, W.sets[i].weight

theorem isCover_toSetSystem_iff (W : WeightedSetSystem) (C : Finset (Fin W.sets.length)) :
    W.toSetSystem.IsCover (C.map ⟨fun i : Fin W.sets.length =>
        (⟨i.val, by simp [toSetSystem]⟩ : Fin W.toSetSystem.sets.length),
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin W.toSetSystem.sets.length → ℕ) h)⟩) ↔
      W.IsCover C := by
  constructor
  · intro h u hu
    obtain ⟨j, hj, huj⟩ := h u hu
    obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 hj
    have huv : u ∈ W.toSetSystem.sets[(j : ℕ)]'j.isLt := huj
    simp only [toSetSystem, List.getElem_map] at huv
    have hij' : (i : ℕ) = (j : ℕ) := congrArg Fin.val hij
    refine ⟨i, hi, ?_⟩
    simpa [hij'] using huv
  · intro h u hu
    obtain ⟨i, hi, hui⟩ := h u hu
    refine ⟨⟨i.val, by simp [toSetSystem]⟩, Finset.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩
    simpa [toSetSystem] using hui

theorem coverable_iff_toSetSystem (W : WeightedSetSystem) :
    W.Coverable ↔ W.toSetSystem.Coverable := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨_, (isCover_toSetSystem_iff W C).2 hC⟩
  · rintro ⟨C, hC⟩
    refine ⟨Finset.univ.filter (fun i : Fin W.sets.length =>
      (⟨i.val, by simp [toSetSystem]⟩ : Fin W.toSetSystem.sets.length) ∈ C), fun u hu => ?_⟩
    obtain ⟨j, hjC, huj⟩ := hC u hu
    have hj : j.val < W.sets.length := by simpa [toSetSystem] using j.isLt
    have h0 : u ∈ (W.sets.map WeightedSet.elements)[j.val]'(by simpa [toSetSystem] using j.isLt) :=
      huj
    rw [List.getElem_map] at h0
    exact ⟨⟨j.val, hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjC⟩, h0⟩

/-- Boolean test for whether `W` is coverable. -/
@[expose] def coverableBool (W : WeightedSetSystem) : Bool :=
  W.toSetSystem.coverableBool

theorem coverableBool_eq_true_iff (W : WeightedSetSystem) :
    W.coverableBool = true ↔ W.Coverable := by
  rw [coverableBool, SetSystem.coverableBool_eq_true_iff, ← coverable_iff_toSetSystem]

@[fun_prop] theorem computableInPolyTime_coverableBool :
    ComputableInPolyTime coverableBool encWeightedSetSystem encBool :=
  SetSystem.computableInPolyTime_coverableBool.comp computableInPolyTime_toSetSystem

/-- Minimum weight of a cover of `W` when `W.Coverable` holds (and `0` otherwise). -/
noncomputable def optCoverWeight (W : WeightedSetSystem) : ℕ :=
  open Classical in
  if h : W.Coverable then
    Nat.find (⟨W.coverWeight h.choose, h.choose, h.choose_spec, le_rfl⟩ :
      ∃ w : ℕ, ∃ C : Finset (Fin W.sets.length), W.IsCover C ∧ W.coverWeight C ≤ w)
  else 0

theorem optCoverWeight_le {W : WeightedSetSystem} {C : Finset (Fin W.sets.length)}
    (hC : W.IsCover C) : W.optCoverWeight ≤ W.coverWeight C := by
  classical
  have hW : W.Coverable := ⟨C, hC⟩
  rw [optCoverWeight]
  split_ifs
  exact Nat.find_min' _ ⟨C, hC, le_rfl⟩

theorem optCoverWeight_eq_zero_of_not_coverable {W : WeightedSetSystem} (hW : ¬ W.Coverable) :
    W.optCoverWeight = 0 := by
  classical
  rw [optCoverWeight]
  split_ifs
  rfl

theorem exists_isCover_optCoverWeight {W : WeightedSetSystem} (hW : W.Coverable) :
    ∃ C : Finset (Fin W.sets.length), W.IsCover C ∧ W.coverWeight C = W.optCoverWeight := by
  classical
  rw [optCoverWeight]
  split_ifs
  generalize_proofs h
  obtain ⟨C, hC, hwt⟩ := Nat.find_spec h
  exact ⟨C, hC, le_antisymm hwt (Nat.find_min' h ⟨C, hC, le_rfl⟩)⟩

theorem optCoverWeight_le_iff {W : WeightedSetSystem} (hW : W.Coverable) {k : ℕ} :
    W.optCoverWeight ≤ k ↔
      ∃ C : Finset (Fin W.sets.length), W.IsCover C ∧ W.coverWeight C ≤ k := by
  refine ⟨fun h => ?_, fun ⟨C, hC, hk⟩ => (optCoverWeight_le hC).trans hk⟩
  obtain ⟨C, hC, hwt⟩ := exists_isCover_optCoverWeight hW
  exact ⟨C, hC, hwt ▸ h⟩

theorem le_optCoverWeight_iff {W : WeightedSetSystem} (hW : W.Coverable) {k : ℕ} :
    k ≤ W.optCoverWeight ↔
      ∀ C : Finset (Fin W.sets.length), W.IsCover C → k ≤ W.coverWeight C := by
  refine ⟨fun hk C hC => hk.trans (optCoverWeight_le hC), fun h => ?_⟩
  obtain ⟨C, hC, hwt⟩ := exists_isCover_optCoverWeight hW
  rw [← hwt]
  exact h C hC

/-- Indices chosen by `Cslib.Algorithms.Lean.SetCover.greedy` on `W`. -/
@[expose] noncomputable def greedyIndices (W : WeightedSetSystem) : List (Fin W.sets.length) :=
  Cslib.Algorithms.Lean.SetCover.greedy (fun i : Fin W.sets.length => W.sets[i].elements.toFinset)
    (fun i => (W.sets[i].weight : ℝ)) (List.finRange W.sets.length) W.ground.toFinset

theorem greedyIndices_isCover {W : WeightedSetSystem} (hW : W.Coverable) :
    W.IsCover W.greedyIndices.toFinset := by
  intro u hu
  have hcov := Cslib.Algorithms.Lean.SetCover.greedy_covers
    (S := fun i : Fin W.sets.length => W.sets[i].elements.toFinset)
    (w := fun i => (W.sets[i].weight : ℝ)) (J := List.finRange W.sets.length)
    (U := W.ground.toFinset)
    (fun a ha => by
      obtain ⟨C, hC⟩ := hW
      obtain ⟨i, -, hui⟩ := hC a (List.mem_toFinset.1 ha)
      exact ⟨i, List.mem_finRange i, List.mem_toFinset.2 hui⟩)
    u (List.mem_toFinset.2 hu)
  obtain ⟨i, hi, hui⟩ := hcov
  exact ⟨i, List.mem_toFinset.2 hi, List.mem_toFinset.1 hui⟩

theorem greedyWeight_le_one_add_log {W : WeightedSetSystem} (hW : W.Coverable)
    (hground : W.ground ≠ []) :
    (W.coverWeight W.greedyIndices.toFinset : ℝ) ≤
      (1 + Real.log W.ground.toFinset.card) * W.optCoverWeight := by
  obtain ⟨C, hC, hwt⟩ := exists_isCover_optCoverWeight hW
  have hcard_pos : 1 ≤ W.ground.toFinset.card := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil W.ground hground
    exact Finset.card_pos.2 ⟨a, List.mem_toFinset.2 ha⟩
  have h := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul
    (S := fun i : Fin W.sets.length => W.sets[i].elements.toFinset)
    (w := fun i => (W.sets[i].weight : ℝ))
    (J := List.finRange W.sets.length) (U := W.ground.toFinset) (C := C)
    (d := W.ground.toFinset.card) hcard_pos (fun i _ => Nat.cast_nonneg _)
    (fun j _ => List.mem_finRange j)
    (fun a ha => by
      obtain ⟨i, hi, hai⟩ := hC a (List.mem_toFinset.1 ha)
      exact ⟨i, hi, List.mem_toFinset.2 hai⟩)
    (fun j _ => Finset.card_le_card Finset.inter_subset_right)
  have hnd : W.greedyIndices.Nodup := Cslib.Algorithms.Lean.SetCover.nodup_greedy
  have hsum : (W.greedyIndices.map fun i => (W.sets[i].weight : ℝ)).sum =
      (W.coverWeight W.greedyIndices.toFinset : ℝ) := by
    rw [coverWeight, Nat.cast_sum, ← List.sum_toFinset _ hnd]
  change (W.greedyIndices.map fun i => (W.sets[i].weight : ℝ)).sum ≤ _ at h
  rw [← hsum]
  refine h.trans (le_of_eq ?_)
  rw [← hwt, coverWeight, Nat.cast_sum]

end WeightedSetSystem

/-- **Weighted Set Cover**: instances `x` admitting a cover of `x.system.ground` of total weight
at most `x.budget`. -/
@[expose] def WeightedSetCover : Set WeightedSetCoverInstance :=
  {x | ∃ C : Finset (Fin x.system.sets.length), x.system.IsCover C ∧
    x.system.coverWeight C ≤ x.budget}

theorem mem_WeightedSetCover_iff {x : WeightedSetCoverInstance} :
    x ∈ WeightedSetCover ↔
      ∃ C : Finset (Fin x.system.sets.length), x.system.IsCover C ∧
        x.system.coverWeight C ≤ x.budget :=
  Iff.rfl

theorem mem_WeightedSetCover_iff_optCoverWeight {x : WeightedSetCoverInstance} :
    x ∈ WeightedSetCover ↔ x.system.Coverable ∧ x.system.optCoverWeight ≤ x.budget := by
  refine ⟨fun ⟨C, hC, hk⟩ => ⟨⟨C, hC⟩, (WeightedSetSystem.optCoverWeight_le hC).trans hk⟩,
    fun ⟨hW, hk⟩ => (WeightedSetSystem.optCoverWeight_le_iff hW).1 hk⟩

private theorem sum_weight_eq_coverWeight (W : WeightedSetSystem) {l : List ℕ} (hnd : l.Nodup)
    (hlt : ∀ i ∈ l, i < W.sets.length) :
    (l.map fun i => (W.sets.getD i ⟨[], 0⟩).weight).sum =
      W.coverWeight (Finset.univ.filter fun i : Fin W.sets.length => (i : ℕ) ∈ l.toFinset) := by
  rw [WeightedSetSystem.coverWeight, ← List.sum_toFinset _ hnd]
  symm
  refine Finset.sum_bij (fun i _ => (i : ℕ))
    (fun i hi => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi)
    (fun i _ j _ hij => Fin.ext hij)
    (fun x hx => by
      have hx' := List.mem_toFinset.1 hx
      exact ⟨⟨x, hlt x hx'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    (fun i _ => by
      simp only [List.getD_eq_getElem _ _ i.isLt]
      rfl)

private theorem toSetSystem_isCover_filter_iff (W : WeightedSetSystem) (I : Finset ℕ) :
    W.toSetSystem.IsCover (Finset.univ.filter fun i : Fin W.toSetSystem.sets.length =>
      (i : ℕ) ∈ I) ↔
      W.IsCover (Finset.univ.filter fun i : Fin W.sets.length => (i : ℕ) ∈ I) := by
  constructor
  · intro h u hu
    obtain ⟨i, hi, hui⟩ := h u hu
    have hiI : (i : ℕ) ∈ I := (Finset.mem_filter.1 hi).2
    have hi' : i.val < W.sets.length := by simpa [WeightedSetSystem.toSetSystem] using i.isLt
    have h0 : u ∈ (W.sets.map WeightedSet.elements)[i.val]'(by
        simpa [WeightedSetSystem.toSetSystem] using i.isLt) := hui
    rw [List.getElem_map] at h0
    exact ⟨⟨i.val, hi'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiI⟩, h0⟩
  · intro h u hu
    obtain ⟨i, hi, hui⟩ := h u hu
    have hiI : (i : ℕ) ∈ I := (Finset.mem_filter.1 hi).2
    refine ⟨⟨i.val, by simp [WeightedSetSystem.toSetSystem, i.isLt]⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hiI⟩, ?_⟩
    simpa [WeightedSetSystem.toSetSystem] using hui

/-- Weighted Set Cover is in `NP` via subset witnesses over `List.range x.system.sets.length`. -/
theorem WeightedSetCover_mem_NP : WeightedSetCover ∈ NP encWeightedSetCover := by
  let vs : WeightedSetCoverInstance → List ℕ := fun x => List.range x.system.sets.length
  let check : WeightedSetCoverInstance × List ℕ → Bool := fun q =>
    decide ((q.2.map fun i => (q.1.system.sets.getD i ⟨[], 0⟩).weight).sum ≤ q.1.budget) &&
      q.1.system.toSetSystem.isCoverList q.2
  have hvs : ComputableInPolyTime vs encWeightedSetCover (encList encUnary) := by fun_prop
  have hcheck : ComputableInPolyTime check
      (encProd encWeightedSetCover (encList encUnary)) encBool := by fun_prop
  let P : WeightedSetCoverInstance → Finset ℕ → Prop := fun x I =>
    x.system.IsCover (Finset.univ.filter fun i : Fin x.system.sets.length => (i : ℕ) ∈ I) ∧
      x.system.coverWeight (Finset.univ.filter fun i : Fin x.system.sets.length => (i : ℕ) ∈ I) ≤
        x.budget
  have hP : ∀ (x : WeightedSetCoverInstance) (l : List ℕ), l.Nodup → (∀ i ∈ l, i ∈ vs x) →
      (check (x, l) = true ↔ P x l.toFinset) := by
    intro x l hnd hmem
    have hlt : ∀ i ∈ l, i < x.system.sets.length := fun i hi => List.mem_range.1 (hmem i hi)
    have hlt' : ∀ i ∈ l, i < x.system.toSetSystem.sets.length := fun i hi => by
      simpa [WeightedSetSystem.toSetSystem] using hlt i hi
    simp only [check, P, Bool.and_eq_true, decide_eq_true_eq,
      SetSystem.isCoverList_toFinset_iff x.system.toSetSystem hlt',
      sum_weight_eq_coverWeight x.system hnd hlt]
    rw [and_comm]
    exact and_congr (toSetSystem_isCover_filter_iff x.system l.toFinset) Iff.rfl
  have hmem := mem_NP_of_subsetWitness (encγ := encUnary) (P := P) hvs hcheck hP
  have hEq : WeightedSetCover = {x | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ vs x) ∧ P x S} := by
    ext ⟨W, k⟩
    exact exists_fin_witness_iff
      (fun C ⟨hcov, hwt⟩ => ⟨by rwa [filter_image_val_eq], by rwa [filter_image_val_eq]⟩)
      (fun _ _ h => h)
  rwa [hEq]

end Cslib.Complexity
