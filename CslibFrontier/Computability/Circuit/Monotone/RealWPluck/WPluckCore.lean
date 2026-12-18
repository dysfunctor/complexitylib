/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core Elementary Step for Deterministic Weighted-Max Spread Plucking (`WPluck`)

Implements the local pruning operator `pruneFamily`, basic closure properties of `IsUnspread`,
and the elementary spread-plucking step `exists_wpluck_step` for deterministic locally-pruned
weighted-max spread plucking (`WPluck`), extending set-system plucking [CavalarKumarRossman2022]
to real-valued tropical weighted-max families in the monotone real circuit framework
[Razborov1985], [Pudlak1997].

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.pruneFamily`: removes dominated sets `T` admitting a proper
  subset `K ⊂ T` with `α_K ≥ α_T`, preserving `WeightedFamily.eval` identically.
* `Cslib.Circuits.Monotone.RealWPluck.StepData`: certificate for a single elementary `WPluck`
  step, recording the before/after pruned families, plucked core, `r`-spread link family,
  threshold weight, strict potential drop, and threshold-monotonicity invariants.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.isUnspread_subset`,
  `Cslib.Circuits.Monotone.RealWPluck.isUnspread_empty`: downward closure and empty-family
  base case for `IsUnspread`.
* `Cslib.Circuits.Monotone.RealWPluck.pruneFamily_isPruned`,
  `Cslib.Circuits.Monotone.RealWPluck.pruneFamily_eval`,
  `Cslib.Circuits.Monotone.RealWPluck.pruneFamily_potential_le`: correctness and non-increasing
  potential of `pruneFamily`.
* `Cslib.Circuits.Monotone.RealWPluck.exists_wpluck_step`: every pruned weighted family of width
  `≤ ℓ` that is not `r`-unspread (`r > 0`) admits an elementary `WPluck` step strictly decreasing
  `familyPotential`.

## References

* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds for the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

/-- Any subfamily of an `r`-unspread family of width `≤ ℓ` is again `r`-unspread. -/
theorem isUnspread_subset {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    {D₁ D₂ : Finset (Finset U)} (hsub : D₁ ⊆ D₂) (h₂ : IsUnspread r ℓ D₂) :
    IsUnspread r ℓ D₁ :=
  ⟨fun T hT => h₂.1 T (hsub hT), fun K s hKs hsℓ =>
    lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub))
      (h₂.2 K s hKs hsℓ)⟩

/-- The empty family is `r`-unspread for every `r > 0` and width bound `ℓ`. -/
theorem isUnspread_empty {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ} (hr : 0 < r) :
    IsUnspread r ℓ (∅ : Finset (Finset U)) :=
  ⟨fun _ hT => absurd hT (Finset.notMem_empty _), fun _ _ _ _ => by
    simpa only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero] using pow_pos hr _⟩

/-- Local pruning operator removing every `T ∈ F.dom` dominated by a proper subset `K ⊂ T`
in `F.dom` with `F.weight K ≥ F.weight T`. -/
@[expose] noncomputable def pruneFamily {U : Type*} [DecidableEq U] (F : WeightedFamily U) :
    WeightedFamily U where
  dom := open Classical in
    F.dom.filter (fun T => ∀ K ∈ F.dom, K ⊂ T → F.weight K < F.weight T)
  empty_mem := by
    classical
    exact Finset.mem_filter.mpr ⟨F.empty_mem, fun K _ hK => absurd hK (Finset.not_ssubset_empty K)⟩
  weight := F.weight

/-- Pruning only removes sets from `F.dom`. -/
theorem pruneFamily_dom_sub {U : Type*} [DecidableEq U] (F : WeightedFamily U) :
    (pruneFamily F).dom ⊆ F.dom := by
  classical
  exact Finset.filter_subset _ F.dom

/-- The output of `pruneFamily` is always pruned. -/
theorem pruneFamily_isPruned {U : Type*} [DecidableEq U] (F : WeightedFamily U) :
    (pruneFamily F).IsPruned := by
  classical
  intro K hK T hT hKT
  exact (Finset.mem_filter.mp hT).2 K (pruneFamily_dom_sub F hK) hKT

/-- Pruning never increases the total-size potential `familyPotential`. -/
theorem pruneFamily_potential_le {U : Type*} [DecidableEq U] (F : WeightedFamily U) :
    familyPotential (pruneFamily F).dom ≤ familyPotential F.dom :=
  Finset.sum_le_sum_of_subset (pruneFamily_dom_sub F)

/-- Pruning preserves the evaluated weighted-max function `WeightedFamily.eval` identically. -/
@[simp]
theorem pruneFamily_eval {U : Type*} [DecidableEq U] (F : WeightedFamily U) (x : Finset U) :
    (pruneFamily F).eval x = F.eval x := by
  classical
  refine le_antisymm
    (WeightedFamily.eval_le_of_dom_subset (pruneFamily_dom_sub F) (fun _ _ => le_rfl) x)
    (F.eval_le_iff.mpr fun T => ?_)
  induction hc : T.card using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    intro hT hTx
    by_cases hp : ∀ K ∈ F.dom, K ⊂ T → F.weight K < F.weight T
    · exact (pruneFamily F).le_eval (Finset.mem_filter.mpr ⟨hT, hp⟩) hTx
    · push Not at hp
      obtain ⟨K, hKdom, hKT, hle⟩ := hp
      exact hle.trans (ih K.card (hc ▸ Finset.card_lt_card hKT) K rfl hKdom (hKT.subset.trans hTx))

private def initSeg {U : Type*} [DecidableEq U] (L : List (Finset U)) (m : ℕ) :
    Finset (Finset U) :=
  (L.take m).toFinset

private theorem initSeg_zero {U : Type*} [DecidableEq U] (L : List (Finset U)) :
    initSeg L 0 = ∅ := by
  simp only [initSeg, List.take_zero, List.toFinset_nil]

private theorem initSeg_length {U : Type*} [DecidableEq U] (L : List (Finset U)) :
    initSeg L L.length = L.toFinset := by
  simp only [initSeg, List.take_length]

private theorem initSeg_succ {U : Type*} [DecidableEq U] (L : List (Finset U))
    (m : ℕ) (hm : m < L.length) :
    initSeg L (m + 1) = insert L[m] (initSeg L m) := by
  rw [initSeg, ← List.take_append_getElem (l := L) (i := m) hm]
  ext T
  simp only [initSeg, List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_singleton,
    or_comm]

private theorem pairwise_getElem_le {U : Type*} {L : List (Finset U)} {w : Finset U → ℝ}
    (hpw : L.Pairwise (fun A B => w B ≤ w A))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) :
    w L[j] ≤ w L[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt

/-- Data and invariants for a single elementary `WPluck` spread-plucking step from `famBefore`
to `famAfter`. -/
structure StepData (U : Type*) [DecidableEq U] (ℓ : ℕ) (r : ℝ) where
  /-- Pruned weighted family before the step. -/
  famBefore : WeightedFamily U
  /-- Pruned weighted family after plucking `core` at threshold `theta`. -/
  famAfter : WeightedFamily U
  /-- Plucked core `K` of cardinality `< ℓ`. -/
  core : Finset U
  /-- Nonempty `r`-spread link family `H` on `U \ core`. -/
  link : Finset (Finset U)
  /-- Uniform cardinality `t ∈ [1, ℓ - |core|]` of sets in `link`. -/
  linkSize : ℕ
  /-- Plucking threshold weight `θ`. -/
  theta : ℝ
  /-- `famBefore` is pruned. -/
  before_pruned : famBefore.IsPruned
  /-- `famAfter` is pruned. -/
  after_pruned : famAfter.IsPruned
  /-- Every set in `famBefore.dom` has size `≤ ℓ`. -/
  before_width : ∀ T ∈ famBefore.dom, T.card ≤ ℓ
  /-- Every set in `famAfter.dom` has size `≤ ℓ`. -/
  after_width : ∀ T ∈ famAfter.dom, T.card ≤ ℓ
  /-- Every set in `famAfter.dom` is a subset of some set in `famBefore.dom`. -/
  after_sub_before : ∀ T ∈ famAfter.dom, ∃ T₀ ∈ famBefore.dom, T ⊆ T₀
  /-- Strict potential decrease `Φ(famAfter) + 1 ≤ Φ(famBefore)`. -/
  pot_drop : familyPotential famAfter.dom + 1 ≤ familyPotential famBefore.dom
  /-- Pointwise non-decreasing evaluation (zero downward error). -/
  step_mono : ∀ x, famBefore.eval x ≤ famAfter.eval x
  /-- The plucked core has size `< ℓ`. -/
  core_card_lt : core.card < ℓ
  /-- The link size is at least `1`. -/
  linkSize_ge : 1 ≤ linkSize
  /-- The link size satisfies `linkSize ≤ ℓ - |core|`. -/
  linkSize_le : linkSize ≤ ℓ - core.card
  /-- Every link set `A ∈ link` is disjoint from `core`. -/
  link_disjoint : ∀ A ∈ link, Disjoint A core
  /-- Every link set `A ∈ link` has exact size `linkSize`. -/
  link_uniform : ∀ A ∈ link, A.card = linkSize
  /-- The link family `link` is `r`-spread of width `≤ linkSize`. -/
  link_spread : IsSpread r linkSize link
  /-- Any input `y` with strict upward error contains `core` and avoids all `A ∈ link`. -/
  step_upward : ∀ y, famBefore.eval y < famAfter.eval y → core ⊆ y ∧ ∀ A ∈ link, ¬ A ⊆ y
  /-- After the step, `famAfter` evaluates to at least `theta` on `core`. -/
  after_eval_core : theta ≤ famAfter.eval core
  /-- Witness superset `T ⊃ core` in `famBefore.dom` of weight exactly `theta`. -/
  exists_sup_theta : ∃ T ∈ famBefore.dom, core ⊂ T ∧ famBefore.weight T = theta
  /-- The strict superlevel set `{T ∈ famBefore.dom : theta < weight T}` is `r`-unspread. -/
  strict_gt_unspread :
    IsUnspread r ℓ (famBefore.dom.filter (fun T => theta < famBefore.weight T))
  /-- Minimality of `theta`: any threshold `θ₀` with `r`-unspread strict superlevel set satisfies
  `theta ≤ θ₀`. -/
  theta_le_of_unspread :
    ∀ θ₀, IsUnspread r ℓ (famBefore.dom.filter (fun T => θ₀ < famBefore.weight T)) → theta ≤ θ₀
  /-- Strict superlevel sets above `theta` in `famAfter` are unchanged from `famBefore`. -/
  gt_step_sub :
    ∀ T ∈ famAfter.dom, theta < famAfter.weight T →
      T ∈ famBefore.dom ∧ famAfter.weight T = famBefore.weight T

private theorem exists_min_unspread_prefix {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hrpos : 0 < r) (F : WeightedFamily U)
    (hnot : ¬ IsUnspread r ℓ F.dom) :
    ∃ P Pprev : Finset (Finset U), ∃ Tstar : Finset U,
      P = insert Tstar Pprev ∧ P ⊆ F.dom ∧ Tstar ∈ F.dom ∧
      ¬ IsUnspread r ℓ P ∧ IsUnspread r ℓ Pprev ∧
      (∀ T ∈ P, F.weight Tstar ≤ F.weight T) ∧
      IsUnspread r ℓ (F.dom.filter (fun T => F.weight Tstar < F.weight T)) ∧
      (∀ θ₀, IsUnspread r ℓ (F.dom.filter (fun T => θ₀ < F.weight T)) →
        F.weight Tstar ≤ θ₀) := by
  classical
  let L := F.dom.toList.mergeSort (fun A B => decide (F.weight B ≤ F.weight A))
  have hmemL (T : Finset U) : T ∈ L ↔ T ∈ F.dom := by
    simp only [L, List.mem_mergeSort, Finset.mem_toList]
  have hpw : L.Pairwise (fun A B => F.weight B ≤ F.weight A) := by
    simpa only [decide_eq_true_eq] using
      List.pairwise_mergeSort (le := fun A B => decide (F.weight B ≤ F.weight A))
        (fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁)))
        (fun A B => by rcases le_total (F.weight B) (F.weight A) with h | h <;> simp [h])
        F.dom.toList
  obtain ⟨m, -, hmprev_lt, hprev_unspread, hmstar_not⟩ :=
    Nat.exists_and_not_succ (P := fun m => IsUnspread r ℓ (initSeg L m)) (Nat.zero_le L.length)
      (by simpa only [initSeg_zero] using isUnspread_empty hrpos)
      (by
        rw [initSeg_length, show L.toFinset = F.dom from Finset.ext fun T => by
          simp only [List.mem_toFinset, hmemL]]
        exact hnot)
  let P := initSeg L (m + 1)
  let Pprev := initSeg L m
  let Tstar := L[m]'hmprev_lt
  have hP_sub_dom : P ⊆ F.dom := fun T hT =>
    (hmemL T).mp (List.mem_of_mem_take (List.mem_toFinset.mp hT))
  have hP_ge_theta : ∀ T ∈ P, F.weight Tstar ≤ F.weight T := fun T hT => by
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hT)
    exact pairwise_getElem_le hpw (by omega) hmprev_lt (by omega)
  have hgt_sub_prev : F.dom.filter (fun T => F.weight Tstar < F.weight T) ⊆ Pprev := fun T hT => by
    obtain ⟨hTdom, hTgt⟩ := Finset.mem_filter.mp hT
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((hmemL T).mpr hTdom)
    have hlt : k < m := Nat.lt_of_not_ge fun hge =>
      not_le_of_gt hTgt (pairwise_getElem_le hpw hmprev_lt hk hge)
    exact List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩)
  refine ⟨P, Pprev, Tstar, initSeg_succ L m hmprev_lt, hP_sub_dom,
    (hmemL Tstar).mp (List.getElem_mem hmprev_lt), hmstar_not, hprev_unspread,
    hP_ge_theta, isUnspread_subset hgt_sub_prev hprev_unspread, fun θ₀ hθ₀ =>
    le_of_not_gt fun hlt => hmstar_not (isUnspread_subset (fun T hT =>
      Finset.mem_filter.mpr ⟨hP_sub_dom hT, hlt.trans_le (hP_ge_theta T hT)⟩) hθ₀)⟩

private theorem exists_max_violating_core {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} {P Pprev : Finset (Finset U)} {Tstar : Finset U}
    (hP_eq : P = insert Tstar Pprev) (hP_width : ∀ T ∈ P, T.card ≤ ℓ)
    (hP_not : ¬ IsUnspread r ℓ P) (hprev : IsUnspread r ℓ Pprev) :
    ∃ K : Finset U, ∃ s : ℕ,
      K.card < s ∧ s ≤ ℓ ∧
      r ^ (s - K.card) ≤ ((P.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) ∧
      (∀ (K' : Finset U) (s' : ℕ), K.card < K'.card → K'.card < s' → s' ≤ ℓ →
        ((P.filter (fun T => T.card = s' ∧ K' ⊆ T)).card : ℝ) < r ^ (s' - K'.card)) ∧
      Tstar ∈ P.filter (fun T => T.card = s ∧ K ⊆ T) := by
  classical
  rw [IsUnspread] at hP_not
  push Not at hP_not
  obtain ⟨K₀, s₀, hK₀s₀, hs₀ℓ, hviol₀⟩ := hP_not hP_width
  obtain ⟨cmax, -, -, ⟨K, s, hKcard, hKs, hsℓ, hviol⟩, hcmax_max⟩ :=
    Nat.exists_greatest_between
      (P := fun c => ∃ K : Finset U, ∃ s : ℕ, K.card = c ∧ K.card < s ∧ s ≤ ℓ ∧
        r ^ (s - K.card) ≤ ((P.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ))
      (by omega : K₀.card ≤ ℓ) ⟨K₀, s₀, rfl, hK₀s₀, hs₀ℓ, hviol₀⟩
  refine ⟨K, s, hKs, hsℓ, hviol, fun K' s' hKK' hK's' hs'ℓ => not_le.mp fun hge =>
    hcmax_max K'.card (hKcard ▸ hKK') (by omega) ⟨K', s', rfl, hK's', hs'ℓ, hge⟩, ?_⟩
  by_contra hnotin
  have hGsub : P.filter (fun T => T.card = s ∧ K ⊆ T) ⊆
      Pprev.filter (fun T => T.card = s ∧ K ⊆ T) := fun T hT => by
    obtain ⟨hTP, hTs, hKT⟩ := Finset.mem_filter.mp hT
    rcases Finset.mem_insert.mp (hP_eq ▸ hTP) with rfl | hTprev
    · exact absurd hT hnotin
    · exact Finset.mem_filter.mpr ⟨hTprev, hTs, hKT⟩
  cast_linarith [Finset.card_le_card hGsub, hprev.right K s hKs hsℓ]

private noncomputable def pluckedFamily {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (K : Finset U) (θ : ℝ) : WeightedFamily U where
  dom := open Classical in
    insert K (F.dom.filter (fun T => ¬ (K ⊂ T ∧ F.weight T ≤ θ)))
  empty_mem := by
    classical
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨F.empty_mem, fun h => Finset.not_ssubset_empty K h.1⟩)
  weight := fun T => if T = K then θ else F.weight T

private theorem mem_pluckedFamily_dom {U : Type*} [DecidableEq U]
    {F : WeightedFamily U} {K : Finset U} {θ : ℝ} {T : Finset U} :
    T ∈ (pluckedFamily F K θ).dom ↔ T = K ∨ (T ∈ F.dom ∧ ¬ (K ⊂ T ∧ F.weight T ≤ θ)) := by
  classical
  simp only [pluckedFamily, Finset.mem_insert, Finset.mem_filter]

private theorem pluckedFamily_weight {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (K : Finset U) (θ : ℝ) (T : Finset U) :
    (pluckedFamily F K θ).weight T = if T = K then θ else F.weight T := rfl

private theorem pluckedFamily_isPruned {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (hpruned : F.IsPruned) (K : Finset U) (θ : ℝ)
    (hsub_K_lt : ∀ K' ∈ F.dom, K' ⊆ K → F.weight K' < θ) :
    (pluckedFamily F K θ).IsPruned := by
  classical
  intro A hA B hB hAB
  have hAB_ne : A ≠ B := hAB.ne
  simp only [mem_pluckedFamily_dom, pluckedFamily_weight] at hA hB ⊢
  split_ifs with hAK hBK hBK
  · exact absurd (hAK.trans hBK.symm) hAB_ne
  · exact lt_of_not_ge fun hle => (hB.resolve_left hBK).2 ⟨hAK ▸ hAB, hle⟩
  · exact hsub_K_lt A (hA.resolve_left hAK).1 (hBK ▸ hAB.subset)
  · exact hpruned A (hA.resolve_left hAK).1 B (hB.resolve_left hBK).1 hAB

private theorem pluckedFamily_pot_drop {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (K Tstar : Finset U) (θ : ℝ)
    (hTstar_dom : Tstar ∈ F.dom) (hK_ssub : K ⊂ Tstar) (hTstar_w : F.weight Tstar = θ) :
    familyPotential (pluckedFamily F K θ).dom + 1 ≤ familyPotential F.dom := by
  classical
  set D := F.dom.filter (fun T => ¬ (K ⊂ T ∧ F.weight T ≤ θ))
  have hfilt_sub : D ⊆ F.dom.erase Tstar := fun T hT => by
    obtain ⟨hTdom, hkeep⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_erase.mpr ⟨fun h => hkeep ⟨h ▸ hK_ssub, h ▸ hTstar_w.le⟩, hTdom⟩
  have hpot1 : familyPotential (pluckedFamily F K θ).dom ≤ K.card + familyPotential D := by
    by_cases hKmem : K ∈ D
    · rw [show (pluckedFamily F K θ).dom = D from Finset.insert_eq_of_mem hKmem]
      exact Nat.le_add_left _ _
    · exact le_of_eq (Finset.sum_insert hKmem)
  have hpot2 : familyPotential D ≤ familyPotential (F.dom.erase Tstar) :=
    Finset.sum_le_sum_of_subset hfilt_sub
  have hpot3 : familyPotential (F.dom.erase Tstar) + Tstar.card = familyPotential F.dom :=
    Finset.sum_erase_add F.dom Finset.card hTstar_dom
  have hcard_lt : K.card < Tstar.card := Finset.card_lt_card hK_ssub
  omega

private theorem pluckedFamily_mono {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (K : Finset U) (θ : ℝ)
    (hsub_K_lt : ∀ K' ∈ F.dom, K' ⊆ K → F.weight K' < θ) (x : Finset U) :
    F.eval x ≤ (pluckedFamily F K θ).eval x := by
  classical
  refine F.eval_le_iff.mpr fun T hTdom hTx => ?_
  by_cases hkeep : ¬ (K ⊂ T ∧ F.weight T ≤ θ)
  · have hw : F.weight T ≤ (pluckedFamily F K θ).weight T := by
      simp only [pluckedFamily_weight]
      split_ifs with hTK
      · exact (hsub_K_lt T hTdom (hTK ▸ Finset.Subset.rfl)).le
      · exact le_rfl
    exact hw.trans ((pluckedFamily F K θ).le_eval
      (mem_pluckedFamily_dom.mpr (Or.inr ⟨hTdom, hkeep⟩)) hTx)
  · push Not at hkeep
    exact hkeep.2.trans (by
      simpa only [pluckedFamily_weight, ↓reduceIte] using
        (pluckedFamily F K θ).le_eval (mem_pluckedFamily_dom.mpr (Or.inl rfl))
          (hkeep.1.subset.trans hTx))

private theorem pluckedFamily_upward {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) {P : Finset (Finset U)} (K : Finset U) {s : ℕ} (θ : ℝ)
    (hP_sub : P ⊆ F.dom) (hP_ge : ∀ T ∈ P, θ ≤ F.weight T) (y : Finset U)
    (hlt : F.eval y < (pluckedFamily F K θ).eval y) :
    K ⊆ y ∧ ∀ A ∈ (P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K), ¬ A ⊆ y := by
  classical
  obtain ⟨Tbest, hTbest_dom, hTbest_sub, hTbest_eq⟩ := (pluckedFamily F K θ).exists_eq_eval y
  have hTbest_eq_K : Tbest = K := by
    by_contra hneK
    have hTbest_F : Tbest ∈ F.dom := ((mem_pluckedFamily_dom.mp hTbest_dom).resolve_left hneK).1
    have hle : (pluckedFamily F K θ).eval y ≤ F.eval y := by
      rw [hTbest_eq, pluckedFamily_weight, ite_eq_right (fun h => absurd h hneK)]
      exact F.le_eval hTbest_F hTbest_sub
    linarith
  subst hTbest_eq_K
  simp only [pluckedFamily_weight, ↓reduceIte] at hTbest_eq
  refine ⟨hTbest_sub, fun A hA hAy => ?_⟩
  obtain ⟨T, hTG, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨hTP, _, hKT⟩ := Finset.mem_filter.mp hTG
  have hTy : T ⊆ y := Finset.sdiff_union_of_subset hKT ▸ Finset.union_subset hAy hTbest_sub
  linarith [hP_ge T hTP, F.le_eval (hP_sub hTP) hTy]

private theorem linkFamily_spread_lt {U : Type*} [DecidableEq U]
    {ℓ s : ℕ} {r : ℝ} (hrpos : 0 < r) {P : Finset (Finset U)} {K S : Finset U}
    (hsℓ : s ≤ ℓ) (hSpos : 0 < S.card) (hSlt : S.card < s - K.card)
    (hdisj : Disjoint S K)
    (hH_ge : r ^ (s - K.card) ≤
      (((P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K)).card : ℝ))
    (hK_max : ∀ (K' : Finset U) (s' : ℕ), K.card < K'.card → K'.card < s' → s' ≤ ℓ →
      ((P.filter (fun T => T.card = s' ∧ K' ⊆ T)).card : ℝ) < r ^ (s' - K'.card)) :
    let H := (P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K)
    ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ (r ^ S.card)⁻¹ * (H.card : ℝ) := by
  intro H
  have hKS_card : (K ∪ S).card = K.card + S.card := Finset.card_union_of_disjoint hdisj.symm
  have hsub_img : H.filter (fun A => S ⊆ A) ⊆
      (P.filter (fun T => T.card = s ∧ K ∪ S ⊆ T)).image (fun T => T \ K) := fun A hA => by
    obtain ⟨hAH, hSA⟩ := Finset.mem_filter.mp hA
    obtain ⟨T, hTG, rfl⟩ := Finset.mem_image.mp hAH
    obtain ⟨hTP, hTcard, hKT⟩ := Finset.mem_filter.mp hTG
    exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
      ⟨hTP, hTcard, Finset.union_subset hKT (hSA.trans Finset.sdiff_subset)⟩, rfl⟩
  have hcard_le : (H.filter (fun A => S ⊆ A)).card ≤
      (P.filter (fun T => T.card = s ∧ K ∪ S ⊆ T)).card :=
    (Finset.card_le_card hsub_img).trans Finset.card_image_le
  have hlt_max := hK_max (K ∪ S) s (by omega) (by omega) hsℓ
  have hpow : r ^ S.card * r ^ (s - (K ∪ S).card) = r ^ (s - K.card) := by
    rw [← pow_add, show S.card + (s - (K ∪ S).card) = s - K.card by omega]
  have hne0 : r ^ S.card ≠ 0 := pow_ne_zero _ hrpos.ne'
  have hr_eq : r ^ (s - (K ∪ S).card) = (r ^ S.card)⁻¹ * r ^ (s - K.card) := by
    rw [← hpow, inv_mul_cancel_left₀ hne0]
  calc ((H.filter (fun A => S ⊆ A)).card : ℝ)
      ≤ ((P.filter (fun T => T.card = s ∧ K ∪ S ⊆ T)).card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ r ^ (s - (K ∪ S).card) := hlt_max.le
    _ = (r ^ S.card)⁻¹ * r ^ (s - K.card) := hr_eq
    _ ≤ (r ^ S.card)⁻¹ * (H.card : ℝ) :=
        mul_le_mul_of_nonneg_left hH_ge (inv_nonneg.mpr (pow_nonneg hrpos.le _))

private theorem linkFamily_isSpread {U : Type*} [DecidableEq U]
    {ℓ s : ℕ} {r : ℝ} (hrpos : 0 < r) {P : Finset (Finset U)} {K : Finset U}
    (hsℓ : s ≤ ℓ)
    (hviol : r ^ (s - K.card) ≤ ((P.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ))
    (hK_max : ∀ (K' : Finset U) (s' : ℕ), K.card < K'.card → K'.card < s' → s' ≤ ℓ →
      ((P.filter (fun T => T.card = s' ∧ K' ⊆ T)).card : ℝ) < r ^ (s' - K'.card)) :
    let H := (P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K)
    (∀ A ∈ H, Disjoint A K) ∧ (∀ A ∈ H, A.card = s - K.card) ∧
      IsSpread r (s - K.card) H := by
  intro H
  let G := P.filter (fun T => T.card = s ∧ K ⊆ T)
  let t := s - K.card
  have hH_card : H.card = G.card :=
    Finset.card_image_of_injOn fun T₁ hT₁ T₂ hT₂ heq => by
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT₁).2.2, heq,
        Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT₂).2.2]
  have hH_ge_rt : r ^ t ≤ (H.card : ℝ) := hH_card ▸ hviol
  have hH_ne : H.Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast (pow_pos hrpos t).trans_le hH_ge_rt)
  have hH_disj : ∀ A ∈ H, Disjoint A K := fun A hA => by
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.sdiff_disjoint
  have hH_unif : ∀ A ∈ H, A.card = t := fun A hA => by
    obtain ⟨T, hTG, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, hTcard, hKT⟩ := Finset.mem_filter.mp hTG
    rw [Finset.card_sdiff_of_subset hKT, hTcard]
  refine ⟨hH_disj, hH_unif, hH_ne, fun A hA => (hH_unif A hA).le, fun S => ?_⟩
  by_cases hok : Disjoint S K ∧ S.card ≤ t
  · obtain ⟨hdisj, hSle⟩ := hok
    by_cases hS0 : S.card = 0
    · rw [Finset.card_eq_zero.mp hS0]
      simp only [Finset.empty_subset, Finset.filter_true, Finset.card_empty, pow_zero, inv_one,
        one_mul, le_refl]
    · rcases lt_or_eq_of_le hSle with hSlt | hSeq
      · exact linkFamily_spread_lt hrpos hsℓ (Nat.pos_of_ne_zero hS0) hSlt hdisj hH_ge_rt hK_max
      · have hsub_sing : H.filter (fun A => S ⊆ A) ⊆ {S} := fun A hA => by
          obtain ⟨hAH, hSA⟩ := Finset.mem_filter.mp hA
          exact Finset.mem_singleton.mpr
            (Finset.eq_of_subset_of_card_le hSA (by rw [hH_unif A hAH, hSeq])).symm
        have hcard1 : ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_le_card hsub_sing).trans_eq (Finset.card_singleton S)
        calc ((H.filter (fun A => S ⊆ A)).card : ℝ)
            ≤ 1 := hcard1
          _ = (r ^ S.card)⁻¹ * r ^ t := by
              rw [hSeq, inv_mul_cancel₀ (pow_ne_zero _ hrpos.ne')]
          _ ≤ (r ^ S.card)⁻¹ * (H.card : ℝ) :=
              mul_le_mul_of_nonneg_left hH_ge_rt (inv_nonneg.mpr (pow_nonneg hrpos.le _))
  · have hempty : H.filter (fun A => S ⊆ A) = ∅ := Finset.filter_eq_empty_iff.mpr fun A hAH hSA =>
      hok ⟨Disjoint.mono_left hSA (hH_disj A hAH),
        (Finset.card_le_card hSA).trans_eq (hH_unif A hAH)⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hrpos.le _)) (Nat.cast_nonneg _)

/-- Every pruned weighted family `F` of width `≤ ℓ` that fails `IsUnspread r ℓ` (`r > 0`) admits
an elementary `WPluck` step certifying strict potential decrease, zero downward error, an
`r`-spread upward-error link family, and threshold invariants. -/
theorem exists_wpluck_step {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hrpos : 0 < r)
    (F : WeightedFamily U) (hpruned : F.IsPruned)
    (hwidth : ∀ T ∈ F.dom, T.card ≤ ℓ)
    (hnot : ¬ IsUnspread r ℓ F.dom) :
    ∃ st : StepData U ℓ r, st.famBefore = F := by
  classical
  obtain ⟨P, Pprev, Tstar, hP_eq, hP_sub_dom, hTstar_dom, hmstar_not, hprev_unspread,
      hP_ge_theta, hstrict_gt_unspread, htheta_le_of_unspread⟩ :=
    exists_min_unspread_prefix hrpos F hnot
  obtain ⟨K, s, hKs, hsℓ, hviol, hK_max, hTstar_G⟩ :=
    exists_max_violating_core hP_eq (fun T hT => hwidth T (hP_sub_dom hT)) hmstar_not hprev_unspread
  obtain ⟨_, hTstar_card, hK_sub_Tstar⟩ := Finset.mem_filter.mp hTstar_G
  have hK_ssub_Tstar : K ⊂ Tstar :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨hK_sub_Tstar, fun heq => by have := congrArg Finset.card heq; omega⟩
  let θ := F.weight Tstar
  have hsub_K_lt_theta : ∀ K' ∈ F.dom, K' ⊆ K → F.weight K' < θ := fun K' hK'dom hK'K =>
    hpruned K' hK'dom Tstar hTstar_dom (lt_of_le_of_lt hK'K hK_ssub_Tstar)
  let F' := pluckedFamily F K θ
  have hF'_sub_F : ∀ T ∈ F'.dom, ∃ T₀ ∈ F.dom, T ⊆ T₀ := fun T hT =>
    (mem_pluckedFamily_dom.mp hT).elim
      (fun h => ⟨Tstar, hTstar_dom, h ▸ hK_ssub_Tstar.subset⟩)
      (fun h => ⟨T, h.1, Finset.Subset.rfl⟩)
  obtain ⟨hH_disj, hH_unif, hH_spread⟩ := linkFamily_isSpread hrpos hsℓ hviol hK_max
  refine ⟨{
    famBefore := F
    famAfter := F'
    core := K
    link := (P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K)
    linkSize := s - K.card
    theta := θ
    before_pruned := hpruned
    after_pruned := pluckedFamily_isPruned F hpruned K θ hsub_K_lt_theta
    before_width := hwidth
    after_width := fun T hT =>
      let ⟨T₀, hT₀, hTT₀⟩ := hF'_sub_F T hT
      (Finset.card_le_card hTT₀).trans (hwidth T₀ hT₀)
    after_sub_before := hF'_sub_F
    pot_drop := pluckedFamily_pot_drop F K Tstar θ hTstar_dom hK_ssub_Tstar rfl
    step_mono := pluckedFamily_mono F K θ hsub_K_lt_theta
    core_card_lt := by omega
    linkSize_ge := by omega
    linkSize_le := by omega
    link_disjoint := hH_disj
    link_uniform := hH_unif
    link_spread := hH_spread
    step_upward := pluckedFamily_upward F K θ hP_sub_dom hP_ge_theta
    after_eval_core := by
      simpa only [F', pluckedFamily_weight, ↓reduceIte] using
        F'.le_eval (mem_pluckedFamily_dom.mpr (Or.inl rfl)) Finset.Subset.rfl
    exists_sup_theta := ⟨Tstar, hTstar_dom, hK_ssub_Tstar, rfl⟩
    strict_gt_unspread := hstrict_gt_unspread
    theta_le_of_unspread := htheta_le_of_unspread
    gt_step_sub := fun T hT hTgt => by
      by_cases hTK : T = K
      · simp only [F', pluckedFamily_weight, hTK, ↓reduceIte, lt_self_iff_false] at hTgt
      · exact ⟨((mem_pluckedFamily_dom.mp hT).resolve_left hTK).1,
          by simp only [F', pluckedFamily_weight, hTK, ↓reduceIte]⟩
  }, rfl⟩

end Cslib.Circuits.Monotone.RealWPluck
