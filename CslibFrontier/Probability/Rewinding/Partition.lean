/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Partition rewinding inequality for discrete distributions

Given a discrete distribution `ν` and a bad event `Bad` covered by a fallback event `B0`, an
intra-run event `Intra`, and an arbitrary family of classes `A i`, suppose `Pr[B0] ≤ ε` and
`Pr[B0] + Pr[A i] ≤ ε` for every `i`, while a two-sample event `GoodPair` contains `Intra × univ`
and every cross-pair `A i × A j` (`i ≠ j`). Then two independent samples from `ν` satisfy

`Pr[Bad] ≤ ε + √(2 * Pr[(x, y) ∈ GoodPair])` (`pmf_rewinding_partition_le_sqrt`),

with no finiteness or disjointness hypothesis on `ι`, `Intra`, or the classes `A i`.

The proof disjointifies `A` via `A' i := {x | x ∉ Intra ∧ ∃ h : ∃ j, x ∈ A j,
Classical.choose h = i}` and sets `U := ⋃ i, A' i`. Pairwise-disjoint additivity over arbitrary
`ι` follows from `PMF.toOuterMeasure_apply` and `tsum_comm`. Writing
`d := max 0 (Pr[B0] + Pr[U] - ε)`, each `A' i` satisfies `d ≤ Pr[U \ A' i]`, so summing
`Pr[A' i] * Pr[U \ A' i]` gives `Pr[Intra] + Pr[U] * d ≤ Pr[GoodPair]` and hence
`(Pr[Intra] + d) ^ 2 ≤ 2 * Pr[GoodPair]`.

## Main results

* `Cslib.Probability.Rewinding.pmf_rewinding_partition_le_sqrt`:
  `Pr[Bad] ≤ ε + √(2 * Pr[(x, y) ∈ GoodPair])` for an arbitrary-index class cover under two
  independent draws.
-/

public section

namespace Cslib.Probability.Rewinding

open MeasureTheory Probability.PMF
open scoped ENNReal

private lemma toOuterMeasure_iUnion_of_pairwiseDisjoint {γ ι : Type*} (μ : PMF γ) (B : ι → Set γ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    μ.toOuterMeasure (⋃ i, B i) = ∑' i, μ.toOuterMeasure (B i) := by
  simp only [PMF.toOuterMeasure_apply]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  by_cases hx : ∃ i, x ∈ B i
  · obtain ⟨i, hi⟩ := hx
    rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨i, hi⟩),
      tsum_eq_single i fun j h =>
        Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj i j h.symm) hi) μ,
      Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem fun h => hx (Set.mem_iUnion.mp h),
      (tsum_eq_zero_iff.mpr fun i => Set.indicator_of_notMem (fun hi => hx ⟨i, hi⟩) μ).symm]

/-- **Two-run partition rewinding inequality**: for any distribution `ν`, if `Bad` is covered by a
fallback event `B0`, an intra-run event `Intra`, and an arbitrary family of classes `A i`, with
`Pr[B0] ≤ ε` and `Pr[B0] + Pr[A i] ≤ ε` for every `i`, and `GoodPair` contains `Intra × Set.univ`
and every cross-pair `A i × A j` (`i ≠ j`), then `Pr[Bad] ≤ ε + √(2 * Pr[(x, y) ∈ GoodPair])` over
two independent samples from `ν`. -/
theorem pmf_rewinding_partition_le_sqrt {β ι : Type*}
    (ν : PMF β) (Bad B0 Intra : Set β) (A : ι → Set β) (GoodPair : Set (β × β)) {ε : ℝ}
    (hcover : Bad ⊆ B0 ∪ Intra ∪ ⋃ i, A i) (hB0 : (ν.toOuterMeasure B0).toReal ≤ ε)
    (hBA : ∀ i, (ν.toOuterMeasure B0).toReal + (ν.toOuterMeasure (A i)).toReal ≤ ε)
    (hpair_intra : ∀ x ∈ Intra, ∀ y, (x, y) ∈ GoodPair)
    (hpair_cross : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, (x, y) ∈ GoodPair) :
    (ν.toOuterMeasure Bad).toReal ≤
      ε + Real.sqrt (2 *
        ((ν.bind fun x => ν.map fun y => (x, y)).toOuterMeasure GoodPair).toReal) := by
  classical
  let A' : ι → Set β := fun i => {x | x ∉ Intra ∧ ∃ h : ∃ j, x ∈ A j, Classical.choose h = i}
  let U : Set β := ⋃ i, A' i
  have hA'_sub : ∀ i, A' i ⊆ A i := fun i x ⟨_, h, heq⟩ => heq ▸ Classical.choose_spec h
  have hdisj_A' : ∀ i j, i ≠ j → Disjoint (A' i) (A' j) := fun i j hne =>
    Set.disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ => hne (h₁.symm.trans h₂)
  have hcover' : Bad ⊆ B0 ∪ Intra ∪ U := fun x hx => (hcover hx).elim Or.inl fun hU =>
    if hI : x ∈ Intra then Or.inl (Or.inr hI)
    else Or.inr (Set.mem_iUnion.mpr
      ⟨Classical.choose (Set.mem_iUnion.mp hU), hI, Set.mem_iUnion.mp hU, rfl⟩)
  let μ₂ := ν.bind fun x => ν.map fun y => (x, y)
  let d : ℝ := max 0 ((ν.toOuterMeasure B0).toReal + (ν.toOuterMeasure U).toReal - ε)
  have hd0 : 0 ≤ d := le_max_left _ _
  have hbad : (ν.toOuterMeasure Bad).toReal ≤
      (ν.toOuterMeasure B0).toReal + (ν.toOuterMeasure Intra).toReal +
        (ν.toOuterMeasure U).toReal := by
    ennreal_to_real using
      ((measure_mono (μ := ν.toOuterMeasure) hcover').trans (measure_union_le _ _)).trans
        (add_le_add (measure_union_le _ _) le_rfl)
  have hd_le (i : ι) : ENNReal.ofReal d ≤ ν.toOuterMeasure (U \ A' i) := by
    have hU : ν.toOuterMeasure U = ν.toOuterMeasure (A' i) + ν.toOuterMeasure (U \ A' i) := by
      rw [← toOuterMeasure_union_of_disjoint ν disjoint_sdiff_self_right,
        Set.union_sdiff_cancel (s := A' i) (t := U) (Set.subset_iUnion A' i)]
    ennreal_to_real at hU ⊢
    exact max_le ENNReal.toReal_nonneg <| by
      linarith [hBA i, toOuterMeasure_toReal_mono ν (hA'_sub i)]
  have hcE : ν.toOuterMeasure Intra + ν.toOuterMeasure U * ENNReal.ofReal d ≤
      μ₂.toOuterMeasure GoodPair := by
    refine le_trans ?_ (measure_mono (s := Intra ×ˢ Set.univ ∪ ⋃ i, A' i ×ˢ (U \ A' i)) ?_)
    · rw [toOuterMeasure_union_of_disjoint μ₂ (s := Intra ×ˢ Set.univ)
          (t := ⋃ i, A' i ×ˢ (U \ A' i)) (Set.disjoint_iUnion_right.mpr fun _ =>
            Set.disjoint_prod.mpr (Or.inl (Set.disjoint_left.mpr fun _ hx hA => hA.1 hx))),
        toOuterMeasure_bind_pair_prod,
        (ν.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _), mul_one,
        toOuterMeasure_iUnion_of_pairwiseDisjoint ν A' hdisj_A', ← ENNReal.tsum_mul_right,
        toOuterMeasure_iUnion_of_pairwiseDisjoint μ₂ _ fun i j hne =>
          Set.disjoint_prod.mpr (Or.inl (hdisj_A' i j hne))]
      refine add_le_add le_rfl (tsum_le_tsum fun i => ?_)
      rw [toOuterMeasure_bind_pair_prod]
      exact mul_le_mul_of_nonneg_left (hd_le i) zero_le
    · rintro ⟨x, y⟩ (⟨hx, _⟩ | h)
      · exact hpair_intra x hx y
      · obtain ⟨i, hx, hyU, hynot⟩ := Set.mem_iUnion.mp h
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyU
        exact hpair_cross i j (fun heq => hynot (heq ▸ hj)) x (hA'_sub i hx) y (hA'_sub j hj)
  ennreal_to_real at hcE
  have hdP : d ≤ (ν.toOuterMeasure U).toReal := max_le ENNReal.toReal_nonneg (by linarith)
  linarith [le_max_right (0 : ℝ) ((ν.toOuterMeasure B0).toReal + (ν.toOuterMeasure U).toReal - ε),
    Real.le_sqrt_of_sq_le (by
      nlinarith [sq_nonneg ((ν.toOuterMeasure Intra).toReal - d),
        mul_le_mul_of_nonneg_right hdP hd0,
        mul_le_of_le_one_left (ENNReal.toReal_nonneg (a := ν.toOuterMeasure Intra))
          (toOuterMeasure_toReal_le_one ν Intra)] :
      ((ν.toOuterMeasure Intra).toReal + d) ^ 2 ≤ 2 * (μ₂.toOuterMeasure GoodPair).toReal)]

end Cslib.Probability.Rewinding
