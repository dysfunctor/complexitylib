/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.FacilityLocation.PhantomMedian
public import CslibFrontier.GameTheory.Mechanism.FacilityLocation.Tree

/-!
# Anonymous 3-agent strategyproof facility location on 3-leaved metric trees

Symmetric path-distance (`FacilityLocation`) specialization after [SchummerVohra2007],
Exercise 10.5 (p. 265), building on [SchummerVohra2002], Theorem 1: this module characterizes all
deterministic, strategy-proof, surjective, anonymous `3`-agent facility-location mechanisms under
symmetric path-distance utilities on a `3`-leaved tree metric graph (`Tripod W`, `W.graph.IsTree`).
The full ordinal tree-single-peaked characterization of Exercise 10.5 is lifted from this module in
`CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Tree`
(`SinglePeaked.Tree.isStrategyProof_surjective_anonymous_iff_threeLeafScheme`).

A `Tripod W` decomposes `MetricGraph W` into three closed legs `interval center (leaf r)`
(`r : Fin 3`) meeting pairwise only at `center`, with `leaf r ≠ center`. Every anonymous,
strategy-proof, surjective `3`-agent facility-location mechanism on `MetricGraph W` is uniquely
determined by a `ThreeLeafScheme T` assigning to each leg `r` two threshold distances
`0 ≤ low r ≤ high r ≤ dist center (leaf r)` subject to the center-exclusivity condition
`r ≠ s → 0 < low r → high s = 0`. Equivalently, every such scheme falls into one of two families
(`ThreeLeafScheme.dichotomy`):

1. **Two-phantom single-leg rules** (`∃ r, 0 < low r`, forcing `low s = high s = 0` for `s ≠ r`):
   two phantom voters lie on leg `r` at distances `low r ≤ high r` from `center`.
2. **Three-leg-cap rules** (`∀ r, low r = 0`): each leg `r` has an independent majority cap
   `high r ∈ [0, dist center (leaf r)]`, where any two agents on leg `r` pull the outcome toward
   `leaf r` up to distance `high r` (and beyond `high r` unanimity of all three agents is needed).
   When all three caps `high 0, high 1, high 2` are positive (for example the pure 2-of-3 majority
   rule `high r = dist center (leaf r)`), the rule has three nonzero caps and cannot be realized
   by placing only two phantom voters in the tree.

## Main definitions

* `Cslib.GameTheory.FacilityLocation.Tripod`: a 3-leaved tree decomposition of `MetricGraph W`.
* `Cslib.GameTheory.FacilityLocation.ThreeLeafScheme`: the `(low, high)` leg-threshold
  parameterization of anonymous 3-agent facility-location rules on a `Tripod`.
* `Cslib.GameTheory.FacilityLocation.ThreeLeafScheme.toTreeEMVS`: the `TreeEMVS W (Fin 3)` induced
  by a `ThreeLeafScheme`.
* `Cslib.GameTheory.FacilityLocation.ThreeLeafScheme.eval`: evaluation map of a `ThreeLeafScheme`.

## Main results

* `Cslib.GameTheory.FacilityLocation.ThreeLeafScheme.dichotomy`: every `ThreeLeafScheme` is either
  a single-leg two-phantom scheme or a three-leg-cap scheme.
* `Cslib.GameTheory.FacilityLocation.ThreeLeafScheme.eval_isGroupStrategyProof`,
  `ThreeLeafScheme.eval_surjective`, `ThreeLeafScheme.eval_isAnonymous`: every `ThreeLeafScheme`
  defines a strongly group strategy-proof, surjective, anonymous 3-agent facility-location
  mechanism.
* `Cslib.GameTheory.FacilityLocation.ThreeLeafScheme.toTreeEMVS_win_outward_iff`,
  `ThreeLeafScheme.toTreeEMVS_win_inward_iff`: full outward and inward characterizations of
  `(P.toTreeEMVS hT).win` in terms of `P.low` and `P.high`.
* `Cslib.GameTheory.FacilityLocation.ThreeLeafScheme.eval_injective`: distinct `ThreeLeafScheme`
  parameterizations induce distinct evaluation maps.
* `Cslib.GameTheory.FacilityLocation.isStrategyProof_surjective_anonymous_iff_threeLeafScheme`:
  symmetric path-distance (`FacilityLocation`) specialization after [SchummerVohra2007],
  Exercise 10.5 (p. 265), via [SchummerVohra2002], Theorem 1: on a 3-leaved metric tree,
  deterministic strategy-proof, surjective, anonymous 3-agent facility-location mechanisms are
  uniquely parameterized (`∃!`) by `ThreeLeafScheme.eval`.

## References

* [J. Schummer and R. V. Vohra, *Strategy-proof Location on a Network*][SchummerVohra2002]
* [J. Schummer and R. V. Vohra, *Mechanism Design without Money*][SchummerVohra2007]
-/

public section

open SimpleGraph SimpleGraph.MetricGraph Cslib.ForMathlib.SimpleGraph.MetricGraph

namespace Cslib.GameTheory.FacilityLocation

/-- A **3-leaved tree** (tripod) decomposition of a metric graph `MetricGraph W`: a center
`center` and three leaves `leaf : Fin 3 → MetricGraph W` strictly distinct from `center` such that
the three closed legs `interval center (leaf r)` cover `MetricGraph W` and meet pairwise only at
`center` (after [SchummerVohra2007], Exercise 10.5, p. 265). -/
structure Tripod {V : Type*} (W : WeightedGraph V) [Finite V] where
  /-- The unique degree-3 junction (center) of the 3-leaved tree. -/
  center : MetricGraph W
  /-- The three leaves of the tree. -/
  leaf : Fin 3 → MetricGraph W
  /-- Every leaf is distinct from the center. -/
  leaf_ne_center : ∀ r, leaf r ≠ center
  /-- Every point of the tree lies on at least one leg `interval center (leaf r)`. -/
  cover : ∀ x : MetricGraph W, ∃ r : Fin 3, x ∈ interval center (leaf r)
  /-- Any two distinct legs intersect only at `center`. -/
  inter_eq : ∀ {r s : Fin 3}, r ≠ s →
    interval center (leaf r) ∩ interval center (leaf s) = {center}

/-- Symmetric path-distance parameterization of anonymous, strategy-proof, surjective `3`-agent
facility-location rules on a 3-leaved metric tree `T` (after [SchummerVohra2007], Exercise 10.5,
p. 265, and [SchummerVohra2002], Theorem 1; lifted to the full ordinal tree-single-peaked domain by
`SinglePeaked.Tree.isStrategyProof_surjective_anonymous_iff_threeLeafScheme`). -/
@[ext]
structure ThreeLeafScheme {V : Type*} {W : WeightedGraph V} [Finite V] (T : Tripod W) where
  /-- Distance along leg `r` where the outward 1-agent winning threshold ends. -/
  low : Fin 3 → ℝ
  /-- Distance along leg `r` where the outward 2-agent winning threshold ends. -/
  high : Fin 3 → ℝ
  /-- `low r ≥ 0` on every leg. -/
  low_nonneg : ∀ r, 0 ≤ low r
  /-- `low r ≤ high r` on every leg. -/
  low_le_high : ∀ r, low r ≤ high r
  /-- `high r` does not exceed the length of leg `r`. -/
  high_le_dist : ∀ r, high r ≤ dist T.center (T.leaf r)
  /-- Exclusivity at the center: if `0 < low r`, then `high s = 0` on both other legs `s ≠ r`. -/
  exclusive_legs : ∀ {r s : Fin 3}, r ≠ s → 0 < low r → high s = 0

section TripodGeometry

variable {V : Type*} [Finite V] {W : WeightedGraph V} {T : Tripod W}

private lemma mem_inter_eq_center {r s : Fin 3} (hrs : r ≠ s) {x : MetricGraph W}
    (hr : x ∈ interval T.center (T.leaf r)) (hs : x ∈ interval T.center (T.leaf s)) :
    x = T.center :=
  Set.mem_singleton_iff.mp (T.inter_eq hrs ▸ ⟨hr, hs⟩)

private lemma leg_unique_of_ne_center {r s : Fin 3} {x : MetricGraph W} (hx : x ≠ T.center)
    (hr : x ∈ interval T.center (T.leaf r)) (hs : x ∈ interval T.center (T.leaf s)) :
    r = s := by
  exact by_contra fun hrs => hx (mem_inter_eq_center hrs hr hs)

private lemma center_mem_interval_of_ne_leg (hT : W.graph.IsTree) {r s : Fin 3} (hrs : r ≠ s)
    {x y : MetricGraph W}
    (hx : x ∈ interval T.center (T.leaf r)) (hy : y ∈ interval T.center (T.leaf s)) :
    T.center ∈ interval x y := by
  have hmr : treeMedian hT T.center x y ∈ interval T.center (T.leaf r) :=
    interval_subset_of_mem hT (left_mem_interval _ _) hx (treeMedian_mem_xy hT T.center x y)
  have hms : treeMedian hT T.center x y ∈ interval T.center (T.leaf s) :=
    interval_subset_of_mem hT (left_mem_interval _ _) hy
      (interval_comm y T.center ▸ treeMedian_mem_zx hT T.center x y)
  exact mem_inter_eq_center hrs hmr hms ▸ treeMedian_mem_yz hT T.center x y

private lemma mem_branch_center_leaf_iff (hT : W.graph.IsTree) (r : Fin 3) (x : MetricGraph W) :
    x ∈ branch T.center (T.leaf r) ↔ x ∈ interval T.center (T.leaf r) ∧ x ≠ T.center := by
  refine ⟨fun hx => ?_, fun ⟨hx, hxc⟩ hc => ?_⟩
  · obtain ⟨s, hs⟩ := T.cover x
    rcases eq_or_ne r s with rfl | hrs
    · exact ⟨hs, fun h => notMem_branch_self T.center (T.leaf r) (h ▸ hx)⟩
    · exact (hx (center_mem_interval_of_ne_leg hT hrs (right_mem_interval _ _) hs)).elim
  · rw [mem_interval_iff, _root_.dist_comm x (T.leaf r)] at hx
    rw [mem_interval_iff, _root_.dist_comm (T.leaf r) T.center] at hc
    linarith [dist_pos.mpr hxc.symm, dist_triangle (T.leaf r) T.center x]

private lemma mem_branch_outward_iff (hT : W.graph.IsTree) {r : Fin 3} {y : MetricGraph W}
    (hy : y ∈ interval T.center (T.leaf r)) (_hyl : y ≠ T.leaf r) (x : MetricGraph W) :
    x ∈ branch y (T.leaf r) ↔
      x ∈ interval T.center (T.leaf r) ∧ dist T.center y < dist T.center x := by
  refine ⟨fun hx => ?_, fun ⟨hx, hlt⟩ hy_lx => ?_⟩
  · obtain ⟨s, hs⟩ := T.cover x
    rcases eq_or_ne r s with rfl | hrs
    · refine ⟨hs, lt_of_not_ge fun hdx => hx ?_⟩
      have hx_cy := mem_interval_of_mem_interval_dist_le hT hs hy hdx
      rw [interval_comm, mem_interval_iff]
      rw [mem_interval_iff] at hx_cy hy hs
      linarith
    · have hc_lx := center_mem_interval_of_ne_leg hT hrs (right_mem_interval _ _) hs
      exact (hx (interval_subset_of_mem hT (left_mem_interval _ _) hc_lx
        (interval_comm T.center (T.leaf r) ▸ hy))).elim
  · have hy_cx := mem_interval_of_mem_interval_dist_le hT hy hx hlt.le
    rw [mem_interval_iff] at hy hx hy_cx
    rw [mem_interval_iff, _root_.dist_comm (T.leaf r) y, _root_.dist_comm (T.leaf r) x] at hy_lx
    linarith

private lemma mem_branch_inward_iff (hT : W.graph.IsTree) {r : Fin 3} {y : MetricGraph W}
    (hy : y ∈ interval T.center (T.leaf r)) (hyc : y ≠ T.center) (x : MetricGraph W) :
    x ∈ branch y T.center ↔
      x ≠ y ∧ ¬ (x ∈ interval T.center (T.leaf r) ∧ dist T.center y < dist T.center x) := by
  refine ⟨fun hx => ⟨fun h => notMem_branch_self y T.center (h ▸ hx), fun ⟨hxr, hlt⟩ =>
    hx (mem_interval_of_mem_interval_dist_le hT hy hxr hlt.le)⟩, fun ⟨hxy, hnot⟩ hy_cx => ?_⟩
  obtain ⟨s, hs⟩ := T.cover x
  rcases eq_or_ne r s with rfl | hrs
  · have hle : dist T.center x ≤ dist T.center y := le_of_not_gt fun hgt => hnot ⟨hs, hgt⟩
    rw [mem_interval_iff] at hy_cx
    exact hxy (eq_of_mem_interval_dist_eq hT hs hy
      (le_antisymm hle (by linarith [dist_nonneg (x := y) (y := x)])))
  · have hc_yx := center_mem_interval_of_ne_leg hT hrs hy hs
    rw [mem_interval_iff] at hy_cx
    rw [mem_interval_iff, _root_.dist_comm y T.center] at hc_yx
    linarith [dist_pos.mpr hyc.symm]

private lemma dist_center_le_leaf {r : Fin 3} {x : MetricGraph W}
    (hx : x ∈ interval T.center (T.leaf r)) :
    dist T.center x ≤ dist T.center (T.leaf r) := by
  linarith [mem_interval_iff.mp hx, dist_nonneg (x := x) (y := T.leaf r)]

private lemma branch_eq_outward_or_inward (hT : W.graph.IsTree) {r : Fin 3} {y q : MetricGraph W}
    (hy : y ∈ interval T.center (T.leaf r)) (hyc : y ≠ T.center) (hqy : q ≠ y) :
    (y ≠ T.leaf r ∧ branch y q = branch y (T.leaf r)) ∨ branch y q = branch y T.center := by
  by_cases h : q ∈ interval T.center (T.leaf r) ∧ dist T.center y < dist T.center q
  · have hyl : y ≠ T.leaf r := fun e => (e ▸ h.2).not_ge (dist_center_le_leaf h.1)
    exact Or.inl ⟨hyl, branch_eq_of_mem hT ((mem_branch_outward_iff hT hy hyl q).mpr h)⟩
  · exact Or.inr (branch_eq_of_mem hT ((mem_branch_inward_iff hT hy hyc q).mpr ⟨hqy, h⟩))

private lemma branch_center_eq_leaf (hT : W.graph.IsTree) {q : MetricGraph W} (hqc : q ≠ T.center) :
    ∃ r : Fin 3, branch T.center q = branch T.center (T.leaf r) :=
  let ⟨r, hr⟩ := T.cover q
  ⟨r, branch_eq_of_mem hT ((mem_branch_center_leaf_iff hT r q).mpr ⟨hr, hqc⟩)⟩

private lemma branch_center_ne_of_ne (hT : W.graph.IsTree) {r s : Fin 3} (hrs : r ≠ s) :
    branch T.center (T.leaf r) ≠ branch T.center (T.leaf s) := fun heq =>
  T.leaf_ne_center r (mem_inter_eq_center hrs (right_mem_interval _ _)
    ((mem_branch_center_leaf_iff hT s (T.leaf r)).mp
      (heq ▸ mem_branch_self (T.leaf_ne_center r))).1)

private lemma branch_outward_ne_inward (hT : W.graph.IsTree) {r : Fin 3} {y : MetricGraph W}
    (hy : y ∈ interval T.center (T.leaf r)) (hyc : y ≠ T.center) (hyl : y ≠ T.leaf r) :
    branch y (T.leaf r) ≠ branch y T.center := fun heq => by
  have hnot := ((mem_branch_inward_iff hT hy hyc (T.leaf r)).mp (heq ▸ mem_branch_self hyl.symm)).2
  rw [mem_interval_iff] at hy
  exact hnot ⟨right_mem_interval _ _, by linarith [dist_pos.mpr hyl]⟩

private lemma exists_point_on_leg_dist (hT : W.graph.IsTree) (r : Fin 3) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ dist T.center (T.leaf r)) :
    ∃ p ∈ interval T.center (T.leaf r), dist T.center p = d := by
  obtain ⟨φ, hφ_iso, hφ0, _, hφ_range⟩ := exists_isometry_interval hT T.center (T.leaf r)
  let dPt : Set.Icc (0 : ℝ) (dist T.center (T.leaf r)) := ⟨d, hd0, hd⟩
  refine ⟨φ dPt, hφ_range ▸ Set.mem_range_self dPt, ?_⟩
  rw [← hφ0, hφ_iso.dist_eq, Subtype.dist_eq, Real.dist_eq]
  simpa only [zero_sub, abs_neg] using abs_of_nonneg hd0

end TripodGeometry

/-! ### `ThreeLeafScheme` to `TreeEMVS` -/

namespace ThreeLeafScheme

variable {V : Type*} [Finite V] {W : WeightedGraph V} {T : Tripod W}

/-- Outward winning predicate at distance `d` along leg `r` for coalition `S`. -/
private def outwardWin (P : ThreeLeafScheme T) (r : Fin 3) (d : ℝ) (S : Finset (Fin 3)) : Prop :=
  (d < P.low r ∧ 1 ≤ S.card) ∨ (d < P.high r ∧ 2 ≤ S.card) ∨ 3 ≤ S.card

/-- Inward winning predicate at distance `d` along leg `r` for coalition `S`. -/
private def inwardWin (P : ThreeLeafScheme T) (r : Fin 3) (d : ℝ) (S : Finset (Fin 3)) : Prop :=
  (P.high r < d ∧ 1 ≤ S.card) ∨ (P.low r < d ∧ 2 ≤ S.card) ∨ 3 ≤ S.card

/-- **Dichotomy** for `ThreeLeafScheme` (after [SchummerVohra2007], Exercise 10.5, p. 265): every
`ThreeLeafScheme` on a 3-leaved tree has either positive `low` on one leg `r` with zero `low` and
`high` on both other legs (single-leg two-phantom parameters) or `low = 0` on all three legs
(three-leg-cap parameters). -/
theorem dichotomy (P : ThreeLeafScheme T) :
    (∃ r : Fin 3, 0 < P.low r ∧ ∀ s : Fin 3, s ≠ r → P.low s = 0 ∧ P.high s = 0) ∨
      (∀ r : Fin 3, P.low r = 0) := by
  by_cases h : ∃ r : Fin 3, 0 < P.low r
  · obtain ⟨r, hr⟩ := h
    refine Or.inl ⟨r, hr, fun s hsr => ?_⟩
    have hhigh : P.high s = 0 := P.exclusive_legs hsr.symm hr
    exact ⟨le_antisymm ((P.low_le_high s).trans_eq hhigh) (P.low_nonneg s), hhigh⟩
  · push Not at h
    exact Or.inr fun r => le_antisymm (h r) (P.low_nonneg r)

private lemma high_nonneg (P : ThreeLeafScheme T) (r : Fin 3) : 0 ≤ P.high r :=
  (P.low_nonneg r).trans (P.low_le_high r)

private lemma low_eq_zero_of_high_pos (P : ThreeLeafScheme T) {r s : Fin 3} (hrs : r ≠ s)
    (hpos : 0 < P.high r) : P.low s = 0 :=
  le_antisymm (le_of_not_gt fun hls => hpos.ne' (P.exclusive_legs hrs.symm hls)) (P.low_nonneg s)

private abbrev toTreeEMVSWin (P : ThreeLeafScheme T)
    (y q : MetricGraph W) (S : Finset (Fin 3)) : Prop :=
  (∃ r : Fin 3, y ∈ interval T.center (T.leaf r) ∧ y ≠ T.leaf r ∧
    q ∈ branch y (T.leaf r) ∧ P.outwardWin r (dist T.center y) S) ∨
  (∃ r : Fin 3, y ∈ interval T.center (T.leaf r) ∧ y ≠ T.center ∧
    q ∈ branch y T.center ∧ P.inwardWin r (dist T.center y) S)

private theorem toTreeEMVS_branch_eq (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    {y q₁ q₂ : MetricGraph W} (hq1 : q₁ ≠ y) (hq2 : q₂ ≠ y) (hbr : branch y q₁ = branch y q₂) :
    P.toTreeEMVSWin y q₁ = P.toTreeEMVSWin y q₂ := by
  funext S
  apply propext
  constructor
  · rintro (⟨r, hy, hyl, hq, hw⟩ | ⟨r, hy, hyc, hq, hw⟩)
    · exact Or.inl ⟨r, hy, hyl, (hbr.symm.trans (branch_eq_of_mem hT hq)) ▸ mem_branch_self hq2, hw⟩
    · exact Or.inr ⟨r, hy, hyc, (hbr.symm.trans (branch_eq_of_mem hT hq)) ▸ mem_branch_self hq2, hw⟩
  · rintro (⟨r, hy, hyl, hq, hw⟩ | ⟨r, hy, hyc, hq, hw⟩)
    · exact Or.inl ⟨r, hy, hyl, (hbr.trans (branch_eq_of_mem hT hq)) ▸ mem_branch_self hq1, hw⟩
    · exact Or.inr ⟨r, hy, hyc, (hbr.trans (branch_eq_of_mem hT hq)) ▸ mem_branch_self hq1, hw⟩

private theorem toTreeEMVS_empty_false (P : ThreeLeafScheme T)
    {y q : MetricGraph W} (_ : q ≠ y) : ¬ P.toTreeEMVSWin y q ∅ := by
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> simp at h

private theorem toTreeEMVS_univ_true (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    {y q : MetricGraph W} (hqy : q ≠ y) : P.toTreeEMVSWin y q Finset.univ := by
  obtain ⟨r, hy⟩ := T.cover y
  by_cases hyc : y = T.center
  · subst hyc
    obtain ⟨s, hs⟩ := branch_center_eq_leaf hT hqy
    exact Or.inl ⟨s, left_mem_interval _ _, (T.leaf_ne_center s).symm,
      hs ▸ mem_branch_self hqy, Or.inr (Or.inr (by decide))⟩
  · rcases branch_eq_outward_or_inward hT hy hyc hqy with ⟨hyl, hbr⟩ | hbr
    · exact Or.inl ⟨r, hy, hyl, hbr ▸ mem_branch_self hqy, Or.inr (Or.inr (by decide))⟩
    · exact Or.inr ⟨r, hy, hyc, hbr ▸ mem_branch_self hqy, Or.inr (Or.inr (by decide))⟩

private lemma card3_win_mono {p₁ q₁ p₂ q₂ : Prop} {S₁ S₂ : Finset (Fin 3)}
    (hp : p₁ → p₂) (hq : q₁ → q₂) (hcard : S₁.card ≤ S₂.card)
    (h : (p₁ ∧ 1 ≤ S₁.card) ∨ (q₁ ∧ 2 ≤ S₁.card) ∨ 3 ≤ S₁.card) :
    (p₂ ∧ 1 ≤ S₂.card) ∨ (q₂ ∧ 2 ≤ S₂.card) ∨ 3 ≤ S₂.card := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact Or.inl ⟨hp h1, h2.trans hcard⟩
  · exact Or.inr (Or.inl ⟨hq h1, h2.trans hcard⟩)
  · exact Or.inr (Or.inr (h.trans hcard))

private theorem toTreeEMVS_mono (P : ThreeLeafScheme T)
    {y q : MetricGraph W} {S S' : Finset (Fin 3)} (_ : q ≠ y) (hST : S ⊆ S')
    (hw : P.toTreeEMVSWin y q S) : P.toTreeEMVSWin y q S' :=
  hw.imp
    (fun ⟨r, hy, hyl, hq, h⟩ => ⟨r, hy, hyl, hq, card3_win_mono id id (Finset.card_le_card hST) h⟩)
    (fun ⟨r, hy, hyc, hq, h⟩ => ⟨r, hy, hyc, hq, card3_win_mono id id (Finset.card_le_card hST) h⟩)

private theorem toTreeEMVS_nesting (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    {y₁ q₁ y₂ q₂ : MetricGraph W} {S : Finset (Fin 3)}
    (hq1 : q₁ ≠ y₁) (_ : q₂ ≠ y₂) (hsub : branch y₂ q₂ ⊆ branch y₁ q₁)
    (hw : P.toTreeEMVSWin y₂ q₂ S) : P.toTreeEMVSWin y₁ q₁ S := by
  rcases hw with ⟨r₂, hy₂, hyl₂, hq₂_mem, hw₂⟩ | ⟨r₂, hy₂, hyc₂, hq₂_mem, hw₂⟩
  · rw [branch_eq_of_mem hT hq₂_mem] at hsub
    have hlr2_mem : T.leaf r₂ ∈ branch y₁ q₁ := hsub (mem_branch_self hyl₂.symm)
    have hbr1 : branch y₁ q₁ = branch y₁ (T.leaf r₂) := (branch_eq_of_mem hT hlr2_mem).symm
    by_cases hy1_leg : y₁ ∈ interval T.center (T.leaf r₂)
    · have hyl1 : y₁ ≠ T.leaf r₂ := fun h => notMem_branch_self y₁ q₁ (h ▸ hlr2_mem)
      have hdy : dist T.center y₁ ≤ dist T.center y₂ := by_contra fun hgt =>
        notMem_branch_self y₁ q₁ (hsub ((mem_branch_outward_iff hT hy₂ hyl₂ y₁).mpr
          ⟨hy1_leg, lt_of_not_ge hgt⟩))
      exact Or.inl ⟨r₂, hy1_leg, hyl1, hbr1 ▸ mem_branch_self hq1,
        card3_win_mono hdy.trans_lt hdy.trans_lt le_rfl hw₂⟩
    · obtain ⟨r₁, hy₁⟩ := T.cover y₁
      have hr12 : r₁ ≠ r₂ := fun h => hy1_leg (h ▸ hy₁)
      have hy1_eq : y₁ ≠ T.center := fun h => hy1_leg (h ▸ left_mem_interval _ _)
      have hlr2_in : T.leaf r₂ ∈ branch y₁ T.center :=
        (mem_branch_inward_iff hT hy₁ hy1_eq (T.leaf r₂)).mpr
          ⟨fun h => T.leaf_ne_center r₂
            (mem_inter_eq_center hr12 (h ▸ hy₁) (right_mem_interval _ _)),
            fun ⟨h, _⟩ => T.leaf_ne_center r₂ (mem_inter_eq_center hr12 h (right_mem_interval _ _))⟩
      have hbr1_in : branch y₁ q₁ = branch y₁ T.center := hbr1.trans (branch_eq_of_mem hT hlr2_in)
      exact Or.inr ⟨r₁, hy₁, hy1_eq, hbr1_in ▸ mem_branch_self hq1, card3_win_mono
        (fun h => P.exclusive_legs hr12.symm (dist_nonneg (x := T.center) (y := y₂) |>.trans_lt h) ▸
          dist_pos.mpr hy1_eq.symm)
        (fun h => P.low_eq_zero_of_high_pos hr12.symm
          (dist_nonneg (x := T.center) (y := y₂) |>.trans_lt h) ▸
          dist_pos.mpr hy1_eq.symm) le_rfl hw₂⟩
  · rw [branch_eq_of_mem hT hq₂_mem] at hsub
    have hc_mem : T.center ∈ branch y₁ q₁ := hsub (mem_branch_self hyc₂.symm)
    have hy1c : y₁ ≠ T.center := fun h => notMem_branch_self y₁ q₁ (h ▸ hc_mem)
    obtain ⟨r₁, hy₁⟩ := T.cover y₁
    have hbr1_in : branch y₁ q₁ = branch y₁ T.center := (branch_eq_of_mem hT hc_mem).symm
    rcases eq_or_ne r₁ r₂ with rfl | hr12
    · have hdy : dist T.center y₂ ≤ dist T.center y₁ := by_contra fun hlt =>
        notMem_branch_self y₁ q₁ (hsub ((mem_branch_inward_iff hT hy₂ hyc₂ y₁).mpr
          ⟨fun h => hlt (h ▸ le_rfl), fun h => (lt_of_not_ge hlt).not_gt h.2⟩))
      exact Or.inr ⟨r₁, hy₁, hy1c, hbr1_in ▸ mem_branch_self hq1,
        card3_win_mono (·.trans_le hdy) (·.trans_le hdy) le_rfl hw₂⟩
    · exact absurd (hsub ((mem_branch_inward_iff hT hy₂ hyc₂ y₁).mpr
        ⟨fun h => hy1c (mem_inter_eq_center hr12 hy₁ (h ▸ hy₂)),
          fun h => hy1c (mem_inter_eq_center hr12 hy₁ h.1)⟩)) (notMem_branch_self y₁ q₁)

private theorem card3_win_compl {p₁ q₁ p₂ q₂ : Prop} {S : Finset (Fin 3)}
    (hp : ¬ p₁ → q₂) (hq : ¬ q₁ → p₂)
    (hnot : ¬ ((p₁ ∧ 1 ≤ S.card) ∨ (q₁ ∧ 2 ≤ S.card) ∨ 3 ≤ S.card)) :
    (p₂ ∧ 1 ≤ Sᶜ.card) ∨ (q₂ ∧ 2 ≤ Sᶜ.card) ∨ 3 ≤ Sᶜ.card := by
  have hcard_c : Sᶜ.card = 3 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hSle : S.card ≤ 3 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  by_cases h0 : S.card = 0
  · exact Or.inr (Or.inr (by omega))
  · by_cases h1 : S.card = 1
    · exact Or.inr (Or.inl ⟨hp fun h => hnot (Or.inl ⟨h, by omega⟩), by omega⟩)
    · by_cases h2 : S.card = 2
      · exact Or.inl ⟨hq fun h => hnot (Or.inr (Or.inl ⟨h, by omega⟩)), by omega⟩
      · exact absurd (Or.inr (Or.inr (by omega))) hnot

private theorem toTreeEMVS_duality (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    {y₁ y₂ : MetricGraph W} {S : Finset (Fin 3)}
    (h12 : y₁ ≠ y₂) (hnot : ¬ P.toTreeEMVSWin y₁ y₂ S) : P.toTreeEMVSWin y₂ y₁ Sᶜ := by
  by_cases hsame : ∃ r : Fin 3,
      y₁ ∈ interval T.center (T.leaf r) ∧ y₂ ∈ interval T.center (T.leaf r)
  · obtain ⟨r, hy₁, hy₂⟩ := hsame
    rcases lt_or_gt_of_ne (fun h => h12 (eq_of_mem_interval_dist_eq hT hy₁ hy₂ h)) with hlt | hgt
    · have hyl1 : y₁ ≠ T.leaf r := fun h => hlt.not_ge (h ▸ dist_center_le_leaf hy₂)
      have hy2c : y₂ ≠ T.center := fun h => (h ▸ hlt).not_ge (by simp)
      have hnot_out : ¬ P.outwardWin r (dist T.center y₁) S := fun hw =>
        hnot (Or.inl ⟨r, hy₁, hyl1, (mem_branch_outward_iff hT hy₁ hyl1 y₂).mpr ⟨hy₂, hlt⟩, hw⟩)
      exact Or.inr ⟨r, hy₂, hy2c,
        (mem_branch_inward_iff hT hy₂ hy2c y₁).mpr ⟨h12, fun h => hlt.not_gt h.2⟩,
        card3_win_compl (fun h => (le_of_not_gt h).trans_lt hlt)
          (fun h => (le_of_not_gt h).trans_lt hlt) hnot_out⟩
    · have hyl2 : y₂ ≠ T.leaf r := fun h => hgt.not_ge (h ▸ dist_center_le_leaf hy₁)
      have hy1c : y₁ ≠ T.center := fun h => (h ▸ hgt).not_ge (by simp)
      have hnot_in : ¬ P.inwardWin r (dist T.center y₁) S := fun hw =>
        hnot (Or.inr ⟨r, hy₁, hy1c,
          (mem_branch_inward_iff hT hy₁ hy1c y₂).mpr ⟨h12.symm, fun h => hgt.not_gt h.2⟩, hw⟩)
      exact Or.inl ⟨r, hy₂, hyl2, (mem_branch_outward_iff hT hy₂ hyl2 y₁).mpr ⟨hy₁, hgt⟩,
        card3_win_compl (fun h => hgt.trans_le (le_of_not_gt h))
          (fun h => hgt.trans_le (le_of_not_gt h)) hnot_in⟩
  · obtain ⟨r₁, hy₁⟩ := T.cover y₁
    obtain ⟨r₂, hy₂⟩ := T.cover y₂
    have hr12 : r₁ ≠ r₂ := fun h => hsame ⟨r₁, hy₁, h ▸ hy₂⟩
    have hy1c : y₁ ≠ T.center := fun h => hsame ⟨r₂, h ▸ left_mem_interval _ _, hy₂⟩
    have hy2c : y₂ ≠ T.center := fun h => hsame ⟨r₁, hy₁, h ▸ left_mem_interval _ _⟩
    have hnot_in : ¬ P.inwardWin r₁ (dist T.center y₁) S := fun hw =>
      hnot (Or.inr ⟨r₁, hy₁, hy1c, (mem_branch_inward_iff hT hy₁ hy1c y₂).mpr
        ⟨h12.symm, fun h => hy2c (mem_inter_eq_center hr12 h.1 hy₂)⟩, hw⟩)
    exact Or.inr ⟨r₂, hy₂, hy2c, (mem_branch_inward_iff hT hy₂ hy2c y₁).mpr
      ⟨h12, fun h => hy1c (mem_inter_eq_center hr12 hy₁ h.1)⟩,
      card3_win_compl
        (fun h => P.low_eq_zero_of_high_pos hr12
          ((dist_pos.mpr hy1c.symm).trans_le (le_of_not_gt h)) ▸ dist_pos.mpr hy2c.symm)
        (fun h => P.exclusive_legs hr12
          ((dist_pos.mpr hy1c.symm).trans_le (le_of_not_gt h)) ▸ dist_pos.mpr hy2c.symm)
        hnot_in⟩

private theorem toTreeEMVS_exclusive (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    {y q₁ q₂ : MetricGraph W} {S : Finset (Fin 3)}
    (_ : q₁ ≠ y) (_ : q₂ ≠ y) (hbr : branch y q₁ ≠ branch y q₂) :
    ¬ (P.toTreeEMVSWin y q₁ S ∧ P.toTreeEMVSWin y q₂ Sᶜ) := by
  have hcard_c : Sᶜ.card = 3 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hSle : S.card ≤ 3 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  rintro ⟨hw1, hw2⟩
  rcases hw1 with ⟨r₁, hy₁, hyl₁, hq1_m, h1⟩ | ⟨r₁, hy₁, hyc₁, hq1_m, h1⟩ <;>
  rcases hw2 with ⟨r₂, hy₂, hyl₂, hq2_m, h2⟩ | ⟨r₂, hy₂, hyc₂, hq2_m, h2⟩
  · have hr12 : r₁ ≠ r₂ := fun h =>
      hbr ((branch_eq_of_mem hT hq1_m).trans (h ▸ (branch_eq_of_mem hT hq2_m).symm))
    obtain rfl : y = T.center := mem_inter_eq_center hr12 hy₁ hy₂
    rw [_root_.dist_self] at h1 h2
    rcases h1 with ⟨hl1, hc1⟩ | ⟨hh1, hc1⟩ | hc1 <;>
    rcases h2 with ⟨hl2, hc2⟩ | ⟨hh2, hc2⟩ | hc2 <;>
      first
      | omega
      | linarith [P.exclusive_legs hr12 hl1, P.low_le_high r₂]
      | linarith [P.exclusive_legs hr12.symm hl2]
  · obtain rfl := leg_unique_of_ne_center hyc₂ hy₁ hy₂
    rcases h1 with ⟨hl1, hc1⟩ | ⟨hh1, hc1⟩ | hc1 <;>
    rcases h2 with ⟨hh2, hc2⟩ | ⟨hl2, hc2⟩ | hc2 <;>
      first | omega | linarith [P.low_le_high r₁]
  · obtain rfl := leg_unique_of_ne_center hyc₁ hy₁ hy₂
    rcases h1 with ⟨hh1, hc1⟩ | ⟨hl1, hc1⟩ | hc1 <;>
    rcases h2 with ⟨hl2, hc2⟩ | ⟨hh2, hc2⟩ | hc2 <;>
      first | omega | linarith [P.low_le_high r₁]
  · exact hbr ((branch_eq_of_mem hT hq1_m).trans (branch_eq_of_mem hT hq2_m).symm)

private theorem toTreeEMVS_open_interior_outward (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    {y q : MetricGraph W} {S : Finset (Fin 3)} {r : Fin 3}
    (hy : y ∈ interval T.center (T.leaf r)) (hyl : y ≠ T.leaf r)
    (hq_m : q ∈ branch y (T.leaf r)) (h : P.outwardWin r (dist T.center y) S) :
    ∃ p ∈ interval y q, p ≠ y ∧ p ≠ q ∧ P.toTreeEMVSWin p q S := by
  have hq_info := (mem_branch_outward_iff hT hy hyl q).mp hq_m
  have hdyq : dist T.center y < dist T.center q := hq_info.2
  have hd_le_l : dist T.center q ≤ dist T.center (T.leaf r) := dist_center_le_leaf hq_info.1
  have htarget : ∃ t : ℝ, dist T.center y < t ∧ t < dist T.center q ∧ P.outwardWin r t S := by
    rcases h with ⟨hl, hc⟩ | ⟨hh, hc⟩ | hc
    · exact ⟨(dist T.center y + min (dist T.center q) (P.low r)) / 2, by linarith [lt_min hdyq hl],
        by linarith [min_le_left (dist T.center q) (P.low r), lt_min hdyq hl],
        Or.inl ⟨by linarith [min_le_right (dist T.center q) (P.low r), lt_min hdyq hl], hc⟩⟩
    · exact ⟨(dist T.center y + min (dist T.center q) (P.high r)) / 2, by linarith [lt_min hdyq hh],
        by linarith [min_le_left (dist T.center q) (P.high r), lt_min hdyq hh],
        Or.inr (Or.inl ⟨by
          linarith [min_le_right (dist T.center q) (P.high r), lt_min hdyq hh], hc⟩)⟩
    · exact ⟨(dist T.center y + dist T.center q) / 2, by linarith, by linarith, Or.inr (Or.inr hc)⟩
  obtain ⟨t, hyt, htq, hwt⟩ := htarget
  obtain ⟨p, hp_leg, hdp⟩ := exists_point_on_leg_dist hT r (dist_nonneg.trans hyt.le)
    (htq.le.trans hd_le_l)
  have hpy : p ≠ y := fun h => hyt.ne (h ▸ hdp)
  have hpq : p ≠ q := fun h => htq.ne' (h ▸ hdp)
  have hpl : p ≠ T.leaf r := fun h => (htq.trans_le hd_le_l).ne' (h ▸ hdp)
  have hp_int : p ∈ interval y q := by
    rw [mem_interval_iff, interval_dist_eq_abs hT hy hp_leg,
      interval_dist_eq_abs hT hp_leg hq_info.1, interval_dist_eq_abs hT hy hq_info.1, hdp,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  exact ⟨p, hp_int, hpy, hpq, Or.inl ⟨r, hp_leg, hpl,
    (mem_branch_outward_iff hT hp_leg hpl q).mpr ⟨hq_info.1, hdp ▸ htq⟩, hdp ▸ hwt⟩⟩

private theorem toTreeEMVS_open_interior_inward (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    {y q : MetricGraph W} {S : Finset (Fin 3)} {r : Fin 3}
    (hy : y ∈ interval T.center (T.leaf r)) (hyc : y ≠ T.center)
    (hq_m : q ∈ branch y T.center) (h : P.inwardWin r (dist T.center y) S) :
    ∃ p ∈ interval y q, p ≠ y ∧ p ≠ q ∧ P.toTreeEMVSWin p q S := by
  classical
  have hq_info := (mem_branch_inward_iff hT hy hyc q).mp hq_m
  let d₀ : ℝ := if q ∈ interval T.center (T.leaf r) then dist T.center q else 0
  have hd0_lt : d₀ < dist T.center y := by
    dsimp only [d₀]
    split_ifs with hqr
    · by_contra hge
      rcases (le_of_not_gt hge).eq_or_lt with heq | hlt
      · exact hq_info.1 (eq_of_mem_interval_dist_eq hT hqr hy heq.symm)
      · exact hq_info.2 ⟨hqr, hlt⟩
    · exact dist_pos.mpr hyc.symm
  have hd0_nonneg : 0 ≤ d₀ := by
    dsimp only [d₀]
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  have htarget : ∃ t : ℝ, d₀ < t ∧ t < dist T.center y ∧ P.inwardWin r t S := by
    rcases h with ⟨hh, hc⟩ | ⟨hl, hc⟩ | hc
    · exact ⟨(max d₀ (P.high r) + dist T.center y) / 2,
        by linarith [le_max_left d₀ (P.high r), max_lt hd0_lt hh], by linarith [max_lt hd0_lt hh],
        Or.inl ⟨by linarith [le_max_right d₀ (P.high r), max_lt hd0_lt hh], hc⟩⟩
    · exact ⟨(max d₀ (P.low r) + dist T.center y) / 2,
        by linarith [le_max_left d₀ (P.low r), max_lt hd0_lt hl], by linarith [max_lt hd0_lt hl],
        Or.inr (Or.inl ⟨by linarith [le_max_right d₀ (P.low r), max_lt hd0_lt hl], hc⟩)⟩
    · exact ⟨(d₀ + dist T.center y) / 2, by linarith, by linarith, Or.inr (Or.inr hc)⟩
  obtain ⟨t, hd0t, hty, hwt⟩ := htarget
  obtain ⟨p, hp_leg, hdp⟩ := exists_point_on_leg_dist hT r (hd0_nonneg.trans hd0t.le)
    (hty.le.trans (dist_center_le_leaf hy))
  have hpy : p ≠ y := fun h => hty.ne' (h ▸ hdp)
  have hpc : p ≠ T.center := fun h =>
    (hd0_nonneg.trans_lt hd0t).ne ((_root_.dist_self T.center).symm.trans (h ▸ hdp))
  have hpq : p ≠ q := by
    rintro rfl
    simp only [d₀, hp_leg, ↓reduceIte] at hd0t
    exact hd0t.ne hdp
  have hp_int : p ∈ interval y q := by
    by_cases hqr : q ∈ interval T.center (T.leaf r)
    · simp only [d₀, hqr, ↓reduceIte] at hd0t
      rw [mem_interval_iff, interval_dist_eq_abs hT hy hp_leg,
        interval_dist_eq_abs hT hp_leg hqr, interval_dist_eq_abs hT hy hqr, hdp,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · obtain ⟨s, hs⟩ := T.cover q
      exact interval_subset_of_mem hT (left_mem_interval _ _)
        (center_mem_interval_of_ne_leg hT (fun (h : r = s) => hqr (h ▸ hs)) hy hs)
        (interval_comm T.center y ▸
          mem_interval_of_mem_interval_dist_le hT hp_leg hy (hdp ▸ hty.le))
  have hq_br : q ∈ branch p T.center :=
    (mem_branch_inward_iff hT hp_leg hpc q).mpr ⟨hpq.symm, fun ⟨hqr, hlt⟩ => by
      simp only [d₀, hqr, ↓reduceIte] at hd0t
      linarith⟩
  exact ⟨p, hp_int, hpy, hpq, Or.inr ⟨r, hp_leg, hpc, hq_br, hdp ▸ hwt⟩⟩

/-- The `TreeEMVS W (Fin 3)` induced by a `ThreeLeafScheme T`. -/
noncomputable def toTreeEMVS (hT : W.graph.IsTree) (P : ThreeLeafScheme T) :
    TreeEMVS W (Fin 3) where
  win := P.toTreeEMVSWin
  branch_eq := P.toTreeEMVS_branch_eq hT
  empty_false := P.toTreeEMVS_empty_false
  univ_true := P.toTreeEMVS_univ_true hT
  mono := P.toTreeEMVS_mono
  nesting := P.toTreeEMVS_nesting hT
  duality := P.toTreeEMVS_duality hT
  exclusive := P.toTreeEMVS_exclusive hT
  open_interior _ hw := hw.elim
    (fun ⟨_, hy, hyl, hq_m, h⟩ => P.toTreeEMVS_open_interior_outward hT hy hyl hq_m h)
    (fun ⟨_, hy, hyc, hq_m, h⟩ => P.toTreeEMVS_open_interior_inward hT hy hyc hq_m h)

/-- Evaluates a `ThreeLeafScheme` via its induced `TreeEMVS`. -/
@[expose] noncomputable def eval [Nonempty V] (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    (x : Fin 3 → MetricGraph W) : MetricGraph W :=
  (P.toTreeEMVS hT).eval hT x

/-- Outward winning characterization of `(P.toTreeEMVS hT).win` along leg `r`. -/
theorem toTreeEMVS_win_outward_iff (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    {r : Fin 3} {y q : MetricGraph W} (hy : y ∈ interval T.center (T.leaf r))
    (hq : q ∈ branch y (T.leaf r)) (S : Finset (Fin 3)) :
    (P.toTreeEMVS hT).win y q S ↔
      (dist T.center y < P.low r ∧ 1 ≤ S.card) ∨
        (dist T.center y < P.high r ∧ 2 ≤ S.card) ∨ 3 ≤ S.card := by
  have hyl : y ≠ T.leaf r := fun h => by
    rw [h, branch_self] at hq
    exact hq
  refine ⟨?_, fun hw => Or.inl ⟨r, hy, hyl, hq, hw⟩⟩
  rintro (⟨r', hy', _, hq', hw⟩ | ⟨r', hy', hyc', hq', _⟩)
  · by_cases hyc : y = T.center
    · subst hyc
      have hr : r' = r := by_contra fun hne =>
        branch_center_ne_of_ne hT hne
          ((branch_eq_of_mem hT hq').symm.trans (branch_eq_of_mem hT hq))
      exact hr ▸ hw
    · exact leg_unique_of_ne_center hyc hy hy' ▸ hw
  · obtain rfl := leg_unique_of_ne_center hyc' hy hy'
    exact absurd ((branch_eq_of_mem hT hq).symm.trans (branch_eq_of_mem hT hq'))
      (branch_outward_ne_inward hT hy hyc' hyl)

/-- Inward winning characterization of `(P.toTreeEMVS hT).win` along leg `r`. -/
theorem toTreeEMVS_win_inward_iff (hT : W.graph.IsTree) (P : ThreeLeafScheme T)
    {r : Fin 3} {y q : MetricGraph W} (hy : y ∈ interval T.center (T.leaf r))
    (hq : q ∈ branch y T.center) (S : Finset (Fin 3)) :
    (P.toTreeEMVS hT).win y q S ↔
      (P.high r < dist T.center y ∧ 1 ≤ S.card) ∨
        (P.low r < dist T.center y ∧ 2 ≤ S.card) ∨ 3 ≤ S.card := by
  have hyc : y ≠ T.center := fun h => by
    rw [h, branch_self] at hq
    exact hq
  refine ⟨?_, fun hw => Or.inr ⟨r, hy, hyc, hq, hw⟩⟩
  rintro (⟨r', hy', hyl', hq', _⟩ | ⟨r', hy', _, _, hw⟩)
  · obtain rfl := leg_unique_of_ne_center hyc hy hy'
    exact absurd ((branch_eq_of_mem hT hq').symm.trans (branch_eq_of_mem hT hq))
      (branch_outward_ne_inward hT hy hyc hyl')
  · exact leg_unique_of_ne_center hyc hy hy' ▸ hw

theorem eval_isGroupStrategyProof [Nonempty V]
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hT : W.graph.IsTree) (P : ThreeLeafScheme T) :
    (Mechanism.deterministic (P.eval hT)).IsGroupStrategyProof :=
  (P.toTreeEMVS hT).eval_isGroupStrategyProof hT

theorem eval_isStrategyProof [Nonempty V]
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hT : W.graph.IsTree) (P : ThreeLeafScheme T) :
    (Mechanism.deterministic (P.eval hT)).IsStrategyProof :=
  (P.eval_isGroupStrategyProof hT).isStrategyProof

theorem eval_surjective [Nonempty V] (hT : W.graph.IsTree) (P : ThreeLeafScheme T) :
    Function.Surjective (P.eval hT) :=
  (P.toTreeEMVS hT).eval_surjective hT

theorem eval_isAnonymous [Nonempty V] (hT : W.graph.IsTree) (P : ThreeLeafScheme T) :
    IsAnonymous (P.eval hT) := by
  intro σ x
  rw [eval, eval]
  refine ((P.toTreeEMVS hT).eval_eq_iff hT (x ∘ σ) ((P.toTreeEMVS hT).eval hT x)).mpr
    fun q hq S hS hw => ?_
  have hS' (i : Fin 3) :
      i ∈ S.map σ.toEmbedding ↔ x i ∈ branch ((P.toTreeEMVS hT).eval hT x) q := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨j, hj, h⟩ => h ▸ (hS j).mp hj, fun hi =>
      ⟨σ.symm i, (hS (σ.symm i)).mpr (by simpa using hi), σ.apply_symm_apply i⟩⟩
  refine (((P.toTreeEMVS hT).eval_eq_iff hT x ((P.toTreeEMVS hT).eval hT x)).mp rfl)
    q hq (S.map σ.toEmbedding) hS' ?_
  rcases hw with ⟨r, hy, hyl, hqm, h⟩ | ⟨r, hy, hyc, hqm, h⟩
  · exact Or.inl ⟨r, hy, hyl, hqm, by simpa only [outwardWin, Finset.card_map] using h⟩
  · exact Or.inr ⟨r, hy, hyc, hqm, by simpa only [inwardWin, Finset.card_map] using h⟩

end ThreeLeafScheme

/-! ### Symmetric path-distance characterization on 3-leaved metric trees -/

section Characterization

variable {V : Type*} [Finite V] {W : WeightedGraph V} {T : Tripod W}

private lemma eval_twoVal_mem_branch_iff [Nonempty V] (hT : W.graph.IsTree)
    (E : TreeEMVS W (Fin 3)) {y q : MetricGraph W} (hqy : q ≠ y) (S : Finset (Fin 3)) :
    E.eval hT (fun i => if i ∈ S then q else y) ∈ branch y q ↔ E.win y q S := by
  let x : Fin 3 → MetricGraph W := fun i => if i ∈ S then q else y
  have hx_iff (i : Fin 3) : i ∈ S ↔ x i ∈ branch y q := by
    by_cases hi : i ∈ S <;> simp [x, hi, mem_branch_self hqy, notMem_branch_self]
  refine ⟨fun hmem => by_contra fun hnot => ?_, fun hw => by_contra fun hnot => ?_⟩
  · have heq : E.eval hT x = y := (E.eval_eq_iff hT x y).mpr fun q' hq' T' hT' hw' => by
      by_cases hbr : branch y q' = branch y q
      · exact hnot (E.branch_eq hq' hqy hbr ▸
          Finset.ext (fun i => (hT' i).trans (hbr ▸ (hx_iff i).symm)) ▸ hw')
      · refine E.empty_false hq' (Finset.eq_empty_of_forall_notMem (fun i hi => ?_) ▸ hw')
        have hx_in := (hT' i).mp hi
        by_cases hiS : i ∈ S <;> simp only [x, hiS, ↓reduceIte] at hx_in
        · exact Set.disjoint_left.mp (branch_disjoint_of_ne hT hbr) hx_in (mem_branch_self hqy)
        · exact notMem_branch_self y q' hx_in
    exact notMem_branch_self y q (Eq.mp (congrArg (· ∈ branch y q) heq) hmem)
  · set z := E.eval hT x
    have hEq := (E.eval_eq_iff hT x z).mp rfl
    have hzy : z ≠ y := fun h => (h ▸ hEq) q hqy S hx_iff hw
    have hy_qz : y ∈ interval q z := Classical.not_not.mp hnot
    have hq_in : q ∈ branch z y := fun hz_yq => by
      rw [mem_interval_iff, _root_.dist_comm q y, _root_.dist_comm q z] at hy_qz
      linarith [mem_interval_iff.mp hz_yq, dist_pos.mpr hzy.symm]
    refine hEq y hzy.symm Finset.univ (fun i => ?_) (E.univ_true hzy.symm)
    by_cases hi : i ∈ S <;> simp [x, hi, hq_in, mem_branch_self hzy.symm]

private lemma win_congr_card_of_isAnonymous [Nonempty V] (hT : W.graph.IsTree)
    (E : TreeEMVS W (Fin 3)) (hanon : IsAnonymous (E.eval hT))
    {y q : MetricGraph W} (hqy : q ≠ y) {S₁ S₂ : Finset (Fin 3)} (hcard : S₁.card = S₂.card) :
    E.win y q S₁ ↔ E.win y q S₂ := by
  rw [← eval_twoVal_mem_branch_iff hT E hqy S₁, ← eval_twoVal_mem_branch_iff hT E hqy S₂,
    hanon.apply_ite_eq_of_card_eq hcard]

/-- Distinct `ThreeLeafScheme` parameterizations induce distinct evaluation maps on a 3-leaved
metric tree. -/
theorem ThreeLeafScheme.eval_injective [Nonempty V] (hT : W.graph.IsTree) :
    Function.Injective (ThreeLeafScheme.eval (T := T) hT) := by
  intro P Q heq
  have hwin {y q : MetricGraph W} (hqy : q ≠ y) (S : Finset (Fin 3)) :
      (P.toTreeEMVS hT).win y q S ↔ (Q.toTreeEMVS hT).win y q S := by
    rw [← eval_twoVal_mem_branch_iff hT (P.toTreeEMVS hT) hqy S,
      ← eval_twoVal_mem_branch_iff hT (Q.toTreeEMVS hT) hqy S]
    exact iff_of_eq (congrArg (· ∈ branch y q) (congrFun heq _))
  have hle (A B : ThreeLeafScheme T)
      (hAB : ∀ {y q : MetricGraph W}, q ≠ y → ∀ S,
        (A.toTreeEMVS hT).win y q S ↔ (B.toTreeEMVS hT).win y q S) (r : Fin 3) :
      A.low r ≤ B.low r ∧ A.high r ≤ B.high r := by
    refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
    · obtain ⟨y, hy, hdy⟩ := exists_point_on_leg_dist (T := T)
        (d := (B.low r + A.low r) / 2) hT r (by linarith [B.low_nonneg r])
        (by linarith [A.low_le_high r, A.high_le_dist r])
      have hyl : y ≠ T.leaf r := fun h => by
        linarith [congrArg (dist T.center) h, A.low_le_high r, A.high_le_dist r]
      have hwB := (B.toTreeEMVS_win_outward_iff hT hy (mem_branch_self hyl.symm) {0}).mp <|
        (hAB hyl.symm {0}).mp <|
          (A.toTreeEMVS_win_outward_iff hT hy (mem_branch_self hyl.symm) {0}).mpr
            (Or.inl ⟨by linarith, by decide⟩)
      rcases hwB with ⟨h, _⟩ | ⟨_, h⟩ | h <;> first | linarith | simp at h
    · obtain ⟨y, hy, hdy⟩ := exists_point_on_leg_dist (T := T)
        (d := (B.high r + A.high r) / 2) hT r (by linarith [B.high_nonneg r])
        (by linarith [A.high_le_dist r])
      have hyl : y ≠ T.leaf r := fun h => by
        linarith [congrArg (dist T.center) h, A.high_le_dist r]
      have hwB := (B.toTreeEMVS_win_outward_iff hT hy (mem_branch_self hyl.symm) {0, 1}).mp <|
        (hAB hyl.symm {0, 1}).mp <|
          (A.toTreeEMVS_win_outward_iff hT hy (mem_branch_self hyl.symm) {0, 1}).mpr
            (Or.inr (Or.inl ⟨by linarith, by decide⟩))
      rcases hwB with ⟨h, _⟩ | ⟨h, _⟩ | h <;> first | linarith [B.low_le_high r] | simp at h
  ext r
  · exact le_antisymm (hle P Q hwin r).1 (hle Q P (fun hq S => (hwin hq S).symm) r).1
  · exact le_antisymm (hle P Q hwin r).2 (hle Q P (fun hq S => (hwin hq S).symm) r).2

/-- Symmetric path-distance (`FacilityLocation`) specialization after [SchummerVohra2007],
Exercise 10.5 (p. 265), building on [SchummerVohra2002], Theorem 1
(`isStrategyProof_and_surjective_iff_exists_treeEMVS`): on a 3-leaved tree metric graph `T`
(`W.graph.IsTree`), a deterministic `3`-agent facility-location mechanism under symmetric
path-distance utilities is strategy-proof, surjective, and anonymous if and only if it is the
evaluation map of a unique `ThreeLeafScheme T`. For the full ordinal tree-single-peaked
characterization of Exercise 10.5, see
`SinglePeaked.Tree.isStrategyProof_surjective_anonymous_iff_threeLeafScheme`
in `CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Tree`. -/
theorem isStrategyProof_surjective_anonymous_iff_threeLeafScheme [Nonempty V]
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hT : W.graph.IsTree) (T : Tripod W) (f : (Fin 3 → MetricGraph W) → MetricGraph W) :
    ((Mechanism.deterministic f).IsStrategyProof ∧ Function.Surjective f ∧ IsAnonymous f) ↔
      ∃! P : ThreeLeafScheme T, f = P.eval hT := by
  refine ⟨fun ⟨hf_sp, hf_onto, hf_anon⟩ => ?_, fun ⟨P, hP, _⟩ =>
    hP ▸ ⟨P.eval_isStrategyProof hT, P.eval_surjective hT, P.eval_isAnonymous hT⟩⟩
  obtain ⟨E, rfl⟩ := (isStrategyProof_and_surjective_iff_exists_treeEMVS hT f).mp ⟨hf_sp, hf_onto⟩
  let c := T.center
  let thr (S : Finset (Fin 3)) (r : Fin 3) : Set ℝ :=
    {0} ∪ {d | ∃ y ∈ interval c (T.leaf r), y ≠ T.leaf r ∧ dist c y = d ∧ E.win y (T.leaf r) S}
  have hle S r : ∀ d ∈ thr S r, d ≤ dist c (T.leaf r) := fun _ h =>
    h.elim (· ▸ dist_nonneg) fun ⟨_, hy, _, e, _⟩ => e ▸ dist_center_le_leaf hy
  have hiff S r {y} (hy : y ∈ interval c (T.leaf r)) (hyl : y ≠ T.leaf r) :
      E.win y (T.leaf r) S ↔ dist c y < sSup (thr S r) := ⟨fun hw =>
    let ⟨p, hp_int, hpy, hpl, hwp⟩ := E.open_interior hyl.symm hw
    have hp := interval_subset_of_mem hT hy (right_mem_interval _ _) hp_int
    (show dist c y < dist c p by
      linarith [mem_interval_iff.mp hy, mem_interval_iff.mp hp_int, mem_interval_iff.mp hp,
        dist_pos.mpr hpy.symm]).trans_le (le_csSup ⟨_, hle S r⟩ (Or.inr ⟨p, hp, hpl, rfl, hwp⟩)),
    fun hlt => let ⟨_, hd, hyd⟩ := (lt_csSup_iff ⟨_, hle S r⟩ ⟨0, Or.inl rfl⟩).mp hlt
    hd.elim (fun h => absurd (h ▸ hyd) dist_nonneg.not_gt) fun ⟨p, hp, hpl, e, hwp⟩ =>
      E.nesting hyl.symm hpl.symm (fun x hx => (mem_branch_outward_iff hT hy hyl x).mpr <|
        ((mem_branch_outward_iff hT hp hpl x).mp hx).imp_right (e ▸ hyd).trans) hwp⟩
  let P : ThreeLeafScheme T := {
    low := fun r => sSup (thr {0} r), high := fun r => sSup (thr {0, 1} r)
    low_nonneg := fun r => le_csSup ⟨_, hle {0} r⟩ (Or.inl rfl)
    high_le_dist := fun r => csSup_le ⟨0, Or.inl rfl⟩ (hle {0, 1} r)
    low_le_high := fun r => csSup_le ⟨0, Or.inl rfl⟩ fun _ hd => le_csSup ⟨_, hle {0, 1} r⟩
      (hd.imp id fun ⟨y, hy, hyl, e, hw⟩ => ⟨y, hy, hyl, e, E.mono hyl.symm (by decide) hw⟩)
    exclusive_legs := fun {r s} hrs hlr => by_contra fun hne =>
      E.exclusive (T.leaf_ne_center r) (T.leaf_ne_center s) (branch_center_ne_of_ne hT hrs)
        ⟨(hiff {0} r (left_mem_interval _ _) (T.leaf_ne_center r).symm).mpr (by simpa using hlr),
         (win_congr_card_of_isAnonymous hT E hf_anon (T.leaf_ne_center s) (by decide)).mp <|
           (hiff {0, 1} s (left_mem_interval _ _) (T.leaf_ne_center s).symm).mpr (by
             simpa using lt_of_le_of_ne (le_csSup ⟨_, hle _ s⟩ (Or.inl rfl)) (Ne.symm hne))⟩ }
  have hwin r {y} (hy : y ∈ interval c (T.leaf r)) (hyl : y ≠ T.leaf r) (S : Finset (Fin 3)) :
      E.win y (T.leaf r) S ↔ P.outwardWin r (dist c y) S := match h : S.card with
    | 0 => by simp [Finset.card_eq_zero.mp h, E.empty_false hyl.symm, ThreeLeafScheme.outwardWin]
    | 1 => by simpa [ThreeLeafScheme.outwardWin, h, hiff {0} r hy hyl] using
        win_congr_card_of_isAnonymous hT E hf_anon hyl.symm (S₁ := S) (S₂ := {0}) (by simp [h])
    | 2 => by simpa [ThreeLeafScheme.outwardWin, h, hiff {0, 1} r hy hyl,
        or_iff_right_of_imp fun h' : dist c y < P.low r => h'.trans_le (P.low_le_high r)] using
        win_congr_card_of_isAnonymous hT E hf_anon hyl.symm (S₁ := S) (S₂ := {0, 1}) (by simp [h])
    | _ + 3 => Finset.eq_univ_of_card S (by linarith [Finset.card_le_univ S, Fintype.card_fin 3]) ▸
        iff_of_true (E.univ_true hyl.symm) (Or.inr (Or.inr (by decide)))
  suffices hf_eq : E.eval hT = P.eval hT from
    ⟨P, hf_eq, fun Q hQ => ThreeLeafScheme.eval_injective hT (hQ.symm.trans hf_eq)⟩
  refine funext fun x => (((P.toTreeEMVS hT).eval_eq_iff hT x (E.eval hT x)).mpr
    fun q hq S hS hw => ((E.eval_eq_iff hT x _).mp rfl) q hq S hS ?_).symm
  rcases hw with ⟨r, hy, hyl, hm, hw⟩ | ⟨r, hy, hyc, hm, hw⟩
  · exact E.branch_eq hq hyl.symm (branch_eq_of_mem hT hm) ▸ (hwin r hy hyl S).mpr hw
  · obtain ⟨p, hp_int, hpy, hpc, hwp⟩ := (P.toTreeEMVS hT).open_interior hyc.symm
      (Or.inr ⟨r, hy, hyc, mem_branch_self hyc.symm, hw⟩)
    have hi := interval_comm (E.eval hT x) c ▸ hp_int
    have hp := interval_subset_of_mem hT (left_mem_interval _ _) hy hi
    have hdp := (lt_add_of_pos_right _ (dist_pos.mpr hpy)).trans_eq (mem_interval_iff.mp hi)
    have hpl : p ≠ T.leaf r := fun h => hdp.not_ge (h ▸ dist_center_le_leaf hy)
    exact E.branch_eq hq hpy ((branch_eq_of_mem hT hm).trans (branch_eq_of_mem hT <|
      (mem_branch_inward_iff hT hy hyc p).mpr ⟨hpy, fun h => hdp.not_gt h.2⟩).symm) ▸
      compl_compl S ▸ E.duality hpy fun h => (P.toTreeEMVS hT).exclusive hpc.symm hpl.symm
        (branch_outward_ne_inward hT hp hpc hpl).symm ⟨hwp, Or.inl ⟨r, hp, hpl,
          mem_branch_self hpl.symm, (hwin r hp hpl Sᶜ).mp <| E.branch_eq hpy.symm hpl.symm
            (branch_eq_of_mem hT ((mem_branch_outward_iff hT hp hpl _).mpr ⟨hy, hdp⟩)) ▸ h⟩⟩

end Characterization

end Cslib.GameTheory.FacilityLocation
