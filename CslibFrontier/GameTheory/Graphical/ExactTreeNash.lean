/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Graphical.TreeNash
import CslibFrontier.Foundations.Analysis.Convex.BoxVertices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular tables and equilibrium selection for `ExactTreeNash`

This module proves the finite table representation and equilibrium correctness steps for
**`ExactTreeNash`** on binary-action tree graphical games ([Kearns2007], §7.3.2, pp. 167–168,
and Theorem 7.6, p. 168). The construction uses noncomputable operations on real-valued payoffs
and probabilities. An executable realization and the exponential machine running-time claim
remain open under #7789.

## Rectangular representation of `TreeNash` tables

In a binary-action graphical game `M : GraphicalGame ι (fun _ => Bool)` whose interaction graph
`M.graph` is a tree (`hT : M.graph.IsTree`) rooted at `r : ι`, parameterize each player's binary
mixed strategy by `p ∈ [0, 1]` via `boolMixed p : Bool → ℝ` (`boolMixed p false = p`,
`boolMixed p true = 1 - p`, matching [Kearns2007], §7.2, p. 162).

For each non-root vertex `v ≠ r`, the exact downstream table `treePassTable` of [Kearns2007], §7.3
is proved equal to a finite union of nonempty axis-aligned closed rectangles
`[wLo, wHi] × [vLo, vHi] ⊆ [0, 1]²` (`UnitClosedRect`) given by the bottom-up recurrence
`exactTreeNashTable`:

* **Multiaffine box principle (`IsMultiaffine`):** player `v`'s payoff difference
  `binaryPayoffDiff M v q = localDeviationPayoff v false q - localDeviationPayoff v true q` is
  affine in each neighbor's probability separately. On any hypercube box `∏_c [lo c, hi c]`, its
  extrema are attained at the `2 ^ k` corners, and whenever two corners have opposite signs,
  walking along hypercube edges (`edgeWalkZero`) locates an exact zero by single-variable linear
  interpolation.
* **Uniform `≤ 8` branching factor:** for each tuple of upstream rectangles, the `w`-projections of
  `∃ u ∈ B, Δ_v(w, u) ≥ 0` and `∃ u ∈ B, Δ_v(w, u) ≤ 0` are each unions of at most `2` closed
  subintervals of `[0, 1]`, and their intersection has at most `4` subintervals, contributing at
  most `2 + 2 + 4 = 8` axis-aligned rectangles regardless of the number of upstream neighbors.
  Induction on subtree size yields
  `(exactTreeNashTable M hT r v).length ≤ 8 ^ subtreeCard hT r v ≤ 8 ^ Fintype.card ι`.
* **Exact upstream witness selection and rationality:** the noncomputable upstream pass
  (`exactTreeNash`) selects a mixed Nash equilibrium via finite list search and `edgeWalkZero`
  over the reals. When all local payoffs are rational, the rectangle endpoints and the selected
  equilibrium coordinates are rational (`exactTreeNashTable_rational`,
  `exactTreeNashRootTable_rational`, and `exactTreeNash_rational`).

## Main definitions

* `Cslib.GameTheory.UnitClosedInterval`, `Cslib.GameTheory.UnitClosedRect`: nonempty closed
  subintervals of `[0, 1]` and axis-aligned closed rectangles in `[0, 1]²`.
* `Cslib.GameTheory.GraphicalGame.exactTreeNashTable`,
  `Cslib.GameTheory.GraphicalGame.exactTreeNashRootTable`: bottom-up rectangular-union tables of
  `ExactTreeNash` ([Kearns2007], §7.3.2, p. 168).
* `Cslib.GameTheory.GraphicalGame.exactTreeNash`: noncomputable mixed strategy profile selected
  using the two-pass rectangular tables.

## Main results

* `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashTable_iff_treePassTable`,
  `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashRootTable_iff_rootPassTable`: the finite
  rectangular tables exactly coincide with the continuous `TreeNash` tables of [Kearns2007], §7.3.
* `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashTable_iff_exists_subtreeEquilibrium`,
  `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashRootTable_iff_exists_isMixedNash`,
  `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashTable_and_symm_iff_exists_isMixedNash`:
  exact equilibrium characterizations of the finite rectangular tables (root interval union equals
  all root Nash equilibrium probabilities, downstream rectangular union equals all upstream
  subtree-equilibrium edge pairs, and bidirectional edge-table membership equals extension to a
  global mixed Nash equilibrium; steps underlying [Kearns2007], Theorem 7.6, p. 168).
* `Cslib.GameTheory.GraphicalGame.exactTreeNashTable_length_le`,
  `Cslib.GameTheory.GraphicalGame.exactTreeNashRootTable_length_le`: exponential upper bound
  `≤ 8 ^ Fintype.card ι` on the number of rectangles in every table.
* `Cslib.GameTheory.GraphicalGame.exactTreeNash_isMixedNash`: exact Nash soundness of the
  noncomputable equilibrium selection `exactTreeNash` (step underlying [Kearns2007], Theorem 7.6,
  p. 168).
* `Cslib.GameTheory.GraphicalGame.exactTreeNashTable_rational`,
  `Cslib.GameTheory.GraphicalGame.exactTreeNashRootTable_rational`,
  `Cslib.GameTheory.GraphicalGame.exactTreeNash_rational`: every binary tree graphical game with
  rational payoffs has rational rectangle/interval table endpoints and rational coordinates in the
  equilibrium selected by `exactTreeNash`.

## References

* [M. Kearns, *Graphical Games*, Chapter 7, §7.3.2 and Theorem 7.6, p. 168][Kearns2007]
-/

public section

open Finset Function Set

namespace Cslib.GameTheory

/-! ### Closed intervals and axis-aligned rectangles in `[0, 1]` -/

/-- A nonempty closed subinterval `[lo, hi] ⊆ [0, 1]` ([Kearns2007], §7.3.2, p. 168). -/
structure UnitClosedInterval where
  /-- Lower endpoint in `[0, 1]`. -/
  lo : ℝ
  /-- Upper endpoint in `[0, 1]`. -/
  hi : ℝ
  /-- The lower endpoint is nonnegative. -/
  lo_nonneg : 0 ≤ lo
  /-- The interval is nonempty (`lo ≤ hi`). -/
  lo_le_hi : lo ≤ hi
  /-- The upper endpoint is at most `1`. -/
  hi_le_one : hi ≤ 1

namespace UnitClosedInterval

/-- Membership in a closed subinterval `[lo, hi]`. -/
@[expose] def mem (I : UnitClosedInterval) (x : ℝ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

theorem mem_lo (I : UnitClosedInterval) : I.mem I.lo := ⟨le_rfl, I.lo_le_hi⟩

theorem mem_hi (I : UnitClosedInterval) : I.mem I.hi := ⟨I.lo_le_hi, le_rfl⟩

theorem mem_nonneg {I : UnitClosedInterval} {x : ℝ} (hx : I.mem x) : 0 ≤ x :=
  I.lo_nonneg.trans hx.1

theorem mem_le_one {I : UnitClosedInterval} {x : ℝ} (hx : I.mem x) : x ≤ 1 :=
  hx.2.trans I.hi_le_one

/-- The full unit interval `[0, 1]`. -/
@[expose] def full : UnitClosedInterval :=
  ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩

@[simp] theorem mem_full {x : ℝ} : full.mem x ↔ 0 ≤ x ∧ x ≤ 1 := Iff.rfl

/-- A singleton closed interval `[p, p]` for `p ∈ [0, 1]`. -/
@[expose] def singleton (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : UnitClosedInterval :=
  ⟨p, p, hp0, le_rfl, hp1⟩

@[simp] theorem mem_singleton {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {x : ℝ} :
    (singleton p hp0 hp1).mem x ↔ x = p :=
  ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩

/-- Closed intersection of two unit intervals, or `none` if disjoint. -/
noncomputable def inter (I J : UnitClosedInterval) : Option UnitClosedInterval :=
  open Classical in
  if h : max I.lo J.lo ≤ min I.hi J.hi then
    some ⟨max I.lo J.lo, min I.hi J.hi, le_max_of_le_left I.lo_nonneg, h,
      min_le_of_left_le I.hi_le_one⟩
  else
    none

theorem mem_inter_iff {I J : UnitClosedInterval} {x : ℝ} :
    (∃ K ∈ I.inter J, K.mem x) ↔ I.mem x ∧ J.mem x := by
  classical
  unfold inter
  split_ifs with h
  · constructor
    · rintro ⟨K, hK, hKx⟩
      simp only [Option.mem_def, Option.some.injEq] at hK
      subst hK
      have ⟨h1, h2⟩ := max_le_iff.mp hKx.1
      have ⟨h3, h4⟩ := le_min_iff.mp hKx.2
      exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
    · rintro ⟨hIx, hJx⟩
      refine ⟨_, Option.mem_def.mpr rfl, max_le hIx.1 hJx.1, le_min hIx.2 hJx.2⟩
  · simp only [Option.mem_def, reduceCtorEq, false_and, exists_false, false_iff, not_and]
    intro hI hJ
    exact h ((max_le hI.1 hJ.1).trans (le_min hI.2 hJ.2))

/-- Intersection of a finite list of `UnitClosedInterval`s, starting from `[0, 1]`. -/
private noncomputable def interList : List UnitClosedInterval → Option UnitClosedInterval
  | [] => some full
  | I :: rest => (interList rest).bind fun J => I.inter J

private theorem mem_interList_iff {L : List UnitClosedInterval} {x : ℝ} :
    (∃ K ∈ interList L, K.mem x) ↔ (0 ≤ x ∧ x ≤ 1) ∧ ∀ I ∈ L, I.mem x := by
  induction L with
  | nil => simp [interList]
  | cons I rest ih =>
    simp only [interList, Option.mem_bind_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨K, ⟨J, hJ, hK⟩, hKx⟩
      have ⟨hIx, hJx⟩ := (mem_inter_iff (I := I) (J := J)).mp ⟨K, hK, hKx⟩
      have ⟨hx01, hrest⟩ := ih.mp ⟨J, hJ, hJx⟩
      exact ⟨hx01, hIx, hrest⟩
    · rintro ⟨hx01, hIx, hrest⟩
      obtain ⟨J, hJ, hJx⟩ := ih.mpr ⟨hx01, hrest⟩
      obtain ⟨K, hK, hKx⟩ := (mem_inter_iff (I := I) (J := J)).mpr ⟨hIx, hJx⟩
      exact ⟨K, ⟨J, hJ, hK⟩, hKx⟩

/-- Pairwise intersection of two finite unions of `UnitClosedInterval`s. -/
private noncomputable def interUnions (L₁ L₂ : List UnitClosedInterval) : List UnitClosedInterval :=
  L₁.flatMap fun I => L₂.filterMap fun J => I.inter J

private theorem mem_interUnions_iff {L₁ L₂ : List UnitClosedInterval} {x : ℝ} :
    (∃ K ∈ interUnions L₁ L₂, K.mem x) ↔
      (∃ I ∈ L₁, I.mem x) ∧ (∃ J ∈ L₂, J.mem x) := by
  simp only [interUnions, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨K, ⟨I, hI, J, hJ, hIJ⟩, hKx⟩
    have ⟨hIx, hJx⟩ := (mem_inter_iff (I := I) (J := J)).mp ⟨K, hIJ, hKx⟩
    exact ⟨⟨I, hI, hIx⟩, ⟨J, hJ, hJx⟩⟩
  · rintro ⟨⟨I, hI, hIx⟩, ⟨J, hJ, hJx⟩⟩
    obtain ⟨K, hK, hKx⟩ := (mem_inter_iff (I := I) (J := J)).mpr ⟨hIx, hJx⟩
    exact ⟨K, ⟨I, hI, J, hJ, hK⟩, hKx⟩

private theorem interUnions_length_le (L₁ L₂ : List UnitClosedInterval) :
    (interUnions L₁ L₂).length ≤ L₁.length * L₂.length := by
  unfold interUnions
  induction L₁ with
  | nil => simp
  | cons I rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hfm : (L₂.filterMap fun J => I.inter J).length ≤ L₂.length :=
      List.length_filterMap_le _ _
    omega

end UnitClosedInterval

/-- A nonempty axis-aligned closed rectangle `[wLo, wHi] × [vLo, vHi] ⊆ [0, 1]²`
([Kearns2007], §7.3.2, p. 168). -/
structure UnitClosedRect where
  /-- Interval for the downstream neighbor's probability `w ∈ [0, 1]`. -/
  wInt : UnitClosedInterval
  /-- Interval for the vertex's probability `v ∈ [0, 1]`. -/
  vInt : UnitClosedInterval

namespace UnitClosedRect

/-- Membership of `(w, v)` in an axis-aligned rectangle. -/
@[expose] def mem (R : UnitClosedRect) (w v : ℝ) : Prop :=
  R.wInt.mem w ∧ R.vInt.mem v

end UnitClosedRect

/-! ### Multiaffine functions on hypercube boxes and edge-walk zero extraction -/

private theorem _root_.IsMultiaffine.sub {α : Type*} [DecidableEq α] {g₁ g₂ : (α → ℝ) → ℝ}
    (h₁ : IsMultiaffine g₁) (h₂ : IsMultiaffine g₂) :
    IsMultiaffine (fun q => g₁ q - g₂ q) := fun q i t => by
  dsimp only
  rw [h₁ q i t, h₂ q i t]
  ring

private theorem _root_.IsMultiaffine.sum {α β : Type*} [DecidableEq α] (s : Finset β)
    (f : β → (α → ℝ) → ℝ) (hf : ∀ b ∈ s, IsMultiaffine (f b)) :
    IsMultiaffine (fun q => ∑ b ∈ s, f b q) := fun q i t => by
  dsimp only
  have h : ∑ b ∈ s, f b (update q i t) =
      ∑ b ∈ s, ((1 - t) * f b (update q i 0) + t * f b (update q i 1)) :=
    Finset.sum_congr rfl fun b hb => hf b hb q i t
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem _root_.IsMultiaffine.mul_const {α : Type*} [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg : IsMultiaffine g) (c : ℝ) : IsMultiaffine (fun q => g q * c) := fun q i t => by
  dsimp only
  rw [hg q i t]
  ring

private theorem isMultiaffine_prod_boolMixed {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → Bool) :
    IsMultiaffine (fun q : α → ℝ => ∏ j : α, boolMixed (q j) (u j)) := by
  intro q i t
  dsimp only
  have hsplit (r : ℝ) :
      ∏ j : α, boolMixed (update q i r j) (u j) =
        boolMixed r (u i) * ∏ j ∈ Finset.univ.erase i, boolMixed (q j) (u j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsplit t, hsplit 0, hsplit 1]
  cases u i <;> simp only [boolMixed_false, boolMixed_true] <;> ring

private theorem _root_.IsMultiaffine.exists_nonneg_iff_corner
    {α : Type*} [Finite α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i) :
    (∃ u : α → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧ 0 ≤ g u) ↔
      ∃ e : α → Bool, 0 ≤ g (boxCorner lo hi e) :=
  ⟨fun ⟨_, hu, hgu⟩ =>
    let ⟨e, he⟩ := hg.exists_corner_ge hu
    ⟨e, hgu.trans he⟩,
   fun ⟨e, he⟩ => ⟨boxCorner lo hi e, boxCorner_mem hle e, he⟩⟩

private theorem _root_.IsMultiaffine.exists_nonpos_iff_corner
    {α : Type*} [Finite α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i) :
    (∃ u : α → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧ g u ≤ 0) ↔
      ∃ e : α → Bool, g (boxCorner lo hi e) ≤ 0 := by
  have h := hg.neg.exists_nonneg_iff_corner hle
  simpa only [Left.nonneg_neg_iff] using h

/-- Constructive hypercube edge-walk zero finder: given a list of coordinates `coords` along which
`cur` and `target` may differ, with `g cur ≤ 0` and `0 ≤ g target`, walks one coordinate at a time
to the first sign-crossing edge and solves the resulting linear equation exactly. -/
private noncomputable def edgeWalkZeroAux {α : Type*} [DecidableEq α] (g : (α → ℝ) → ℝ) :
    List α → (α → ℝ) → (α → ℝ) → (α → ℝ)
  | [], cur, _ => cur
  | i :: rest, cur, target =>
    open Classical in
    let nxt := update cur i (target i)
    if 0 ≤ g nxt then
      if g nxt = g cur then cur
      else
        let t := -g cur / (g nxt - g cur)
        update cur i ((1 - t) * cur i + t * target i)
    else
      edgeWalkZeroAux g rest nxt target

private theorem edgeWalkZeroAux_spec {α : Type*} [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg : IsMultiaffine g) {lo hi : α → ℝ} (coords : List α) {cur target : α → ℝ}
    (hcur_box : ∀ j, lo j ≤ cur j ∧ cur j ≤ hi j)
    (htgt_box : ∀ j, lo j ≤ target j ∧ target j ≤ hi j)
    (hagree : ∀ j, j ∉ coords → cur j = target j)
    (hcur_le : g cur ≤ 0) (htgt_ge : 0 ≤ g target) :
    (∀ j, lo j ≤ edgeWalkZeroAux g coords cur target j ∧
      edgeWalkZeroAux g coords cur target j ≤ hi j) ∧
      g (edgeWalkZeroAux g coords cur target) = 0 := by
  induction coords generalizing cur with
  | nil =>
    have heq : cur = target := funext fun j => hagree j List.not_mem_nil
    exact ⟨hcur_box, le_antisymm hcur_le (heq ▸ htgt_ge)⟩
  | cons i rest ih =>
    classical
    unfold edgeWalkZeroAux
    dsimp only
    set nxt := update cur i (target i)
    split_ifs with hnxt heq
    · exact ⟨hcur_box, le_antisymm hcur_le (heq ▸ hnxt)⟩
    · have hcur_lt : g cur < g nxt := lt_of_le_of_ne (hcur_le.trans hnxt) (Ne.symm heq)
      have hden : 0 < g nxt - g cur := sub_pos.mpr hcur_lt
      let t : ℝ := -g cur / (g nxt - g cur)
      have ht0 : 0 ≤ t := div_nonneg (neg_nonneg.mpr hcur_le) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      constructor
      · intro j
        rcases eq_or_ne j i with rfl | hji
        · simp only [update_self]
          exact ⟨by nlinarith [(hcur_box j).1, (htgt_box j).1],
            by nlinarith [(hcur_box j).2, (htgt_box j).2]⟩
        · simpa only [update_of_ne hji] using hcur_box j
      · have hlin := hg.update_convex cur i (cur i) (target i) t
        rw [update_eq_self] at hlin
        rw [hlin]
        change (1 - t) * g cur + t * g nxt = 0
        dsimp only [t]
        field_simp [hden.ne']
        ring
    · have hnxt_box : ∀ j, lo j ≤ nxt j ∧ nxt j ≤ hi j := fun j => by
        rcases eq_or_ne j i with rfl | hji
        · simpa only [nxt, update_self] using htgt_box j
        · simpa only [nxt, update_of_ne hji] using hcur_box j
      have hnxt_agree : ∀ j, j ∉ rest → nxt j = target j := fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · simp [nxt]
        · rw [show nxt j = cur j from update_of_ne hji _ _]
          exact hagree j (by simp [hji, hj])
      exact ih hnxt_box hnxt_agree (le_of_not_ge hnxt)

/-- Constructive exact zero of a multiaffine function on a box given opposite-sign corners. -/
private noncomputable def edgeWalkZero {α : Type*} [Fintype α] [DecidableEq α] (g : (α → ℝ) → ℝ)
    (lo hi : α → ℝ) (e₁ e₂ : α → Bool) : α → ℝ :=
  edgeWalkZeroAux g Finset.univ.toList (boxCorner lo hi e₁) (boxCorner lo hi e₂)

private theorem edgeWalkZero_spec {α : Type*} [Fintype α] [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i) {e₁ e₂ : α → Bool}
    (h₁ : g (boxCorner lo hi e₁) ≤ 0) (h₂ : 0 ≤ g (boxCorner lo hi e₂)) :
    (∀ j, lo j ≤ edgeWalkZero g lo hi e₁ e₂ j ∧ edgeWalkZero g lo hi e₁ e₂ j ≤ hi j) ∧
      g (edgeWalkZero g lo hi e₁ e₂) = 0 :=
  edgeWalkZeroAux_spec hg Finset.univ.toList (boxCorner_mem hle e₁) (boxCorner_mem hle e₂)
    (fun j hj => absurd (Finset.mem_toList.mpr (Finset.mem_univ j)) hj) h₁ h₂

private theorem _root_.IsMultiaffine.exists_eq_zero_iff_corners
    {α : Type*} [Finite α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i) :
    (∃ u : α → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧ g u = 0) ↔
      (∃ e₁ : α → Bool, g (boxCorner lo hi e₁) ≤ 0) ∧
        (∃ e₂ : α → Bool, 0 ≤ g (boxCorner lo hi e₂)) := by
  let _ : Fintype α := Fintype.ofFinite α
  exact ⟨fun ⟨u, hu, hgu⟩ =>
    ⟨(hg.exists_nonpos_iff_corner hle).mp ⟨u, hu, hgu.le⟩,
     (hg.exists_nonneg_iff_corner hle).mp ⟨u, hu, hgu.ge⟩⟩,
   fun ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩ =>
    ⟨edgeWalkZero g lo hi e₁ e₂, edgeWalkZero_spec hg hle h₁ h₂⟩⟩

/-! ### Finite unions of affine half-lines on `[0, 1]` (at most 2 intervals) -/

private noncomputable def affineRightEnd (a b : ℝ) : ℝ :=
  open Classical in if 0 ≤ b then 1 else a / (a - b)

private noncomputable def affineLeftEnd (a b : ℝ) : ℝ :=
  open Classical in if 0 ≤ a then 0 else -a / (b - a)

private theorem affineRightEnd_mem_Icc {a b : ℝ} (ha : 0 ≤ a) :
    0 ≤ affineRightEnd a b ∧ affineRightEnd a b ≤ 1 := by
  unfold affineRightEnd
  split_ifs with hb
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨div_nonneg ha (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private theorem affineLeftEnd_mem_Icc {a b : ℝ} (hb : 0 ≤ b) :
    0 ≤ affineLeftEnd a b ∧ affineLeftEnd a b ≤ 1 := by
  unfold affineLeftEnd
  split_ifs with ha
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Given values `a e = h e 0` and `b e = h e 1` of affine functions `h e w = (1 - w) * a e +
w * b e` indexed by a finite type `E`, returns a list of **at most 2** nonempty closed subintervals
of `[0, 1]` whose union equals `{w ∈ [0, 1] | ∃ e : E, 0 ≤ (1 - w) * a e + w * b e}`. -/
private noncomputable def affineUnionNonneg {E : Type*} [Fintype E] (a b : E → ℝ) :
    List UnitClosedInterval :=
  open Classical in
  let L : Finset E := Finset.univ.filter fun e => 0 ≤ a e
  let R : Finset E := Finset.univ.filter fun e => 0 ≤ b e
  let leftInt : List UnitClosedInterval :=
    if hL : L.Nonempty then
      let hi := L.sup' hL fun e => affineRightEnd (a e) (b e)
      [⟨0, hi, le_rfl,
        let ⟨_, he₀⟩ := hL
        (affineRightEnd_mem_Icc (Finset.mem_filter.mp he₀).2).1.trans
          (Finset.le_sup' (fun e => affineRightEnd (a e) (b e)) he₀),
        Finset.sup'_le hL _ fun _ he => (affineRightEnd_mem_Icc (Finset.mem_filter.mp he).2).2⟩]
    else []
  let rightInt : List UnitClosedInterval :=
    if hR : R.Nonempty then
      let lo := R.inf' hR fun e => affineLeftEnd (a e) (b e)
      [⟨lo, 1,
        Finset.le_inf' hR _ fun _ he => (affineLeftEnd_mem_Icc (Finset.mem_filter.mp he).2).1,
        let ⟨_, he₀⟩ := hR
        (Finset.inf'_le (fun e => affineLeftEnd (a e) (b e)) he₀).trans
          (affineLeftEnd_mem_Icc (Finset.mem_filter.mp he₀).2).2,
        le_rfl⟩]
    else []
  leftInt ++ rightInt

private theorem affineUnionNonneg_length_le {E : Type*} [Fintype E] (a b : E → ℝ) :
    (affineUnionNonneg a b).length ≤ 2 := by
  classical
  unfold affineUnionNonneg
  dsimp only
  split_ifs <;> simp

private theorem mem_affineUnionNonneg_iff {E : Type*} [Fintype E] (a b : E → ℝ) {w : ℝ} :
    (∃ I ∈ affineUnionNonneg a b, I.mem w) ↔
      (0 ≤ w ∧ w ≤ 1) ∧ ∃ e : E, 0 ≤ (1 - w) * a e + w * b e := by
  classical
  unfold affineUnionNonneg
  dsimp only
  set L : Finset E := Finset.univ.filter fun e => 0 ≤ a e
  set R : Finset E := Finset.univ.filter fun e => 0 ≤ b e
  let rightEnd (e : E) : ℝ := affineRightEnd (a e) (b e)
  let leftEnd (e : E) : ℝ := affineLeftEnd (a e) (b e)
  have hright_eval {e : E} (ha : 0 ≤ a e) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      x ≤ rightEnd e ↔ 0 ≤ (1 - x) * a e + x * b e := by
    dsimp only [rightEnd, affineRightEnd]
    split_ifs with hb
    · exact ⟨fun _ => by nlinarith, fun _ => hx1⟩
    · have hpos : 0 < a e - b e := by linarith
      rw [le_div_iff₀ hpos]
      constructor <;> intro h <;> nlinarith
  have hleft_eval {e : E} (hb : 0 ≤ b e) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      leftEnd e ≤ x ↔ 0 ≤ (1 - x) * a e + x * b e := by
    dsimp only [leftEnd, affineLeftEnd]
    split_ifs with ha
    · exact ⟨fun _ => by nlinarith, fun _ => hx0⟩
    · have hpos : 0 < b e - a e := by linarith
      rw [div_le_iff₀ hpos]
      constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨I, hI, hIw⟩
    have hw01 : 0 ≤ w ∧ w ≤ 1 := ⟨I.mem_nonneg hIw, I.mem_le_one hIw⟩
    refine ⟨hw01, ?_⟩
    rw [List.mem_append] at hI
    rcases hI with hI_L | hI_R
    · split_ifs at hI_L with hL
      · simp only [List.mem_singleton] at hI_L
        subst hI_L
        obtain ⟨e, heL, hmax⟩ := Finset.exists_mem_eq_sup' hL rightEnd
        have ha : 0 ≤ a e := (Finset.mem_filter.mp heL).2
        refine ⟨e, (hright_eval ha hw01.1 hw01.2).mp ?_⟩
        exact hIw.2.trans hmax.le
      · simp at hI_L
    · split_ifs at hI_R with hR
      · simp only [List.mem_singleton] at hI_R
        subst hI_R
        obtain ⟨e, heR, hmin⟩ := Finset.exists_mem_eq_inf' hR leftEnd
        have hb : 0 ≤ b e := (Finset.mem_filter.mp heR).2
        refine ⟨e, (hleft_eval hb hw01.1 hw01.2).mp ?_⟩
        exact hmin.ge.trans hIw.1
      · simp at hI_R
  · rintro ⟨⟨hw0, hw1⟩, e, he⟩
    by_cases ha : 0 ≤ a e
    · have heL : e ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ e, ha⟩
      have hL : L.Nonempty := ⟨e, heL⟩
      refine ⟨⟨0, L.sup' hL rightEnd, le_rfl, ?_, ?_⟩, ?_, ?_⟩
      · exact (hw0.trans ((hright_eval ha hw0 hw1).mpr he)).trans (Finset.le_sup' rightEnd heL)
      · exact Finset.sup'_le hL _ fun _ he' =>
          (affineRightEnd_mem_Icc (Finset.mem_filter.mp he').2).2
      · rw [List.mem_append]; left
        split_ifs with hL'
        · exact List.mem_singleton.mpr rfl
        · exact absurd hL hL'
      · exact ⟨hw0, ((hright_eval ha hw0 hw1).mpr he).trans (Finset.le_sup' rightEnd heL)⟩
    · have hb : 0 ≤ b e := by
        by_contra hnb
        push Not at ha hnb
        have h1 : (1 - w) * a e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ha.le
        have h2 : w * b e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0 hnb.le
        rcases hw0.eq_or_lt with rfl | hwp
        · linarith
        · have h2' : w * b e < 0 := mul_neg_of_pos_of_neg hwp hnb
          linarith
      have heR : e ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hb⟩
      have hR : R.Nonempty := ⟨e, heR⟩
      refine ⟨⟨R.inf' hR leftEnd, 1, ?_, ?_, le_rfl⟩, ?_, ?_⟩
      · exact Finset.le_inf' hR _ fun _ he' =>
          (affineLeftEnd_mem_Icc (Finset.mem_filter.mp he').2).1
      · exact (Finset.inf'_le leftEnd heR).trans (((hleft_eval hb hw0 hw1).mpr he).trans hw1)
      · rw [List.mem_append]; right
        split_ifs with hR'
        · exact List.mem_singleton.mpr rfl
        · exact absurd hR hR'
      · exact ⟨(Finset.inf'_le leftEnd heR).trans ((hleft_eval hb hw0 hw1).mpr he), hw1⟩

/-- Analogous `≤ 2`-interval union for `{w ∈ [0, 1] | ∃ e : E, (1 - w) * a e + w * b e ≤ 0}`. -/
private noncomputable def affineUnionNonpos {E : Type*} [Fintype E] (a b : E → ℝ) :
    List UnitClosedInterval :=
  affineUnionNonneg (fun e => -a e) (fun e => -b e)

private theorem affineUnionNonpos_length_le {E : Type*} [Fintype E] (a b : E → ℝ) :
    (affineUnionNonpos a b).length ≤ 2 :=
  affineUnionNonneg_length_le _ _

private theorem mem_affineUnionNonpos_iff {E : Type*} [Fintype E] (a b : E → ℝ) {w : ℝ} :
    (∃ I ∈ affineUnionNonpos a b, I.mem w) ↔
      (0 ≤ w ∧ w ≤ 1) ∧ ∃ e : E, (1 - w) * a e + w * b e ≤ 0 := by
  have h := mem_affineUnionNonneg_iff (fun e => -a e) (fun e => -b e) (w := w)
  refine h.trans (and_congr_right fun _ => exists_congr fun e => ?_)
  constructor <;> intro h' <;> linarith

/-! ### Finite Cartesian product of lists over a `Fintype` -/

/-- Cartesian product of `k` lists `L : Fin k → List β`. -/
private def finPiList {β : Type*} : ∀ {k : ℕ}, (Fin k → List β) → List (Fin k → β)
  | 0, _ => [Fin.elim0]
  | _ + 1, L =>
    (L 0).flatMap fun x => (finPiList (fun i => L i.succ)).map fun f => Fin.cons x f

private theorem mem_finPiList_iff {β : Type*} :
    ∀ {k : ℕ} (L : Fin k → List β) (f : Fin k → β),
      f ∈ finPiList L ↔ ∀ i : Fin k, f i ∈ L i
  | 0, _, _ => by
    simp only [finPiList, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | _ + 1, L, f => by
    simp only [finPiList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩ i
      refine Fin.cases ?_ ?_ i
      · simpa using hx
      · intro j; simpa using (mem_finPiList_iff _ _).mp hg j
    · intro hf
      refine ⟨f 0, hf 0, fun j => f j.succ,
        (mem_finPiList_iff _ _).mpr fun j => hf j.succ, ?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

private theorem finPiList_length {β : Type*} :
    ∀ {k : ℕ} (L : Fin k → List β), (finPiList L).length = ∏ i : Fin k, (L i).length
  | 0, _ => by simp [finPiList]
  | _ + 1, L => by
    simp only [finPiList, Fin.prod_univ_succ, List.length_flatMap, List.length_map,
      finPiList_length, List.map_const', List.sum_replicate, smul_eq_mul]

/-- Cartesian product of lists indexed by an arbitrary `Fintype α`. -/
private noncomputable def fintypePiList {α β : Type*} [Fintype α] (L : α → List β) :
    List (α → β) :=
  let e := Fintype.equivFin α
  (finPiList (fun i => L (e.symm i))).map fun f a => f (e a)

private theorem mem_fintypePiList_iff {α β : Type*} [Fintype α] (L : α → List β) (f : α → β) :
    f ∈ fintypePiList L ↔ ∀ a : α, f a ∈ L a := by
  unfold fintypePiList
  set e := Fintype.equivFin α
  simp only [List.mem_map, mem_finPiList_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩ a
    simpa [e.symm_apply_apply] using hg (e a)
  · intro hf
    refine ⟨fun i => f (e.symm i), fun i => hf (e.symm i), ?_⟩
    funext a
    simp

private theorem fintypePiList_length {α β : Type*} [Fintype α] (L : α → List β) :
    (fintypePiList L).length = ∏ a : α, (L a).length := by
  unfold fintypePiList
  set e := Fintype.equivFin α
  rw [List.length_map, finPiList_length]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

private theorem list_sum_map_le {α : Type*} (L : List α) (f g : α → ℕ)
    (hfg : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hfg x (List.mem_cons_self ..))
      (ih fun y hy => hfg y (List.mem_cons_of_mem x hy))

/-! ### Binary graphical-game payoff difference and exact rectangular `TreeNash` -/

namespace GraphicalGame

section ExactTreeNash

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Payoff advantage `M_v(false, q) - M_v(true, q)` of pure action `false` over `true` for player
`v` in a binary graphical game when neighbors play `boolMixed (q j)`. -/
private noncomputable def binaryPayoffDiff (M : GraphicalGame ι (fun _ => Bool)) (v : ι)
    (q : M.graph.neighborSet v → ℝ) : ℝ :=
  M.localDeviationPayoff v false (fun j => boolMixed (q j)) -
    M.localDeviationPayoff v true (fun j => boolMixed (q j))

private theorem isBestResponse_boolMixed_iff (M : GraphicalGame ι (fun _ => Bool)) (v : ι)
    {pv : ℝ} (hp0 : 0 ≤ pv) (hp1 : pv ≤ 1) (q : M.graph.neighborSet v → ℝ) :
    M.IsBestResponse v (boolMixed pv) (fun j => boolMixed (q j)) ↔
      (pv = 1 ∧ 0 ≤ M.binaryPayoffDiff v q) ∨
        (pv = 0 ∧ M.binaryPayoffDiff v q ≤ 0) ∨
        M.binaryPayoffDiff v q = 0 := by
  simp only [IsBestResponse, IsApproxBestResponse, add_zero, isMixedStrategy_boolMixed_iff,
    hp0, hp1, and_self, true_and, Bool.forall_bool, Fintype.sum_bool, boolMixed_true,
    boolMixed_false, binaryPayoffDiff]
  set Lf := M.localDeviationPayoff v false (fun j => boolMixed (q j))
  set Lt := M.localDeviationPayoff v true (fun j => boolMixed (q j))
  constructor
  · rintro ⟨ht_le, hf_le⟩
    rcases lt_trichotomy Lf Lt with hlt | heq | hgt
    · right; left; exact ⟨by nlinarith, by linarith⟩
    · right; right; linarith
    · left; exact ⟨by nlinarith, by linarith⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | h) <;> constructor <;> nlinarith

private theorem isMultiaffine_binaryPayoffDiff (M : GraphicalGame ι (fun _ => Bool)) (v : ι) :
    IsMultiaffine (M.binaryPayoffDiff v) := by
  classical
  have hdev (a : Bool) :
      IsMultiaffine (fun q : M.graph.neighborSet v → ℝ =>
        M.localDeviationPayoff v a (fun j => boolMixed (q j))) := by
    simp_rw [M.localDeviationPayoff_def]
    exact IsMultiaffine.sum Finset.univ _ fun u _ =>
      (isMultiaffine_prod_boolMixed u).mul_const _
  exact (hdev false).sub (hdev true)

/-- Scalar neighbor-profile assembly at a non-root vertex `v ≠ r` from downstream scalar `w` and
upstream scalars `u`. -/
private noncomputable def assembleScalarNeighbors {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    {v : ι} (_hv : v ≠ r) (w : ℝ) (u : UpstreamNeighbors hT r v → ℝ) : G.neighborSet v → ℝ :=
  fun j =>
    if hj : j.val = hT.parent r v then w
    else u ⟨j.val, ((hT.adj_iff_parent r).mp j.property).resolve_left fun h => hj h.2.symm⟩

omit [Fintype ι] in
private theorem boolMixed_assembleScalarNeighbors {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    {v : ι} (hv : v ≠ r) (w : ℝ) (u : UpstreamNeighbors hT r v → ℝ) :
    (fun j : G.neighborSet v => boolMixed (assembleScalarNeighbors hT r hv w u j)) =
      assembleNeighbors (S := fun _ => Bool) hT r hv (boolMixed w) (fun c => boolMixed (u c)) := by
  let p : ι → Bool → ℝ := fun k =>
    if k = hT.parent r v then boolMixed w
    else if hcu : k ≠ r ∧ hT.parent r k = v then boolMixed (u ⟨k, hcu⟩)
    else boolMixed 0
  have hp_par : p (hT.parent r v) = boolMixed w := by simp [p]
  have hp_up : (fun c : UpstreamNeighbors hT r v => p c.val) = fun c => boolMixed (u c) := by
    funext c
    have hcp : c.val ≠ hT.parent r v := ((upstream_neighbor_iff hT r hv).mpr c.property).2
    simp [p, hcp, c.property]
  rw [← hp_par, ← hp_up, assembleNeighbors_restrict]
  funext ⟨j, hj⟩
  unfold assembleScalarNeighbors
  by_cases hjp : j = hT.parent r v
  · simp [p, hjp]
  · have hcu : j ≠ r ∧ hT.parent r j = v :=
      ((hT.adj_iff_parent r).mp hj).resolve_left fun h => hjp h.2.symm
    simp [p, hjp, hcu]

private theorem isMultiaffine_binaryPayoffDiff_upstream (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) (w : ℝ) :
    IsMultiaffine (fun u : UpstreamNeighbors hT r v → ℝ =>
      M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv w u)) := by
  intro u c t
  dsimp only
  have hupd (x : ℝ) :
      assembleScalarNeighbors hT r hv w (update u c x) =
        update (assembleScalarNeighbors hT r hv w u)
          ⟨c.val, c.adj.symm⟩ x := by
    funext ⟨j, hj⟩
    unfold assembleScalarNeighbors
    have hcp : c.val ≠ hT.parent r v := ((upstream_neighbor_iff hT r hv).mpr c.property).2
    by_cases hjp : j = hT.parent r v
    · have hne : (⟨j, hj⟩ : M.graph.neighborSet v) ≠
          ⟨c.val, c.adj.symm⟩ := fun h =>
        hcp (hjp ▸ (congrArg Subtype.val h).symm)
      rw [update_of_ne hne]
      simp [hjp]
    · by_cases hjc : j = c.val
      · subst hjc
        have hsub : (⟨c.val, ((hT.adj_iff_parent r).mp hj).resolve_left fun h => hjp h.2.symm⟩ :
            UpstreamNeighbors hT r v) = c := Subtype.ext rfl
        simp [hjp, hsub]
      · have hne : (⟨j, hj⟩ : M.graph.neighborSet v) ≠
            ⟨c.val, c.adj.symm⟩ := fun h =>
          hjc (congrArg Subtype.val h)
        have hne_c : (⟨j, ((hT.adj_iff_parent r).mp hj).resolve_left fun h => hjp h.2.symm⟩ :
            UpstreamNeighbors hT r v) ≠ c := fun h => hjc (congrArg Subtype.val h)
        simp [hjp, update_of_ne hne, update_of_ne hne_c]
  rw [hupd t, hupd 0, hupd 1]
  exact isMultiaffine_binaryPayoffDiff M v _ _ t

private theorem binaryPayoffDiff_affine_w (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) (u : UpstreamNeighbors hT r v → ℝ) (w : ℝ) :
    M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv w u) =
      (1 - w) * M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 0 u) +
        w * M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 1 u) := by
  have hupd (x : ℝ) :
      assembleScalarNeighbors hT r hv x u =
        update (assembleScalarNeighbors hT r hv 0 u)
          ⟨hT.parent r v, hT.adj_parent r hv⟩ x := by
    funext ⟨j, hj⟩
    unfold assembleScalarNeighbors
    by_cases hjp : j = hT.parent r v
    · subst hjp; simp
    · have hne : (⟨j, hj⟩ : M.graph.neighborSet v) ≠ ⟨hT.parent r v, hT.adj_parent r hv⟩ :=
        fun h => hjp (congrArg Subtype.val h)
      simp [hjp, update_of_ne hne]
  have h0 := isMultiaffine_binaryPayoffDiff M v (assembleScalarNeighbors hT r hv 0 u)
    ⟨hT.parent r v, hT.adj_parent r hv⟩ w
  rwa [← hupd w, ← hupd 0, ← hupd 1] at h0

/-- Scalar neighbor-profile assembly at the root `r` from upstream scalars `u`. -/
private def assembleRootScalarNeighbors {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    (u : UpstreamNeighbors hT r r → ℝ) : G.neighborSet r → ℝ :=
  fun j => u ⟨j.val, ((hT.adj_iff_parent r).mp j.property).resolve_left fun h => h.1 rfl⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem boolMixed_assembleRootScalarNeighbors {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    (u : UpstreamNeighbors hT r r → ℝ) :
    (fun j : G.neighborSet r => boolMixed (assembleRootScalarNeighbors hT r u j)) =
      assembleRootNeighbors (S := fun _ => Bool) hT r (fun c => boolMixed (u c)) := by
  classical
  let p : ι → Bool → ℝ := fun k =>
    if hcu : k ≠ r ∧ hT.parent r k = r then boolMixed (u ⟨k, hcu⟩) else boolMixed 0
  have hp_up : (fun c : UpstreamNeighbors hT r r => p c.val) = fun c => boolMixed (u c) := by
    funext c; simp [p, c.property]
  rw [← hp_up, assembleRootNeighbors_restrict]
  funext ⟨j, hj⟩
  have hcu : j ≠ r ∧ hT.parent r j = r :=
    ((hT.adj_iff_parent r).mp hj).resolve_left fun h => h.1 rfl
  simp [p, hcu, assembleRootScalarNeighbors]

private theorem isMultiaffine_binaryPayoffDiff_root (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    IsMultiaffine (fun u : UpstreamNeighbors hT r r → ℝ =>
      M.binaryPayoffDiff r (assembleRootScalarNeighbors hT r u)) := by
  intro u c t
  dsimp only
  have hupd (x : ℝ) :
      assembleRootScalarNeighbors hT r (update u c x) =
        update (assembleRootScalarNeighbors hT r u)
          ⟨c.val, c.adj.symm⟩ x := by
    funext ⟨j, hj⟩
    unfold assembleRootScalarNeighbors
    by_cases hjc : j = c.val
    · subst hjc
      have hsub : (⟨c.val, ((hT.adj_iff_parent r).mp hj).resolve_left fun h => h.1 rfl⟩ :
          UpstreamNeighbors hT r r) = c := Subtype.ext rfl
      simp [hsub]
    · have hne : (⟨j, hj⟩ : M.graph.neighborSet r) ≠
          ⟨c.val, c.adj.symm⟩ := fun h =>
        hjc (congrArg Subtype.val h)
      have hne_c : (⟨j, ((hT.adj_iff_parent r).mp hj).resolve_left fun h => h.1 rfl⟩ :
          UpstreamNeighbors hT r r) ≠ c := fun h => hjc (congrArg Subtype.val h)
      simp [update_of_ne hne, update_of_ne hne_c]
  rw [hupd t, hupd 0, hupd 1]
  exact isMultiaffine_binaryPayoffDiff M r _ _ t

/-- Local rectangle step at a non-root vertex `v ≠ r` for a single tuple `τ` of upstream rectangles:
intersects the upstream `w`-intervals into `I_v` and produces at most `8` axis-aligned closed
rectangles covering all `(w, v)` with `v ∈ I_v` for which `v` is a best response to `(w, u)` for
some `u` in the upstream box `∏ c, (τ c).vInt`. -/
private noncomputable def stepRectsForTuple (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r)
    (τ : UpstreamNeighbors hT r v → UnitClosedRect) : List UnitClosedRect :=
  open Classical in
  match UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => []
  | some Iv =>
    let lo : UpstreamNeighbors hT r v → ℝ := fun c => (τ c).vInt.lo
    let hi : UpstreamNeighbors hT r v → ℝ := fun c => (τ c).vInt.hi
    let a : (UpstreamNeighbors hT r v → Bool) → ℝ := fun e =>
      M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 0 (boxCorner lo hi e))
    let b : (UpstreamNeighbors hT r v → Bool) → ℝ := fun e =>
      M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 1 (boxCorner lo hi e))
    let wGe := affineUnionNonneg a b
    let wLe := affineUnionNonpos a b
    let wEq := UnitClosedInterval.interUnions wLe wGe
    let r1 : List UnitClosedRect :=
      if Iv.mem 1 then wGe.map fun W => ⟨W, UnitClosedInterval.singleton 1 zero_le_one le_rfl⟩
      else []
    let r0 : List UnitClosedRect :=
      if Iv.mem 0 then wLe.map fun W => ⟨W, UnitClosedInterval.singleton 0 le_rfl zero_le_one⟩
      else []
    let rMid : List UnitClosedRect := wEq.map fun W => ⟨W, Iv⟩
    r1 ++ r0 ++ rMid

private theorem stepRectsForTuple_length_le (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r)
    (τ : UpstreamNeighbors hT r v → UnitClosedRect) :
    (stepRectsForTuple M hT r hv τ).length ≤ 8 := by
  classical
  unfold stepRectsForTuple
  dsimp only
  cases UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => simp
  | some Iv =>
    dsimp only
    let lo : UpstreamNeighbors hT r v → ℝ := fun c => (τ c).vInt.lo
    let hi : UpstreamNeighbors hT r v → ℝ := fun c => (τ c).vInt.hi
    let a := fun e => M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 0 (boxCorner lo hi e))
    let b := fun e => M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 1 (boxCorner lo hi e))
    have h1 : (affineUnionNonneg a b).length ≤ 2 := affineUnionNonneg_length_le a b
    have h2 : (affineUnionNonpos a b).length ≤ 2 := affineUnionNonpos_length_le a b
    have h3 := UnitClosedInterval.interUnions_length_le
      (affineUnionNonpos a b) (affineUnionNonneg a b)
    simp only [List.length_append, List.length_map]
    split_ifs <;> simp only [List.length_map, List.length_nil] <;> nlinarith

/-- Membership characterization for intersecting upstream `w`-intervals across a `Fintype`. -/
private theorem mem_interList_wInt_iff {α : Type*} [Fintype α] (τ : α → UnitClosedRect) (x : ℝ) :
    (∃ I ∈ UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt), I.mem x) ↔
      (0 ≤ x ∧ x ≤ 1) ∧ ∀ c, (τ c).wInt.mem x := by
  rw [UnitClosedInterval.mem_interList_iff]
  refine and_congr_right fun _ => ?_
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]

private theorem mem_stepRectsForTuple_iff (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r)
    (τ : UpstreamNeighbors hT r v → UnitClosedRect) {w pv : ℝ} :
    (∃ R ∈ stepRectsForTuple M hT r hv τ, R.mem w pv) ↔
      (0 ≤ w ∧ w ≤ 1) ∧ (0 ≤ pv ∧ pv ≤ 1) ∧
        (∀ c, (τ c).wInt.mem pv) ∧
        ∃ u : UpstreamNeighbors hT r v → ℝ,
          (∀ c, (τ c).vInt.mem (u c)) ∧
          M.IsBestResponse v (boolMixed pv)
            (assembleNeighbors (S := fun _ => Bool) hT r hv (boolMixed w)
              (fun c => boolMixed (u c))) := by
  classical
  have hinter_iff := mem_interList_wInt_iff τ pv
  let lo : UpstreamNeighbors hT r v → ℝ := fun c => (τ c).vInt.lo
  let hi : UpstreamNeighbors hT r v → ℝ := fun c => (τ c).vInt.hi
  have hle : ∀ c, lo c ≤ hi c := fun c => (τ c).vInt.lo_le_hi
  let a : (UpstreamNeighbors hT r v → Bool) → ℝ := fun e =>
    M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 0 (boxCorner lo hi e))
  let b : (UpstreamNeighbors hT r v → Bool) → ℝ := fun e =>
    M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 1 (boxCorner lo hi e))
  have haff (e : UpstreamNeighbors hT r v → Bool) :
      (1 - w) * a e + w * b e =
        M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv w (boxCorner lo hi e)) :=
    (binaryPayoffDiff_affine_w M hT r hv (boxCorner lo hi e) w).symm
  have hma := isMultiaffine_binaryPayoffDiff_upstream M hT r hv w
  unfold stepRectsForTuple
  dsimp only
  cases hIv : UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none =>
    simp only [List.not_mem_nil, false_and, exists_false, false_iff]
    rintro ⟨-, hpv, hall, -⟩
    have ⟨Iv, hIv_mem, _⟩ := hinter_iff.mpr ⟨hpv, hall⟩
    rw [hIv] at hIv_mem
    exact Option.not_mem_none Iv hIv_mem
  | some Iv =>
    dsimp only
    have hIv_mem_iff : Iv.mem pv ↔ (0 ≤ pv ∧ pv ≤ 1) ∧ ∀ c, (τ c).wInt.mem pv := by
      simpa [hIv] using hinter_iff
    have hge_iff :
        (∃ W ∈ affineUnionNonneg a b, W.mem w) ↔
          (0 ≤ w ∧ w ≤ 1) ∧ ∃ u : UpstreamNeighbors hT r v → ℝ,
            (∀ c, (τ c).vInt.mem (u c)) ∧
            0 ≤ M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv w u) := by
      rw [mem_affineUnionNonneg_iff]
      refine and_congr_right fun _ => ?_
      simp_rw [haff]
      exact (hma.exists_nonneg_iff_corner hle).symm
    have hle_iff :
        (∃ W ∈ affineUnionNonpos a b, W.mem w) ↔
          (0 ≤ w ∧ w ≤ 1) ∧ ∃ u : UpstreamNeighbors hT r v → ℝ,
            (∀ c, (τ c).vInt.mem (u c)) ∧
            M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv w u) ≤ 0 := by
      rw [mem_affineUnionNonpos_iff]
      refine and_congr_right fun _ => ?_
      simp_rw [haff]
      exact (hma.exists_nonpos_iff_corner hle).symm
    have heq_iff :
        (∃ W ∈ UnitClosedInterval.interUnions (affineUnionNonpos a b) (affineUnionNonneg a b),
            W.mem w) ↔
          (0 ≤ w ∧ w ≤ 1) ∧ ∃ u : UpstreamNeighbors hT r v → ℝ,
            (∀ c, (τ c).vInt.mem (u c)) ∧
            M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv w u) = 0 := by
      rw [UnitClosedInterval.mem_interUnions_iff, mem_affineUnionNonpos_iff,
        mem_affineUnionNonneg_iff]
      simp_rw [haff]
      have hzero := hma.exists_eq_zero_iff_corners hle
      exact ⟨fun ⟨⟨hw01, h1⟩, ⟨_, h2⟩⟩ => ⟨hw01, hzero.mpr ⟨h1, h2⟩⟩,
        fun ⟨hw01, h0⟩ => let ⟨h1, h2⟩ := hzero.mp h0; ⟨⟨hw01, h1⟩, ⟨hw01, h2⟩⟩⟩
    constructor
    · rintro ⟨R, hR, hRw, hRv⟩
      rw [List.mem_append, List.mem_append] at hR
      rcases hR with (hR1 | hR0) | hRmid
      · split_ifs at hR1 with hIv1
        · obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hR1
          have hpv1 : pv = 1 := UnitClosedInterval.mem_singleton.mp hRv
          subst hpv1
          obtain ⟨hw01, u, hu, hdiff⟩ := hge_iff.mp ⟨W, hW, hRw⟩
          obtain ⟨hp01, hall⟩ := hIv_mem_iff.mp hIv1
          refine ⟨hw01, hp01, hall, u, hu, ?_⟩
          rw [← boolMixed_assembleScalarNeighbors, isBestResponse_boolMixed_iff M v hp01.1 hp01.2]
          exact Or.inl ⟨rfl, hdiff⟩
        · simp at hR1
      · split_ifs at hR0 with hIv0
        · obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hR0
          have hpv0 : pv = 0 := UnitClosedInterval.mem_singleton.mp hRv
          subst hpv0
          obtain ⟨hw01, u, hu, hdiff⟩ := hle_iff.mp ⟨W, hW, hRw⟩
          obtain ⟨hp01, hall⟩ := hIv_mem_iff.mp hIv0
          refine ⟨hw01, hp01, hall, u, hu, ?_⟩
          rw [← boolMixed_assembleScalarNeighbors, isBestResponse_boolMixed_iff M v hp01.1 hp01.2]
          exact Or.inr (Or.inl ⟨rfl, hdiff⟩)
        · simp at hR0
      · obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hRmid
        obtain ⟨hw01, u, hu, hdiff⟩ := heq_iff.mp ⟨W, hW, hRw⟩
        obtain ⟨hp01, hall⟩ := hIv_mem_iff.mp hRv
        refine ⟨hw01, hp01, hall, u, hu, ?_⟩
        rw [← boolMixed_assembleScalarNeighbors, isBestResponse_boolMixed_iff M v hp01.1 hp01.2]
        exact Or.inr (Or.inr hdiff)
    · rintro ⟨hw01, hp01, hall, u, hu, hbr⟩
      have hIv_pv : Iv.mem pv := hIv_mem_iff.mpr ⟨hp01, hall⟩
      rw [← boolMixed_assembleScalarNeighbors,
        isBestResponse_boolMixed_iff M v hp01.1 hp01.2] at hbr
      rcases hbr with ⟨rfl, hdiff⟩ | ⟨rfl, hdiff⟩ | hdiff
      · obtain ⟨W, hW, hWw⟩ := hge_iff.mpr ⟨hw01, u, hu, hdiff⟩
        refine ⟨⟨W, UnitClosedInterval.singleton 1 zero_le_one le_rfl⟩, ?_, hWw,
          UnitClosedInterval.mem_singleton.mpr rfl⟩
        rw [List.mem_append, List.mem_append]; left; left
        simp only [hIv_pv, ↓reduceIte]
        exact List.mem_map.mpr ⟨W, hW, rfl⟩
      · obtain ⟨W, hW, hWw⟩ := hle_iff.mpr ⟨hw01, u, hu, hdiff⟩
        refine ⟨⟨W, UnitClosedInterval.singleton 0 le_rfl zero_le_one⟩, ?_, hWw,
          UnitClosedInterval.mem_singleton.mpr rfl⟩
        rw [List.mem_append, List.mem_append]; left; right
        simp only [hIv_pv, ↓reduceIte]
        exact List.mem_map.mpr ⟨W, hW, rfl⟩
      · obtain ⟨W, hW, hWw⟩ := heq_iff.mpr ⟨hw01, u, hu, hdiff⟩
        refine ⟨⟨W, Iv⟩, ?_, hWw, hIv_pv⟩
        rw [List.mem_append]; right
        exact List.mem_map.mpr ⟨W, hW, rfl⟩

/-- **Downstream rectangular table of `ExactTreeNash`** ([Kearns2007], §7.3.2, pp. 167–168):
a recursively defined list of axis-aligned closed rectangles in `[0, 1]²` representing the
exact `TreeNash` table `T(w, v)` passed from non-root vertex `v ≠ r` to `hT.parent r v`. -/
noncomputable def exactTreeNashTable (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r v : ι) : List UnitClosedRect :=
  if hv : v = r then
    []
  else
    let tuples := fintypePiList fun c : UpstreamNeighbors hT r v => exactTreeNashTable M hT r c.val
    tuples.flatMap fun τ => stepRectsForTuple M hT r hv τ
termination_by Fintype.card ι - (hT.pathTo r v).length
decreasing_by
  exact c.card_sub_length_pathTo_lt

/-- At the root vertex `r`, the downstream table `exactTreeNashTable M hT r r` is empty. -/
@[simp]
theorem exactTreeNashTable_self (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r : ι) : exactTreeNashTable M hT r r = [] := by
  rw [exactTreeNashTable, dite_eq_left rfl]

/-- **Exactness of `exactTreeNashTable`** ([Kearns2007], §7.3.2, p. 168): the finite union of
rectangles in `exactTreeNashTable M hT r v` coincides with the continuous `TreeNash` downstream
table `treePassTable` for exact mixed Nash equilibria. -/
theorem mem_exactTreeNashTable_iff_treePassTable (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) (w pv : ℝ) :
    (∃ R ∈ exactTreeNashTable M hT r v, R.mem w pv) ↔
      M.treePassTable hT r (fun _ => {x | IsMixedStrategy x}) 0 v (boolMixed w) (boolMixed pv) := by
  let rank (z : ι) := Fintype.card ι - (hT.pathTo r z).length
  induction v using (_root_.measure rank).wf.induction generalizing w pv with
  | h v ih =>
    rw [exactTreeNashTable, treePassTable_iff_exists_witness hv]
    simp only [hv, ↓reduceDIte, List.mem_flatMap, mem_fintypePiList_iff, IsTreePassWitness,
      Set.mem_ofPred_eq, isMixedStrategy_boolMixed_iff]
    constructor
    · rintro ⟨R, ⟨τ, hτ, hR⟩, hRmem⟩
      obtain ⟨hw01, hp01, hall, u, hu, hbr⟩ :=
        (mem_stepRectsForTuple_iff M hT r hv τ).mp ⟨R, hR, hRmem⟩
      refine ⟨fun c => boolMixed (u c), hw01, hp01, fun c => ?_, hbr⟩
      have hih := (ih c.val c.card_sub_length_pathTo_lt c.property.1 pv (u c)).mp
        ⟨τ c, hτ c, hall c, hu c⟩
      simpa only [eq_rec_constant] using hih
    · rintro ⟨uMix, hw01, hp01, hchild, hbr⟩
      have hu_ex : ∀ c : UpstreamNeighbors hT r v,
          ∃ Rc ∈ exactTreeNashTable M hT r c.val, Rc.mem pv (uMix c false) := by
        intro c
        have htab := hchild c
        have hmix_c : IsMixedStrategy (uMix c) :=
          ((treePassTable_iff_exists_witness c.property.1).mp htab).choose_spec.2.1
        rw [eq_boolMixed_of_isMixedStrategy hmix_c] at htab
        have hih := (ih c.val c.card_sub_length_pathTo_lt c.property.1 pv (uMix c false)).mpr
        exact hih (by simpa only [eq_rec_constant] using htab)
      classical
      choose τ hτ hτ_mem using hu_ex
      have hu_eq : uMix = fun c => boolMixed (uMix c false) := by
        funext c
        have htab := hchild c
        have hmix_c : IsMixedStrategy (uMix c) :=
          ((treePassTable_iff_exists_witness c.property.1).mp htab).choose_spec.2.1
        exact eq_boolMixed_of_isMixedStrategy hmix_c
      obtain ⟨R, hR, hRmem⟩ := (mem_stepRectsForTuple_iff M hT r hv τ).mpr
        ⟨hw01, hp01, fun c => (hτ_mem c).1, fun c => uMix c false, fun c => (hτ_mem c).2,
          hu_eq ▸ hbr⟩
      exact ⟨R, ⟨τ, hτ, hR⟩, hRmem⟩

/-- Step underlying [Kearns2007], §7.3.2 and Theorem 7.6 (p. 168) (noncomputable table semantics,
not the executable theorem; #7789): for `v ≠ r`, a pair `(w, pv)` belongs to the finite
rectangular union `exactTreeNashTable M hT r v` if and only if `w ∈ [0, 1]` and
`(boolMixed w, boolMixed pv)` extends to an exact equilibrium on the upstream subtree
`hT.treeSide v (hT.parent r v)`. -/
theorem mem_exactTreeNashTable_iff_exists_subtreeEquilibrium (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) (w pv : ℝ) :
    (∃ R ∈ exactTreeNashTable M hT r v, R.mem w pv) ↔
      (0 ≤ w ∧ w ≤ 1) ∧
        ∃ q : ι → Bool → ℝ,
          q (hT.parent r v) = boolMixed w ∧
          q v = boolMixed pv ∧
          ∀ z ∈ hT.treeSide v (hT.parent r v), M.IsBestResponse z (q z) (fun j => q j.val) := by
  rw [mem_exactTreeNashTable_iff_treePassTable M hT r hv,
    treePassTable_iff_exists_subtreeEquilibrium hv]
  simp only [Set.mem_ofPred_eq, isMixedStrategy_boolMixed_iff]
  refine and_congr_right fun _ => exists_congr fun q =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun ⟨_, hbr⟩ => hbr, fun hbr => ⟨fun z hz => (hbr z hz).1, hbr⟩⟩

/-- Step underlying [Kearns2007], §7.3.2 and Theorem 7.6 (p. 168) (noncomputable table semantics,
not the executable theorem; #7789): on any edge `hadj : M.graph.Adj v w` of the tree, `(pw, pv)`
belongs to `exactTreeNashTable M hT w v` and `(pv, pw)` belongs to `exactTreeNashTable M hT v w`
if and only if `(boolMixed pw, boolMixed pv)` extends to a global mixed Nash equilibrium of
`M.toCostGame`. -/
theorem mem_exactTreeNashTable_and_symm_iff_exists_isMixedNash (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) {v w : ι} (hadj : M.graph.Adj v w) (pw pv : ℝ) :
    (∃ R₁ ∈ exactTreeNashTable M hT w v, R₁.mem pw pv) ∧
      (∃ R₂ ∈ exactTreeNashTable M hT v w, R₂.mem pv pw) ↔
      ∃ p : ι → Bool → ℝ, M.toCostGame.IsMixedNash p ∧
        p w = boolMixed pw ∧ p v = boolMixed pv := by
  rw [mem_exactTreeNashTable_iff_exists_subtreeEquilibrium M hT w hadj.ne,
    mem_exactTreeNashTable_iff_exists_subtreeEquilibrium M hT v hadj.ne',
    hT.parent_eq_of_adj hadj, hT.parent_eq_of_adj hadj.symm]
  constructor
  · rintro ⟨⟨_, qv, hqv_w, hqv_v, hqv_br⟩, ⟨_, qw, hqw_v, hqw_w, hqw_br⟩⟩
    obtain ⟨p, hpw, hpv, _, hp_approx⟩ :=
      exists_isApproxNash_of_subtreeEquilibria (allowed := fun _ => Set.univ) hadj
        hqv_w hqv_v (fun _ _ => Set.mem_univ _) hqv_br
        hqw_v hqw_w (fun _ _ => Set.mem_univ _) hqw_br
    exact ⟨p, M.isApproxNash_zero_iff.mp hp_approx, hpw, hpv⟩
  · rintro ⟨p, hp, hpw, hpv⟩
    have hloc := M.isMixedNash_toCostGame_iff_local.mp hp
    have hpw01 : 0 ≤ pw ∧ pw ≤ 1 := isMixedStrategy_boolMixed_iff.mp (hpw ▸ hp.1 w)
    have hpv01 : 0 ≤ pv ∧ pv ≤ 1 := isMixedStrategy_boolMixed_iff.mp (hpv ▸ hp.1 v)
    exact ⟨⟨hpw01, p, hpw, hpv, fun z _ => hloc z⟩, ⟨hpv01, p, hpv, hpw, fun z _ => hloc z⟩⟩

/-- Number of vertices in the upstream subtree `UP_G(v) = hT.treeSide v (hT.parent r v)` for
`v ≠ r`. -/
@[expose] noncomputable def subtreeCard {G : SimpleGraph ι} (hT : G.IsTree) (r v : ι) : ℕ :=
  open Classical in
  (Finset.univ.filter fun z : ι => z ∈ hT.treeSide v (hT.parent r v)).card

omit [DecidableEq ι] in
/-- Distinct upstream neighbors of any vertex `v` in a rooted tree have pairwise disjoint
upstream subtrees `treeSide c.val (hT.parent r c.val)`. -/
private theorem pairwiseDisjoint_upstream_treeSide {G : SimpleGraph ι} (hT : G.IsTree) (r v : ι)
    [Fintype (UpstreamNeighbors hT r v)]
    [∀ c : UpstreamNeighbors hT r v, DecidablePred (· ∈ hT.treeSide c.val (hT.parent r c.val))] :
    Set.PairwiseDisjoint ((Finset.univ : Finset (UpstreamNeighbors hT r v)) :
      Set (UpstreamNeighbors hT r v)) fun c =>
      Finset.univ.filter fun z : ι => z ∈ hT.treeSide c.val (hT.parent r c.val) := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
  rw [c₁.parent_eq] at hz₁
  rw [c₂.parent_eq] at hz₂
  exact hne (upstream_unique_of_mem_treeSide hz₁ hz₂)

private theorem subtreeCard_eq_one_add_sum {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    {v : ι} (hv : v ≠ r) :
    subtreeCard hT r v = 1 + ∑ c : UpstreamNeighbors hT r v, subtreeCard hT r c.val := by
  classical
  unfold subtreeCard
  have hdecomp :
      (Finset.univ.filter fun z : ι => z ∈ hT.treeSide v (hT.parent r v)) =
        insert v (Finset.univ.biUnion fun c : UpstreamNeighbors hT r v =>
          Finset.univ.filter fun z : ι => z ∈ hT.treeSide c.val (hT.parent r c.val)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, mem_treeSide_parent_iff hT hv, UpstreamNeighbors.parent_eq]
  have hv_notMem : v ∉ Finset.univ.biUnion fun c : UpstreamNeighbors hT r v =>
      Finset.univ.filter fun z : ι => z ∈ hT.treeSide c.val (hT.parent r c.val) := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, not_exists]
    intro c hc
    rw [c.parent_eq] at hc
    exact hT.not_mem_treeSide_other c.adj hc
  rw [hdecomp, Finset.card_insert_of_notMem hv_notMem,
    Finset.card_biUnion (pairwiseDisjoint_upstream_treeSide hT r v), add_comm]

/-- **Exponential rectangle-count bound for `ExactTreeNash`** ([Kearns2007], §7.3.2, p. 168):
the downstream rectangular table at `v ≠ r` contains at most `8 ^ subtreeCard hT r v` rectangles
(and hence at most `8 ^ Fintype.card ι` rectangles). -/
theorem exactTreeNashTable_length_le_subtree (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) :
    (exactTreeNashTable M hT r v).length ≤ 8 ^ subtreeCard hT r v := by
  let rank (z : ι) := Fintype.card ι - (hT.pathTo r z).length
  induction v using (_root_.measure rank).wf.induction with
  | h v ih =>
    rw [exactTreeNashTable]
    simp only [hv, ↓reduceDIte, List.length_flatMap]
    let tuples := fintypePiList fun c : UpstreamNeighbors hT r v => exactTreeNashTable M hT r c.val
    calc (tuples.map fun τ => (stepRectsForTuple M hT r hv τ).length).sum
        ≤ (tuples.map fun _ => 8).sum :=
          list_sum_map_le tuples _ _ fun τ _ => stepRectsForTuple_length_le M hT r hv τ
      _ = 8 * ∏ c : UpstreamNeighbors hT r v, (exactTreeNashTable M hT r c.val).length := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm, fintypePiList_length]
      _ ≤ 8 * ∏ c : UpstreamNeighbors hT r v, 8 ^ subtreeCard hT r c.val := by
          refine Nat.mul_le_mul_left 8 (Finset.prod_le_prod fun c _ => ?_)
          exact ih c.val c.card_sub_length_pathTo_lt c.property.1
      _ = 8 ^ (1 + ∑ c : UpstreamNeighbors hT r v, subtreeCard hT r c.val) := by
          rw [Finset.prod_pow_eq_pow_sum, pow_add, pow_one]
      _ = 8 ^ subtreeCard hT r v := by
          rw [subtreeCard_eq_one_add_sum hT r hv]

/-- Global exponential bound `(exactTreeNashTable M hT r v).length ≤ 8 ^ Fintype.card ι`. -/
theorem exactTreeNashTable_length_le (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r v : ι) :
    (exactTreeNashTable M hT r v).length ≤ 8 ^ Fintype.card ι := by
  rcases eq_or_ne v r with rfl | hv
  · rw [exactTreeNashTable]; simp
  · refine (exactTreeNashTable_length_le_subtree M hT r hv).trans ?_
    refine Nat.pow_le_pow_right (by norm_num) ?_
    classical
    simpa [subtreeCard] using Finset.card_filter_le (Finset.univ : Finset ι) _

/-! ### Root interval table of `ExactTreeNash` -/

/-- Root-interval step at the root `r` for a single tuple `τ` of upstream rectangles:
produces at most `3` closed subintervals of `[0, 1]` (`{1}`, `{0}`, and `I_r`). -/
private noncomputable def rootIntervalsForTuple (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι)
    (τ : UpstreamNeighbors hT r r → UnitClosedRect) : List UnitClosedInterval :=
  open Classical in
  match UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => []
  | some Ir =>
    let lo : UpstreamNeighbors hT r r → ℝ := fun c => (τ c).vInt.lo
    let hi : UpstreamNeighbors hT r r → ℝ := fun c => (τ c).vInt.hi
    let val (e : UpstreamNeighbors hT r r → Bool) : ℝ :=
      M.binaryPayoffDiff r (assembleRootScalarNeighbors hT r (boxCorner lo hi e))
    let hasGe : Prop := ∃ e, 0 ≤ val e
    let hasLe : Prop := ∃ e, val e ≤ 0
    let i1 : List UnitClosedInterval :=
      if Ir.mem 1 ∧ hasGe then [UnitClosedInterval.singleton 1 zero_le_one le_rfl] else []
    let i0 : List UnitClosedInterval :=
      if Ir.mem 0 ∧ hasLe then [UnitClosedInterval.singleton 0 le_rfl zero_le_one] else []
    let iMid : List UnitClosedInterval :=
      if hasLe ∧ hasGe then [Ir] else []
    i1 ++ i0 ++ iMid

private theorem rootIntervalsForTuple_length_le (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι)
    (τ : UpstreamNeighbors hT r r → UnitClosedRect) :
    (rootIntervalsForTuple M hT r τ).length ≤ 3 := by
  classical
  unfold rootIntervalsForTuple
  dsimp only
  cases UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => simp
  | some Ir =>
    dsimp only
    simp only [List.length_append]
    split_ifs <;> simp

private theorem mem_rootIntervalsForTuple_iff (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι)
    (τ : UpstreamNeighbors hT r r → UnitClosedRect) {pr : ℝ} :
    (∃ I ∈ rootIntervalsForTuple M hT r τ, I.mem pr) ↔
      (0 ≤ pr ∧ pr ≤ 1) ∧
        (∀ c, (τ c).wInt.mem pr) ∧
        ∃ u : UpstreamNeighbors hT r r → ℝ,
          (∀ c, (τ c).vInt.mem (u c)) ∧
          M.IsBestResponse r (boolMixed pr)
            (assembleRootNeighbors (S := fun _ => Bool) hT r (fun c => boolMixed (u c))) := by
  classical
  have hinter_iff := mem_interList_wInt_iff τ pr
  let lo : UpstreamNeighbors hT r r → ℝ := fun c => (τ c).vInt.lo
  let hi : UpstreamNeighbors hT r r → ℝ := fun c => (τ c).vInt.hi
  have hle : ∀ c, lo c ≤ hi c := fun c => (τ c).vInt.lo_le_hi
  have hma := isMultiaffine_binaryPayoffDiff_root M hT r
  unfold rootIntervalsForTuple
  dsimp only
  cases hIr : UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none =>
    simp only [List.not_mem_nil, false_and, exists_false, false_iff]
    rintro ⟨hpr, hall, -⟩
    have ⟨Ir, hIr_mem, _⟩ := hinter_iff.mpr ⟨hpr, hall⟩
    rw [hIr] at hIr_mem
    exact Option.not_mem_none Ir hIr_mem
  | some Ir =>
    dsimp only
    have hIr_mem_iff : Ir.mem pr ↔ (0 ≤ pr ∧ pr ≤ 1) ∧ ∀ c, (τ c).wInt.mem pr := by
      simpa [hIr] using hinter_iff
    constructor
    · rintro ⟨I, hI, hIpr⟩
      rw [List.mem_append, List.mem_append] at hI
      rcases hI with (hI1 | hI0) | hImid
      · split_ifs at hI1 with hcond
        · simp only [List.mem_singleton] at hI1; subst hI1
          have hpr1 : pr = 1 := UnitClosedInterval.mem_singleton.mp hIpr
          subst hpr1
          obtain ⟨hpr01, hall⟩ := hIr_mem_iff.mp hcond.1
          obtain ⟨u, hu, hdiff⟩ := (hma.exists_nonneg_iff_corner hle).mpr hcond.2
          refine ⟨hpr01, hall, u, hu, ?_⟩
          rw [← boolMixed_assembleRootScalarNeighbors,
            isBestResponse_boolMixed_iff M r hpr01.1 hpr01.2]
          exact Or.inl ⟨rfl, hdiff⟩
        · simp at hI1
      · split_ifs at hI0 with hcond
        · simp only [List.mem_singleton] at hI0; subst hI0
          have hpr0 : pr = 0 := UnitClosedInterval.mem_singleton.mp hIpr
          subst hpr0
          obtain ⟨hpr01, hall⟩ := hIr_mem_iff.mp hcond.1
          obtain ⟨u, hu, hdiff⟩ := (hma.exists_nonpos_iff_corner hle).mpr hcond.2
          refine ⟨hpr01, hall, u, hu, ?_⟩
          rw [← boolMixed_assembleRootScalarNeighbors,
            isBestResponse_boolMixed_iff M r hpr01.1 hpr01.2]
          exact Or.inr (Or.inl ⟨rfl, hdiff⟩)
        · simp at hI0
      · split_ifs at hImid with hcond
        · simp only [List.mem_singleton] at hImid; subst hImid
          obtain ⟨hpr01, hall⟩ := hIr_mem_iff.mp hIpr
          obtain ⟨u, hu, hdiff⟩ := (hma.exists_eq_zero_iff_corners hle).mpr hcond
          refine ⟨hpr01, hall, u, hu, ?_⟩
          rw [← boolMixed_assembleRootScalarNeighbors,
            isBestResponse_boolMixed_iff M r hpr01.1 hpr01.2]
          exact Or.inr (Or.inr hdiff)
        · simp at hImid
    · rintro ⟨hpr01, hall, u, hu, hbr⟩
      have hIr_pr : Ir.mem pr := hIr_mem_iff.mpr ⟨hpr01, hall⟩
      rw [← boolMixed_assembleRootScalarNeighbors,
        isBestResponse_boolMixed_iff M r hpr01.1 hpr01.2] at hbr
      rcases hbr with ⟨rfl, hdiff⟩ | ⟨rfl, hdiff⟩ | hdiff
      · have hge := (hma.exists_nonneg_iff_corner hle).mp ⟨u, hu, hdiff⟩
        refine ⟨UnitClosedInterval.singleton 1 zero_le_one le_rfl, ?_,
          UnitClosedInterval.mem_singleton.mpr rfl⟩
        rw [List.mem_append, List.mem_append]; left; left
        split_ifs with h
        · exact List.mem_singleton.mpr rfl
        · exact absurd ⟨hIr_pr, hge⟩ h
      · have hle' := (hma.exists_nonpos_iff_corner hle).mp ⟨u, hu, hdiff⟩
        refine ⟨UnitClosedInterval.singleton 0 le_rfl zero_le_one, ?_,
          UnitClosedInterval.mem_singleton.mpr rfl⟩
        rw [List.mem_append, List.mem_append]; left; right
        split_ifs with h
        · exact List.mem_singleton.mpr rfl
        · exact absurd ⟨hIr_pr, hle'⟩ h
      · have heq := (hma.exists_eq_zero_iff_corners hle).mp ⟨u, hu, hdiff⟩
        refine ⟨Ir, ?_, hIr_pr⟩
        rw [List.mem_append]; right
        split_ifs with h
        · exact List.mem_singleton.mpr rfl
        · exact absurd heq h

/-- **Root interval table of `ExactTreeNash`** ([Kearns2007], §7.3.2, p. 168):
a finite list of closed subintervals of `[0, 1]` whose union equals the set of all exact
mixed Nash equilibrium probabilities for the root `r`. -/
noncomputable def exactTreeNashRootTable (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) : List UnitClosedInterval :=
  let tuples := fintypePiList fun c : UpstreamNeighbors hT r r => exactTreeNashTable M hT r c.val
  tuples.flatMap fun τ => rootIntervalsForTuple M hT r τ

/-- **Exactness of `exactTreeNashRootTable`** ([Kearns2007], §7.3.2, p. 168): the finite union of
closed intervals in `exactTreeNashRootTable M hT r` coincides with `rootPassTable`. -/
theorem mem_exactTreeNashRootTable_iff_rootPassTable (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) (pr : ℝ) :
    (∃ I ∈ exactTreeNashRootTable M hT r, I.mem pr) ↔
      M.rootPassTable hT r (fun _ => {x | IsMixedStrategy x}) 0 (boolMixed pr) := by
  unfold exactTreeNashRootTable rootPassTable
  simp only [List.mem_flatMap, mem_fintypePiList_iff, IsRootPassWitness, Set.mem_ofPred_eq,
    isMixedStrategy_boolMixed_iff]
  constructor
  · rintro ⟨I, ⟨τ, hτ, hI⟩, hIpr⟩
    obtain ⟨hpr01, hall, u, hu, hbr⟩ :=
      (mem_rootIntervalsForTuple_iff M hT r τ).mp ⟨I, hI, hIpr⟩
    refine ⟨fun c => boolMixed (u c), hpr01, fun c => ?_, hbr⟩
    have htab := (mem_exactTreeNashTable_iff_treePassTable M hT r c.property.1 pr (u c)).mp
      ⟨τ c, hτ c, hall c, hu c⟩
    simpa only [eq_rec_constant] using htab
  · rintro ⟨uMix, hpr01, hchild, hbr⟩
    have hu_ex : ∀ c : UpstreamNeighbors hT r r,
        ∃ Rc ∈ exactTreeNashTable M hT r c.val, Rc.mem pr (uMix c false) := by
      intro c
      have htab := hchild c
      have hmix_c : IsMixedStrategy (uMix c) :=
        ((treePassTable_iff_exists_witness c.property.1).mp htab).choose_spec.2.1
      rw [eq_boolMixed_of_isMixedStrategy hmix_c] at htab
      exact (mem_exactTreeNashTable_iff_treePassTable M hT r c.property.1 pr (uMix c false)).mpr
        (by simpa only [eq_rec_constant] using htab)
    classical
    choose τ hτ hτ_mem using hu_ex
    have hu_eq : uMix = fun c => boolMixed (uMix c false) := by
      funext c
      have htab := hchild c
      have hmix_c : IsMixedStrategy (uMix c) :=
        ((treePassTable_iff_exists_witness c.property.1).mp htab).choose_spec.2.1
      exact eq_boolMixed_of_isMixedStrategy hmix_c
    obtain ⟨I, hI, hIpr⟩ := (mem_rootIntervalsForTuple_iff M hT r τ).mpr
      ⟨hpr01, fun c => (hτ_mem c).1, fun c => uMix c false, fun c => (hτ_mem c).2,
        hu_eq ▸ hbr⟩
    exact ⟨I, ⟨τ, hτ, hI⟩, hIpr⟩

/-- Step underlying [Kearns2007], §7.3.2 and Theorem 7.6 (p. 168) (noncomputable table semantics,
not the executable theorem; #7789): `pr` belongs to the finite interval union
`exactTreeNashRootTable M hT r` if and only if `boolMixed pr` extends to a global mixed Nash
equilibrium of `M.toCostGame`. -/
theorem mem_exactTreeNashRootTable_iff_exists_isMixedNash (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) (pr : ℝ) :
    (∃ I ∈ exactTreeNashRootTable M hT r, I.mem pr) ↔
      ∃ p : ι → Bool → ℝ, M.toCostGame.IsMixedNash p ∧ p r = boolMixed pr := by
  rw [mem_exactTreeNashRootTable_iff_rootPassTable, rootPassTable_iff_exists_isApproxNash]
  constructor
  · rintro ⟨p, hpr, _, hp_approx⟩
    exact ⟨p, M.isApproxNash_zero_iff.mp hp_approx, hpr⟩
  · rintro ⟨p, hp, hpr⟩
    exact ⟨p, hpr, hp.1, M.isApproxNash_zero_iff.mpr hp⟩

/-- Exponential upper bound on the number of closed intervals in `exactTreeNashRootTable`:
at most `3 * 8 ^ (Fintype.card ι - 1) ≤ 8 ^ Fintype.card ι`. -/
theorem exactTreeNashRootTable_length_le (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    (exactTreeNashRootTable M hT r).length ≤ 8 ^ Fintype.card ι := by
  classical
  have hsum_sub : ∑ c : UpstreamNeighbors hT r r, subtreeCard hT r c.val = Fintype.card ι - 1 := by
    unfold subtreeCard
    rw [← Finset.card_biUnion (pairwiseDisjoint_upstream_treeSide hT r r)]
    have hbi : (Finset.univ.biUnion fun c : UpstreamNeighbors hT r r =>
        Finset.univ.filter fun z : ι => z ∈ hT.treeSide c.val (hT.parent r c.val)) =
        Finset.univ.erase r := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨c, hz⟩ hzr
        subst hzr
        rw [c.parent_eq] at hz
        exact hT.not_mem_treeSide_other ((hT.adj_iff_parent z).mpr (Or.inr c.property)).symm hz
      · intro hzr
        obtain ⟨c, hc⟩ := exists_upstream_mem_treeSide_root hT r hzr
        exact ⟨c, by simpa [c.parent_eq] using hc⟩
    rw [hbi, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨r⟩
  unfold exactTreeNashRootTable
  rw [List.length_flatMap]
  let tuples := fintypePiList fun c : UpstreamNeighbors hT r r => exactTreeNashTable M hT r c.val
  calc (tuples.map fun τ => (rootIntervalsForTuple M hT r τ).length).sum
      ≤ (tuples.map fun _ => 3).sum :=
        list_sum_map_le tuples _ _ fun τ _ => rootIntervalsForTuple_length_le M hT r τ
    _ = 3 * ∏ c : UpstreamNeighbors hT r r, (exactTreeNashTable M hT r c.val).length := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm, fintypePiList_length]
    _ ≤ 3 * ∏ c : UpstreamNeighbors hT r r, 8 ^ subtreeCard hT r c.val :=
        Nat.mul_le_mul_left 3 (Finset.prod_le_prod fun c _ =>
          exactTreeNashTable_length_le_subtree M hT r c.property.1)
    _ = 3 * 8 ^ (Fintype.card ι - 1) := by
        rw [Finset.prod_pow_eq_pow_sum, hsum_sub]
    _ ≤ 8 * 8 ^ (Fintype.card ι - 1) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 8 ^ Fintype.card ι := by
        conv_rhs => rw [show Fintype.card ι = 1 + (Fintype.card ι - 1) by omega]
        rw [pow_add, pow_one]

/-- Nonemptiness of `exactTreeNashRootTable` (guaranteed by Nash's existence theorem). -/
theorem exactTreeNashRootTable_ne_nil (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    exactTreeNashRootTable M hT r ≠ [] := by
  obtain ⟨p, hp⟩ := M.toCostGame.exists_isMixedNash
  obtain ⟨I, hI, _⟩ := (mem_exactTreeNashRootTable_iff_exists_isMixedNash M hT r (p r false)).mpr
    ⟨p, hp, eq_boolMixed_of_isMixedStrategy (hp.1 r)⟩
  exact List.ne_nil_of_mem hI

/-! ### Constructive upstream witness extraction and rationality -/

/-- Exact rational-preserving witness extraction on a hypercube box for a multiaffine payoff
difference `g`. -/
private noncomputable def extractBoxWitness {α : Type*} [Fintype α] [DecidableEq α]
    (g : (α → ℝ) → ℝ) (lo hi : α → ℝ) (pv : ℝ) : α → ℝ :=
  open Classical in
  let corners : List (α → Bool) := Finset.univ.toList
  if pv = 1 then
    match corners.find? fun e => decide (0 ≤ g (boxCorner lo hi e)) with
    | some e => boxCorner lo hi e
    | none => lo
  else if pv = 0 then
    match corners.find? fun e => decide (g (boxCorner lo hi e) ≤ 0) with
    | some e => boxCorner lo hi e
    | none => lo
  else
    match corners.find? fun e => decide (g (boxCorner lo hi e) ≤ 0),
        corners.find? fun e => decide (0 ≤ g (boxCorner lo hi e)) with
    | some e₁, some e₂ => edgeWalkZero g lo hi e₁ e₂
    | _, _ => lo

/-- Shared existence helper for `List.find?` on a list containing a satisfying witness. -/
private theorem exists_find?_eq_some {α : Type*} (L : List α) (p : α → Bool)
    (hex : ∃ x ∈ L, p x = true) : ∃ x, L.find? p = some x := by
  cases hf : L.find? p with
  | some x => exact ⟨x, rfl⟩
  | none =>
    obtain ⟨x₀, hx₀, hp₀⟩ := hex
    exact absurd hp₀ (by simpa using List.find?_eq_none.mp hf x₀ hx₀)

private theorem extractBoxWitness_spec {α : Type*} [Fintype α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i)
    {pv : ℝ}
    (hex : ∃ u : α → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧
      ((pv = 1 ∧ 0 ≤ g u) ∨ (pv = 0 ∧ g u ≤ 0) ∨ g u = 0)) :
    (∀ i, lo i ≤ extractBoxWitness g lo hi pv i ∧ extractBoxWitness g lo hi pv i ≤ hi i) ∧
      ((pv = 1 ∧ 0 ≤ g (extractBoxWitness g lo hi pv)) ∨
        (pv = 0 ∧ g (extractBoxWitness g lo hi pv) ≤ 0) ∨
        g (extractBoxWitness g lo hi pv) = 0) := by
  classical
  obtain ⟨u, hu, hcond⟩ := hex
  unfold extractBoxWitness
  dsimp only
  split_ifs with hpv1 hpv0
  · subst hpv1
    obtain ⟨e₀, he₀⟩ := (hg.exists_nonneg_iff_corner hle).mp
      ⟨u, hu, by rcases hcond with ⟨_, h⟩ | ⟨h, _⟩ | h <;> linarith⟩
    obtain ⟨e, he⟩ := exists_find?_eq_some Finset.univ.toList
      (fun e => decide (0 ≤ g (boxCorner lo hi e)))
      ⟨e₀, Finset.mem_toList.mpr (Finset.mem_univ e₀), decide_eq_true he₀⟩
    rw [he]
    have hge_e : 0 ≤ g (boxCorner lo hi e) := by simpa using List.find?_some he
    exact ⟨boxCorner_mem hle e, Or.inl ⟨rfl, hge_e⟩⟩
  · subst hpv0
    obtain ⟨e₀, he₀⟩ := (hg.exists_nonpos_iff_corner hle).mp
      ⟨u, hu, by rcases hcond with ⟨h, _⟩ | ⟨_, h⟩ | h <;> linarith⟩
    obtain ⟨e, he⟩ := exists_find?_eq_some Finset.univ.toList
      (fun e => decide (g (boxCorner lo hi e) ≤ 0))
      ⟨e₀, Finset.mem_toList.mpr (Finset.mem_univ e₀), decide_eq_true he₀⟩
    rw [he]
    have hle_e : g (boxCorner lo hi e) ≤ 0 := by simpa using List.find?_some he
    exact ⟨boxCorner_mem hle e, Or.inr (Or.inl ⟨rfl, hle_e⟩)⟩
  · have hgu : g u = 0 := by
      rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ | h
      · exact absurd h hpv1
      · exact absurd h hpv0
      · exact h
    obtain ⟨⟨e₁₀, h₁₀⟩, ⟨e₂₀, h₂₀⟩⟩ := (hg.exists_eq_zero_iff_corners hle).mp ⟨u, hu, hgu⟩
    obtain ⟨e₁, he₁⟩ := exists_find?_eq_some Finset.univ.toList
      (fun e => decide (g (boxCorner lo hi e) ≤ 0))
      ⟨e₁₀, Finset.mem_toList.mpr (Finset.mem_univ e₁₀), decide_eq_true h₁₀⟩
    obtain ⟨e₂, he₂⟩ := exists_find?_eq_some Finset.univ.toList
      (fun e => decide (0 ≤ g (boxCorner lo hi e)))
      ⟨e₂₀, Finset.mem_toList.mpr (Finset.mem_univ e₂₀), decide_eq_true h₂₀⟩
    rw [he₁, he₂]
    have hspec := edgeWalkZero_spec hg hle
      (by simpa using List.find?_some he₁) (by simpa using List.find?_some he₂)
    exact ⟨hspec.1, Or.inr (Or.inr hspec.2)⟩

/-- Node state carried during the upstream pass of `ExactTreeNash`. -/
private structure ExactNodeChoice (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r : ι) (i : ι) where
  prob : ℝ
  upstream : UpstreamNeighbors hT r i → ℝ

/-- Select the first matching upstream rectangle tuple and extract a witness in its box. -/
private noncomputable def pickUpstreamWitness {α : Type*} [Fintype α] [DecidableEq α]
    (tuples : List (α → UnitClosedRect)) (pred : (α → UnitClosedRect) → Prop)
    (g : (α → ℝ) → ℝ) (pv : ℝ) : α → ℝ :=
  open Classical in
  match tuples.find? fun τ => decide (pred τ) with
  | some τ => extractBoxWitness g (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) pv
  | none => fun _ => 0

private theorem pickUpstreamWitness_spec {α : Type*} [Fintype α] [DecidableEq α]
    {tuples : List (α → UnitClosedRect)} {pred : (α → UnitClosedRect) → Prop}
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {pv : ℝ}
    (hex : ∃ τ ∈ tuples, pred τ)
    (hpred : ∀ τ ∈ tuples, pred τ →
      ∃ u : α → ℝ, (∀ c, (τ c).vInt.mem (u c)) ∧
        ((pv = 1 ∧ 0 ≤ g u) ∨ (pv = 0 ∧ g u ≤ 0) ∨ g u = 0)) :
    ∃ τ ∈ tuples, pred τ ∧
      (∀ c, (τ c).vInt.mem (pickUpstreamWitness tuples pred g pv c)) ∧
      ((pv = 1 ∧ 0 ≤ g (pickUpstreamWitness tuples pred g pv)) ∨
        (pv = 0 ∧ g (pickUpstreamWitness tuples pred g pv) ≤ 0) ∨
        g (pickUpstreamWitness tuples pred g pv) = 0) := by
  classical
  obtain ⟨τ, hfind⟩ := exists_find?_eq_some tuples _ <|
    let ⟨τ₀, hτ₀, hp₀⟩ := hex; ⟨τ₀, hτ₀, decide_eq_true hp₀⟩
  have hτ_mem : τ ∈ tuples := List.mem_of_find?_eq_some hfind
  have hτ_ok : pred τ := by simpa using List.find?_some hfind
  have hbox := extractBoxWitness_spec hg (fun c => (τ c).vInt.lo_le_hi) (hpred τ hτ_mem hτ_ok)
  refine ⟨τ, hτ_mem, hτ_ok, ?_⟩
  simpa only [pickUpstreamWitness, hfind, UnitClosedInterval.mem] using hbox

/-- Root selection step for `ExactTreeNash`. -/
private noncomputable def exactRootChoice (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) : ExactNodeChoice M hT r r :=
  let pr : ℝ := match exactTreeNashRootTable M hT r with | I :: _ => I.lo | [] => 0
  ⟨pr, pickUpstreamWitness
    (fintypePiList fun c : UpstreamNeighbors hT r r => exactTreeNashTable M hT r c.val)
    (fun τ => ∃ I ∈ rootIntervalsForTuple M hT r τ, I.mem pr)
    (fun u => M.binaryPayoffDiff r (assembleRootScalarNeighbors hT r u)) pr⟩

private theorem exactRootChoice_spec (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    (∀ c : UpstreamNeighbors hT r r,
      ∃ R ∈ exactTreeNashTable M hT r c.val,
        R.mem (exactRootChoice M hT r).prob ((exactRootChoice M hT r).upstream c)) ∧
    M.IsBestResponse r (boolMixed (exactRootChoice M hT r).prob)
      (assembleRootNeighbors (S := fun _ => Bool) hT r fun c =>
        boolMixed ((exactRootChoice M hT r).upstream c)) := by
  let pr := (exactRootChoice M hT r).prob
  have hpr_mem : ∃ I ∈ exactTreeNashRootTable M hT r, I.mem pr := by
    have hne := M.exactTreeNashRootTable_ne_nil hT r
    cases htab : exactTreeNashRootTable M hT r with
    | nil => exact absurd htab hne
    | cons I _ =>
      exact ⟨I, List.mem_cons_self .., by simp only [pr, exactRootChoice, htab]; exact I.mem_lo⟩
  obtain ⟨I, hI, hIpr⟩ := hpr_mem
  rw [exactTreeNashRootTable, List.mem_flatMap] at hI
  obtain ⟨τ₀, hτ₀, hIτ₀⟩ := hI
  obtain ⟨τ, hτ_mem, hτ_ok, hu_box, hu_br⟩ := pickUpstreamWitness_spec
    (pred := fun τ => ∃ I ∈ rootIntervalsForTuple M hT r τ, I.mem pr) (pv := pr)
    (isMultiaffine_binaryPayoffDiff_root M hT r) ⟨τ₀, hτ₀, I, hIτ₀, hIpr⟩ fun τ _ hτ => by
      have hs := (mem_rootIntervalsForTuple_iff M hT r τ).mp hτ
      obtain ⟨u₀, hu₀, hbr₀⟩ := hs.2.2
      rw [← boolMixed_assembleRootScalarNeighbors,
        isBestResponse_boolMixed_iff M r hs.1.1 hs.1.2] at hbr₀
      exact ⟨u₀, hu₀, hbr₀⟩
  have hspec := (mem_rootIntervalsForTuple_iff M hT r τ).mp hτ_ok
  refine ⟨fun c => ⟨τ c, (mem_fintypePiList_iff _ _).mp hτ_mem c, hspec.2.1 c, hu_box c⟩, ?_⟩
  rw [← boolMixed_assembleRootScalarNeighbors,
    isBestResponse_boolMixed_iff M r hspec.1.1 hspec.1.2]
  exact hu_br

/-- Non-root selection step for `ExactTreeNash`. -/
private noncomputable def exactChildChoice (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {i : ι} (hi : i ≠ r) (pw pi : ℝ) :
    ExactNodeChoice M hT r i :=
  ⟨pi, pickUpstreamWitness
    (fintypePiList fun c : UpstreamNeighbors hT r i => exactTreeNashTable M hT r c.val)
    (fun τ => ∃ R ∈ stepRectsForTuple M hT r hi τ, R.mem pw pi)
    (fun u => M.binaryPayoffDiff i (assembleScalarNeighbors hT r hi pw u)) pi⟩

private theorem exactChildChoice_spec (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {i : ι} (hi : i ≠ r) {pw pi : ℝ}
    (htab_i : ∃ R ∈ exactTreeNashTable M hT r i, R.mem pw pi) :
    (∀ c : UpstreamNeighbors hT r i,
      ∃ R ∈ exactTreeNashTable M hT r c.val,
        R.mem pi ((exactChildChoice M hT r hi pw pi).upstream c)) ∧
    M.IsBestResponse i (boolMixed pi)
      (assembleNeighbors (S := fun _ => Bool) hT r hi (boolMixed pw) fun c =>
        boolMixed ((exactChildChoice M hT r hi pw pi).upstream c)) := by
  obtain ⟨R, hR, hRmem⟩ := htab_i
  rw [exactTreeNashTable] at hR
  simp only [hi, ↓reduceDIte, List.mem_flatMap] at hR
  obtain ⟨τ₀, hτ₀, hRτ₀⟩ := hR
  obtain ⟨τ, hτ_mem, hτ_ok, hu_box, hu_br⟩ := pickUpstreamWitness_spec
    (pred := fun τ => ∃ R ∈ stepRectsForTuple M hT r hi τ, R.mem pw pi) (pv := pi)
    (isMultiaffine_binaryPayoffDiff_upstream M hT r hi pw) ⟨τ₀, hτ₀, R, hRτ₀, hRmem⟩
    fun τ _ hτ => by
      have hs := (mem_stepRectsForTuple_iff M hT r hi τ).mp hτ
      obtain ⟨u₀, hu₀, hbr₀⟩ := hs.2.2.2
      rw [← boolMixed_assembleScalarNeighbors,
        isBestResponse_boolMixed_iff M i hs.2.1.1 hs.2.1.2] at hbr₀
      exact ⟨u₀, hu₀, hbr₀⟩
  have hspec := (mem_stepRectsForTuple_iff M hT r hi τ).mp hτ_ok
  refine ⟨fun c => ⟨τ c, (mem_fintypePiList_iff _ _).mp hτ_mem c, hspec.2.2.1 c, hu_box c⟩, ?_⟩
  rw [← boolMixed_assembleScalarNeighbors,
    isBestResponse_boolMixed_iff M i hspec.2.1.1 hspec.2.1.2]
  exact hu_br

omit [Fintype ι] [DecidableEq ι] in
private def ExactNodeChoice.ofEq {M : GraphicalGame ι (fun _ => Bool)} {hT : M.graph.IsTree}
    {r i j : ι} (h : i = j) (nc : ExactNodeChoice M hT r j) : ExactNodeChoice M hT r i :=
  h ▸ nc

omit [Fintype ι] [DecidableEq ι] in
@[simp] private theorem ExactNodeChoice.ofEq_rfl {M : GraphicalGame ι (fun _ => Bool)}
    {hT : M.graph.IsTree} {r i : ι} (nc : ExactNodeChoice M hT r i) :
    ExactNodeChoice.ofEq rfl nc = nc := rfl

private noncomputable def exactTreeNashNode (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) (i : ι) : ExactNodeChoice M hT r i :=
  if hi : i = r then
    ExactNodeChoice.ofEq hi (exactRootChoice M hT r)
  else
    let par := exactTreeNashNode M hT r (hT.parent r i)
    exactChildChoice M hT r hi par.prob (par.upstream ⟨i, hi, rfl⟩)
termination_by (hT.pathTo r i).length
decreasing_by
  have hstep := hT.length_pathTo_parent r hi
  omega

private theorem exactTreeNashNode_root (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    exactTreeNashNode M hT r r = exactRootChoice M hT r := by
  rw [exactTreeNashNode]
  simp

private theorem exactTreeNashNode_ne (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {i : ι} (hi : i ≠ r) :
    exactTreeNashNode M hT r i =
      exactChildChoice M hT r hi (exactTreeNashNode M hT r (hT.parent r i)).prob
        ((exactTreeNashNode M hT r (hT.parent r i)).upstream ⟨i, hi, rfl⟩) := by
  conv_lhs => rw [exactTreeNashNode]
  simp only [hi, ↓reduceDIte]

/-- Probability of playing `false` assigned to player `i` by `ExactTreeNash`
([Kearns2007], §7.3.2 & Theorem 7.6, p. 168). -/
private noncomputable def exactTreeNashProb (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r i : ι) : ℝ :=
  (exactTreeNashNode M hT r i).prob

/-- Mixed strategy profile selected noncomputably using the finite rectangular tables of
**`ExactTreeNash`** ([Kearns2007], §7.3.2, pp. 167–168). -/
noncomputable def exactTreeNash (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r : ι) : ι → Bool → ℝ :=
  fun i => boolMixed (exactTreeNashProb M hT r i)

/-- Equilibrium correctness step underlying [Kearns2007], Theorem 7.6 (p. 168).
The profile selected by `exactTreeNash` is a mixed Nash equilibrium of the finite binary tree
graphical game. -/
theorem exactTreeNash_isMixedNash (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    M.toCostGame.IsMixedNash (M.exactTreeNash hT r) := by
  have hup_eq : ∀ i : ι, (fun c : UpstreamNeighbors hT r i => exactTreeNashProb M hT r c.val) =
      (exactTreeNashNode M hT r i).upstream := fun i => by
    funext ⟨c, hc_ne, hc_par⟩
    subst hc_par
    rw [exactTreeNashProb, exactTreeNashNode_ne M hT r hc_ne]
    rfl
  have hinv : ∀ i : ι,
      (∀ c : UpstreamNeighbors hT r i,
        ∃ R ∈ exactTreeNashTable M hT r c.val,
          R.mem (exactTreeNashNode M hT r i).prob ((exactTreeNashNode M hT r i).upstream c)) ∧
      M.IsBestResponse i (M.exactTreeNash hT r i)
        (fun j : M.graph.neighborSet i => M.exactTreeNash hT r j.val) := by
    intro i
    let depth (z : ι) := (hT.pathTo r z).length
    induction i using (_root_.measure depth).wf.induction with
    | h i ih =>
      rcases eq_or_ne i r with rfl | hir
      · have hnode := exactTreeNashNode_root M hT i
        have hnbr : (fun j : M.graph.neighborSet i => M.exactTreeNash hT i j.val) =
            assembleRootNeighbors (S := fun _ => Bool) hT i
              (fun c => boolMixed ((exactRootChoice M hT i).upstream c)) := by
          rw [← hnode, ← hup_eq i]
          exact (assembleRootNeighbors_restrict (S := fun _ => Bool) hT i
            (M.exactTreeNash hT i)).symm
        rw [hnbr, exactTreeNash, exactTreeNashProb, hnode]
        exact exactRootChoice_spec M hT i
      · have hlt : depth (hT.parent r i) < depth i := by
          have hstep := hT.length_pathTo_parent r hir
          dsimp only [depth]
          omega
        have hpar := (ih (hT.parent r i) hlt).1 ⟨i, hir, rfl⟩
        have hnode := exactTreeNashNode_ne M hT r hir
        have hnbr : (fun j : M.graph.neighborSet i => M.exactTreeNash hT r j.val) =
            assembleNeighbors (S := fun _ => Bool) hT r hir
              (boolMixed (exactTreeNashNode M hT r (hT.parent r i)).prob)
              (fun c => boolMixed ((exactTreeNashNode M hT r i).upstream c)) := by
          rw [← hup_eq i]
          exact (assembleNeighbors_restrict (S := fun _ => Bool) hT r hir
            (M.exactTreeNash hT r)).symm
        rw [hnbr, exactTreeNash, exactTreeNashProb, hnode]
        exact exactChildChoice_spec M hT r hir hpar
  exact M.isMixedNash_toCostGame_iff_local.mpr fun i => (hinv i).2

/-! ### Exact rationality over rational payoff matrices -/

/-- Predicate expressing that a real number is rational (`∈ Set.range ((↑) : ℚ → ℝ)`). -/
private abbrev IsRat (x : ℝ) : Prop := x ∈ Set.range ((↑) : ℚ → ℝ)

private theorem isRat_zero : IsRat 0 := ⟨0, Rat.cast_zero⟩
private theorem isRat_one : IsRat 1 := ⟨1, Rat.cast_one⟩
private theorem isRat_neg {x : ℝ} (hx : IsRat x) : IsRat (-x) :=
  let ⟨q, hq⟩ := hx; ⟨-q, by rw [Rat.cast_neg, hq]⟩
private theorem isRat_add {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x + y) :=
  let ⟨p, hp⟩ := hx; let ⟨q, hq⟩ := hy; ⟨p + q, by rw [Rat.cast_add, hp, hq]⟩
private theorem isRat_sub {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x - y) :=
  let ⟨p, hp⟩ := hx; let ⟨q, hq⟩ := hy; ⟨p - q, by rw [Rat.cast_sub, hp, hq]⟩
private theorem isRat_mul {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x * y) :=
  let ⟨p, hp⟩ := hx; let ⟨q, hq⟩ := hy; ⟨p * q, by rw [Rat.cast_mul, hp, hq]⟩
private theorem isRat_div {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x / y) :=
  let ⟨p, hp⟩ := hx; let ⟨q, hq⟩ := hy; ⟨p / q, by rw [Rat.cast_div, hp, hq]⟩

private theorem isRat_sum {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ a ∈ s, IsRat (f a)) :
    IsRat (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isRat_zero
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact isRat_add (hf a (Finset.mem_insert_self a t))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem isRat_prod {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ a ∈ s, IsRat (f a)) :
    IsRat (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isRat_one
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact isRat_mul (hf a (Finset.mem_insert_self a t))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem isRat_max {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem isRat_min {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (min x y) := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem isRat_inter {I J K : UnitClosedInterval}
    (hI : IsRat I.lo ∧ IsRat I.hi) (hJ : IsRat J.lo ∧ IsRat J.hi) (hK : K ∈ I.inter J) :
    IsRat K.lo ∧ IsRat K.hi := by
  classical
  unfold UnitClosedInterval.inter at hK
  split_ifs at hK with h
  · simp only [Option.mem_def, Option.some.injEq] at hK
    subst hK
    exact ⟨isRat_max hI.1 hJ.1, isRat_min hI.2 hJ.2⟩
  · simp at hK

private theorem isRat_interList {L : List UnitClosedInterval} {K : UnitClosedInterval}
    (hL : ∀ I ∈ L, IsRat I.lo ∧ IsRat I.hi) (hK : K ∈ UnitClosedInterval.interList L) :
    IsRat K.lo ∧ IsRat K.hi := by
  induction L generalizing K with
  | nil =>
    simp only [UnitClosedInterval.interList, Option.mem_def, Option.some.injEq] at hK
    subst hK
    exact ⟨isRat_zero, isRat_one⟩
  | cons I rest ih =>
    simp only [UnitClosedInterval.interList, Option.mem_bind_iff] at hK
    obtain ⟨J, hJ, hIJ⟩ := hK
    exact isRat_inter (hL I (List.mem_cons_self ..))
      (ih (fun X hX => hL X (List.mem_cons_of_mem I hX)) hJ) hIJ

private theorem isRat_affineUnionNonneg {E : Type*} [Fintype E] {a b : E → ℝ}
    (ha : ∀ e, IsRat (a e)) (hb : ∀ e, IsRat (b e)) {I : UnitClosedInterval}
    (hI : I ∈ affineUnionNonneg a b) : IsRat I.lo ∧ IsRat I.hi := by
  classical
  unfold affineUnionNonneg at hI
  rw [List.mem_append] at hI
  rcases hI with hL | hR
  · split_ifs at hL with hne
    · simp only [List.mem_singleton] at hL; subst hL
      obtain ⟨e, _, heq⟩ := Finset.exists_mem_eq_sup' hne
        (fun e => affineRightEnd (a e) (b e))
      refine ⟨isRat_zero, ?_⟩
      change IsRat ((Finset.univ.filter fun e => 0 ≤ a e).sup' hne
        fun e => affineRightEnd (a e) (b e))
      rw [heq]; unfold affineRightEnd
      split_ifs
      · exact isRat_one
      · exact isRat_div (ha e) (isRat_sub (ha e) (hb e))
    · simp at hL
  · split_ifs at hR with hne
    · simp only [List.mem_singleton] at hR; subst hR
      obtain ⟨e, _, heq⟩ := Finset.exists_mem_eq_inf' hne
        (fun e => affineLeftEnd (a e) (b e))
      refine ⟨?_, isRat_one⟩
      change IsRat ((Finset.univ.filter fun e => 0 ≤ b e).inf' hne
        fun e => affineLeftEnd (a e) (b e))
      rw [heq]; unfold affineLeftEnd
      split_ifs
      · exact isRat_zero
      · exact isRat_div (isRat_neg (ha e)) (isRat_sub (hb e) (ha e))
    · simp at hR

private theorem isRat_binaryPayoffDiff {M : GraphicalGame ι (fun _ => Bool)}
    (hrat : ∀ i u, IsRat (M.localPayoff i u)) (v : ι) {q : M.graph.neighborSet v → ℝ}
    (hq : ∀ j, IsRat (q j)) : IsRat (M.binaryPayoffDiff v q) := by
  classical
  have hdev (a : Bool) : IsRat (M.localDeviationPayoff v a (fun j => boolMixed (q j))) := by
    rw [M.localDeviationPayoff_def]
    refine isRat_sum Finset.univ fun u _ => isRat_mul ?_ ?_
    · refine isRat_prod Finset.univ fun j _ => ?_
      cases u j
      · exact hq j
      · exact isRat_sub isRat_one (hq j)
    · rw [M.localNeighborPayoff_def]
      exact hrat v _
  exact isRat_sub (hdev false) (hdev true)

private theorem isRat_exactTreeNashTable {M : GraphicalGame ι (fun _ => Bool)}
    (hrat : ∀ i u, IsRat (M.localPayoff i u)) (hT : M.graph.IsTree) (r v : ι)
    {R : UnitClosedRect} (hR : R ∈ exactTreeNashTable M hT r v) :
    (IsRat R.wInt.lo ∧ IsRat R.wInt.hi) ∧ (IsRat R.vInt.lo ∧ IsRat R.vInt.hi) := by
  let rank (z : ι) := Fintype.card ι - (hT.pathTo r z).length
  induction v using (_root_.measure rank).wf.induction generalizing R with
  | h v ih =>
    rcases eq_or_ne v r with rfl | hv
    · rw [exactTreeNashTable] at hR; simp at hR
    · rw [exactTreeNashTable] at hR
      simp only [hv, ↓reduceDIte, List.mem_flatMap] at hR
      obtain ⟨τ, hτ, hRτ⟩ := hR
      have hτ_rat : ∀ c : UpstreamNeighbors hT r v,
          (IsRat (τ c).wInt.lo ∧ IsRat (τ c).wInt.hi) ∧
            (IsRat (τ c).vInt.lo ∧ IsRat (τ c).vInt.hi) := fun c =>
        ih c.val c.card_sub_length_pathTo_lt ((mem_fintypePiList_iff _ _).mp hτ c)
      classical
      unfold stepRectsForTuple at hRτ
      dsimp only at hRτ
      cases hIv : UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
      | none => simp [hIv] at hRτ
      | some Iv =>
        simp only [hIv] at hRτ
        have hIv_rat : IsRat Iv.lo ∧ IsRat Iv.hi :=
          isRat_interList (fun I hI => by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hI
            exact (hτ_rat c).1) (Option.mem_def.mpr hIv)
        have hcorner_rat : ∀ (w : ℝ) (hw : IsRat w) (e : UpstreamNeighbors hT r v → Bool),
            IsRat (M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv w
              (boxCorner (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) e))) := by
          intro w hw e
          refine isRat_binaryPayoffDiff hrat v fun j => ?_
          unfold assembleScalarNeighbors
          split_ifs
          · exact hw
          · unfold boxCorner
            split_ifs
            · exact (hτ_rat _).2.2
            · exact (hτ_rat _).2.1
        have ha_rat := hcorner_rat 0 isRat_zero
        have hb_rat := hcorner_rat 1 isRat_one
        rw [List.mem_append, List.mem_append] at hRτ
        rcases hRτ with (hR1 | hR0) | hRmid
        · split_ifs at hR1
          · obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hR1
            exact ⟨isRat_affineUnionNonneg ha_rat hb_rat hW, isRat_one, isRat_one⟩
          · simp at hR1
        · split_ifs at hR0
          · obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hR0
            exact ⟨isRat_affineUnionNonneg (fun e => isRat_neg (ha_rat e))
              (fun e => isRat_neg (hb_rat e)) hW, isRat_zero, isRat_zero⟩
          · simp at hR0
        · obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hRmid
          simp only [UnitClosedInterval.interUnions, List.mem_flatMap, List.mem_filterMap] at hW
          obtain ⟨I₁, hI₁, I₂, hI₂, hWint⟩ := hW
          exact ⟨isRat_inter
            (isRat_affineUnionNonneg (fun e => isRat_neg (ha_rat e))
              (fun e => isRat_neg (hb_rat e)) hI₁)
            (isRat_affineUnionNonneg ha_rat hb_rat hI₂) hWint, hIv_rat⟩

private theorem isRat_edgeWalkZeroAux {α : Type*} [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg_rat : ∀ q, (∀ j, IsRat (q j)) → IsRat (g q)) :
    ∀ (coords : List α) {cur target : α → ℝ},
      (∀ j, IsRat (cur j)) → (∀ j, IsRat (target j)) →
      ∀ j, IsRat (edgeWalkZeroAux g coords cur target j)
  | [], _, _, hcur, _, j => hcur j
  | i :: rest, cur, target, hcur, htgt, j => by
    classical
    unfold edgeWalkZeroAux
    dsimp only
    have hnxt_rat : ∀ k, IsRat (update cur i (target i) k) := fun k => by
      rcases eq_or_ne k i with rfl | hki
      · simpa using htgt k
      · simpa [update_of_ne hki] using hcur k
    split_ifs
    · exact hcur j
    · have ht_rat : IsRat (-g cur / (g (update cur i (target i)) - g cur)) :=
        isRat_div (isRat_neg (hg_rat cur hcur))
          (isRat_sub (hg_rat _ hnxt_rat) (hg_rat cur hcur))
      rcases eq_or_ne j i with rfl | hji
      · simpa only [update_self] using isRat_add
          (isRat_mul (isRat_sub isRat_one ht_rat) (hcur j)) (isRat_mul ht_rat (htgt j))
      · simpa only [update_of_ne hji] using hcur j
    · exact isRat_edgeWalkZeroAux hg_rat rest hnxt_rat htgt j

private theorem isRat_extractBoxWitness {α : Type*} [Fintype α] [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg_rat : ∀ q, (∀ j, IsRat (q j)) → IsRat (g q)) {lo hi : α → ℝ}
    (hlo : ∀ j, IsRat (lo j)) (hhi : ∀ j, IsRat (hi j)) (pv : ℝ) (j : α) :
    IsRat (extractBoxWitness g lo hi pv j) := by
  classical
  have hcorner : ∀ e k, IsRat (boxCorner lo hi e k) := fun e k => by
    unfold boxCorner; split_ifs
    · exact hhi k
    · exact hlo k
  unfold extractBoxWitness
  split_ifs
  · cases Finset.univ.toList.find? fun e => decide (0 ≤ g (boxCorner lo hi e)) with
    | none => exact hlo j
    | some e => exact hcorner e j
  · cases Finset.univ.toList.find? fun e => decide (g (boxCorner lo hi e) ≤ 0) with
    | none => exact hlo j
    | some e => exact hcorner e j
  · cases Finset.univ.toList.find? fun e => decide (g (boxCorner lo hi e) ≤ 0) with
    | none => exact hlo j
    | some e₁ =>
      cases Finset.univ.toList.find? fun e => decide (0 ≤ g (boxCorner lo hi e)) with
      | none => exact hlo j
      | some e₂ => exact isRat_edgeWalkZeroAux hg_rat _ (hcorner e₁) (hcorner e₂) j

private theorem isRat_exactTreeNashRootTable {M : GraphicalGame ι (fun _ => Bool)}
    (hrat : ∀ i u, IsRat (M.localPayoff i u)) (hT : M.graph.IsTree) (r : ι)
    {I : UnitClosedInterval} (hI : I ∈ exactTreeNashRootTable M hT r) :
    IsRat I.lo ∧ IsRat I.hi := by
  rw [exactTreeNashRootTable, List.mem_flatMap] at hI
  obtain ⟨τ, hτ, hIτ⟩ := hI
  classical
  unfold rootIntervalsForTuple at hIτ
  dsimp only at hIτ
  cases hIr : UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => simp [hIr] at hIτ
  | some Ir =>
    simp only [hIr, List.mem_append] at hIτ
    rcases hIτ with (h1 | h0) | hmid
    · split_ifs at h1
      · simp only [List.mem_singleton] at h1; subst h1
        exact ⟨isRat_one, isRat_one⟩
      · simp at h1
    · split_ifs at h0
      · simp only [List.mem_singleton] at h0; subst h0
        exact ⟨isRat_zero, isRat_zero⟩
      · simp at h0
    · split_ifs at hmid
      · simp only [List.mem_singleton] at hmid; subst hmid
        exact isRat_interList (fun J hJ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hJ
          exact (isRat_exactTreeNashTable hrat hT r c.val
            ((mem_fintypePiList_iff _ _).mp hτ c)).1) (Option.mem_def.mpr hIr)
      · simp at hmid

private theorem isRat_pickUpstreamWitness {α : Type*} [Fintype α] [DecidableEq α]
    {tuples : List (α → UnitClosedRect)} {pred : (α → UnitClosedRect) → Prop}
    {g : (α → ℝ) → ℝ} (hg_rat : ∀ q, (∀ j, IsRat (q j)) → IsRat (g q))
    (htuples : ∀ τ ∈ tuples, ∀ c, IsRat (τ c).vInt.lo ∧ IsRat (τ c).vInt.hi)
    (pv : ℝ) (c : α) : IsRat (pickUpstreamWitness tuples pred g pv c) := by
  classical
  unfold pickUpstreamWitness
  cases hfind : tuples.find? fun τ => decide (pred τ) with
  | none => exact isRat_zero
  | some τ =>
    have hτ := htuples τ (List.mem_of_find?_eq_some hfind)
    exact isRat_extractBoxWitness hg_rat (fun d => (hτ d).1) (fun d => (hτ d).2) pv c

/-- **Rationality of `exactTreeNashTable` over rational payoffs**: if every local payoff of a
finite binary tree graphical game `M` is rational, then every rectangle endpoint appearing in
`exactTreeNashTable M hT r v` is rational. -/
theorem exactTreeNashTable_rational (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r v : ι) (hrat : ∀ i u, M.localPayoff i u ∈ Set.range ((↑) : ℚ → ℝ))
    {R : UnitClosedRect} (hR : R ∈ exactTreeNashTable M hT r v) :
    (R.wInt.lo ∈ Set.range ((↑) : ℚ → ℝ) ∧ R.wInt.hi ∈ Set.range ((↑) : ℚ → ℝ)) ∧
      (R.vInt.lo ∈ Set.range ((↑) : ℚ → ℝ) ∧ R.vInt.hi ∈ Set.range ((↑) : ℚ → ℝ)) :=
  isRat_exactTreeNashTable hrat hT r v hR

/-- **Rationality of `exactTreeNashRootTable` over rational payoffs**: if every local payoff of a
finite binary tree graphical game `M` is rational, then both endpoints of every interval in
`exactTreeNashRootTable M hT r` are rational. -/
theorem exactTreeNashRootTable_rational (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι)
    (hrat : ∀ i u, M.localPayoff i u ∈ Set.range ((↑) : ℚ → ℝ))
    {I : UnitClosedInterval} (hI : I ∈ exactTreeNashRootTable M hT r) :
    I.lo ∈ Set.range ((↑) : ℚ → ℝ) ∧ I.hi ∈ Set.range ((↑) : ℚ → ℝ) :=
  isRat_exactTreeNashRootTable hrat hT r hI

/-- **Rationality of `ExactTreeNash` over rational payoffs**: if every local payoff of a finite
binary tree graphical game `M` is rational, then every strategy coordinate of `M.exactTreeNash`
is rational (yielding a rational exact mixed Nash equilibrium). -/
theorem exactTreeNash_rational (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree) (r : ι)
    (hrat : ∀ i u, M.localPayoff i u ∈ Set.range ((↑) : ℚ → ℝ)) (i : ι) (b : Bool) :
    M.exactTreeNash hT r i b ∈ Set.range ((↑) : ℚ → ℝ) := by
  have htuples_rat : ∀ (v : ι) (τ : UpstreamNeighbors hT r v → UnitClosedRect),
      τ ∈ (fintypePiList fun c : UpstreamNeighbors hT r v => exactTreeNashTable M hT r c.val) →
      ∀ c, IsRat (τ c).vInt.lo ∧ IsRat (τ c).vInt.hi := fun v τ hτ c =>
    (isRat_exactTreeNashTable hrat hT r c.val ((mem_fintypePiList_iff _ _).mp hτ c)).2
  have hnode_rat : ∀ k : ι,
      IsRat (exactTreeNashNode M hT r k).prob ∧
        ∀ c : UpstreamNeighbors hT r k, IsRat ((exactTreeNashNode M hT r k).upstream c) := by
    intro k
    let depth (z : ι) := (hT.pathTo r z).length
    induction k using (_root_.measure depth).wf.induction with
    | h k ih =>
      rcases eq_or_ne k r with rfl | hkr
      · rw [exactTreeNashNode_root]
        refine ⟨?_, fun c => isRat_pickUpstreamWitness
          (fun q hq => isRat_binaryPayoffDiff hrat k fun j => hq _) (htuples_rat k) _ c⟩
        cases htab : exactTreeNashRootTable M hT k with
        | nil =>
          simp only [exactRootChoice, htab]
          exact isRat_zero
        | cons I _ =>
          simp only [exactRootChoice, htab]
          exact (isRat_exactTreeNashRootTable hrat hT k (htab ▸ List.mem_cons_self ..)).1
      · have hlt : depth (hT.parent r k) < depth k := by
          have hstep := hT.length_pathTo_parent r hkr
          dsimp only [depth]
          omega
        have hpar_rat := ih (hT.parent r k) hlt
        rw [exactTreeNashNode_ne M hT r hkr]
        refine ⟨hpar_rat.2 ⟨k, hkr, rfl⟩, fun c => isRat_pickUpstreamWitness
          (fun q hq => isRat_binaryPayoffDiff hrat k fun j => by
            unfold assembleScalarNeighbors
            split_ifs
            exacts [hpar_rat.1, hq _])
          (htuples_rat k) _ c⟩
  cases b
  · exact (hnode_rat i).1
  · exact isRat_sub isRat_one (hnode_rat i).1

end ExactTreeNash

end GraphicalGame

end Cslib.GameTheory
