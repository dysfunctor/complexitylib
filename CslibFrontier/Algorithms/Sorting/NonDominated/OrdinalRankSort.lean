/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Sorting.NonDominated.Basic
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.Fin.Fold
import CslibFrontier.Foundations.Data.Finset.CardFilter
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Ordinal-Rank Non-Dominated Sorting: Functional Specifications and Loop-Iteration Bounds

Building on `CslibFrontier/Algorithms/Sorting/NonDominated/Basic.lean`, this module formalizes
functional specifications, exact correctness proofs, and combinatorial inner-loop iteration counts
for the two rank-based multi-objective non-dominated sorting algorithms of Burlacu
([Burlacu2022], arXiv:2203.13654v2, 28 Mar 2022), operating on the ordinal rank matrix
`Cslib.Algorithms.Sorting.NonDominated.ordRankMatrix` of a pre-sorted dominance-preserving
coordinate-sorting permutation family (in the multi-objective non-dominated sorting setting of
[DebPratapAgarwalMeyarivan2002], [Jensen2003], and [KungLuccioPreparata1975]):

1. **Ordinal-rank non-dominated sorting** (`rankOrdinal`, and duplicate-safe `rankOrdinalDupSafe`,
   specifying Algorithm 1 `RankOrdinal` of [Burlacu2022], §3.1, p. 5, lines 5–11, and the duplicate
   equality guard of §3.1.1, p. 4): sweeps along the first sorted coordinate `P 0`, selects for each
   pivot `i` the objective `k = argmaxOrdRank hM P i` maximizing its ordinal rank (minimizing the
   candidate successor set, Eq. (5), p. 3), and folds explicitly over the candidate successor list
   `rankOrdSuccessors hM P t` in column `P k`, incrementing `rank j` for same-rank dominated
   successors (Eqs. (11)–(12), p. 4).
2. **Intersection-based non-dominated sorting** (`rankIntersect`, specifying Algorithm 2
   `RankIntersect` of [Burlacu2022], §3.2, pp. 8–9, Eq. (20) and lines 12–25): sweeps along the
   last sorted coordinate `P (M - 1)` and updates explicit rank level sets `rankSet` by intersecting
   prefix and final-objective ordinal dominance sets with the pivot's current level set.

**Scope and cost-model clarification:** `rankOrdinal`, `rankOrdinalDupSafe`, and `rankIntersect`
are functional specifications over a pre-sorted permutation matrix `P`, not Word-RAM or multi-tape
Turing-machine implementations. Likewise, `rankOrdInnerIters` and `rankOrdTotalIters` count only
the combinatorial inner-loop candidate-successor iterations `(rankOrdSuccessors hM P t).length`
(and `rankOrdTotalUpdates` counts cumulative rank increments); they are **not** machine
running-time bounds in the sense of `policy/statements.md#running-time-claims`, because they omit
the `O(M)` coordinatewise dominance check per inner iteration, the `O(M)` `argmaxOrdRank` scan per
outer step, and the `O(M N log N)` stable-sorting preprocessing that constructs `P`. These theorems
therefore serve as functional-correctness and loop-iteration steps rather than a registered
machine-complexity formalization of the `O(M N^2)` / `O(M N log N)` runtime claims of
[Burlacu2022], §3.1.3 and §3.2.1.

Both functional specifications are proved equal to `paretoRank` over any partial order via a shared
prefix-maximum topological dynamic-programming invariant, together with exact rank-increment
accounting and tight inner-loop candidate-successor iteration bounds.

## Main definitions

* `Cslib.Algorithms.Sorting.NonDominated.kDomSet`,
  `Cslib.Algorithms.Sorting.NonDominated.domSetIntersect`: per-objective and intersected same-rank
  ordinal dominance sets ([Burlacu2022], §3, Eqs. (6)–(7), p. 3; §3.2, Eq. (20), p. 8).
* `Cslib.Algorithms.Sorting.NonDominated.argmaxOrdRank`: objective coordinate maximizing a
  solution's ordinal rank ([Burlacu2022], §3.1, Algorithm 1, line 6, p. 5).
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdSuccessors`: ordered list of candidate successor
  indices visited by the inner loop of `rankOrdinal` at outer step `t` ([Burlacu2022], §3.1,
  Algorithm 1, lines 6–9, p. 5).
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdinal`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdinalDupSafe`: functional specifications of
  ordinal-rank non-dominated sorting for distinct populations and general populations with duplicate
  objective vectors.
* `Cslib.Algorithms.Sorting.NonDominated.rankSet`,
  `Cslib.Algorithms.Sorting.NonDominated.rankIntDomSet`,
  `Cslib.Algorithms.Sorting.NonDominated.rankIntStep`,
  `Cslib.Algorithms.Sorting.NonDominated.rankIntersect`: level-set representation and
  level-set intersection non-dominated sorting specification.
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdInnerIters`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalIters`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalUpdates`: per-pivot and total inner-loop
  candidate-successor iteration counts (equal to `(rankOrdSuccessors hM P t).length` and its sum)
  and cumulative rank-increment count of `rankOrdinal`.

## Main results

* `Cslib.Algorithms.Sorting.NonDominated.mem_domSetIntersect_iff`: for injective populations, the
  intersected ordinal dominance set equals the exact same-rank Pareto dominance set.
* `Cslib.Algorithms.Sorting.NonDominated.le_ordRankMatrix_argmaxOrdRank`,
  `Cslib.Algorithms.Sorting.NonDominated.argmaxOrdRank_minimizes_successors`: choosing
  `argmaxOrdRank hM P i` maximizes ordinal rank and minimizes the cardinality of the candidate
  successor set.
* `Cslib.Algorithms.Sorting.NonDominated.mem_rankOrdSuccessors_iff`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdSuccessors_nodup`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdInnerIters_eq`: characterization of the explicit
  inner-loop successor list and its exact length
  `N - 1 - (ordRankMatrix P (argmaxOrdRank hM P i) i)`.
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdinal_eq_paretoRank`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdinalDupSafe_eq_paretoRank`: functional correctness
  of `rankOrdinal` and `rankOrdinalDupSafe` (injective and general populations).
* `Cslib.Algorithms.Sorting.NonDominated.rankSet_after_rankIntStep`,
  `Cslib.Algorithms.Sorting.NonDominated.rankIntersect_eq_paretoRank`: level-set transition and
  functional correctness of `rankIntersect`.
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalUpdates_eq_sum_paretoRank`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalUpdates_le_rankOrdTotalIters`: the cumulative
  number of rank increments equals `∑ j, paretoRank S j` and never exceeds `rankOrdTotalIters`.
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalIters_le`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalIters_eq_of_all_eq`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalIters_le_of_revPerm`: tight combinatorial
  inner-loop iteration bounds `N * (N - 1) / 2` (attained on identical permutations; [Burlacu2022],
  §3.1.3, Eqs. (16)–(18), pp. 5–6, where Eq. (18) sums `1..N` rather than the `N - 1, …, 0` counts
  of Eq. (17)) and `N ^ 2 / 4` when two objective permutations are reverses of one another
  ([Burlacu2022], §3.1.3, Eqs. (13)–(15), p. 5).

## References

* [B. Burlacu, *Rank-based Non-dominated Sorting*, arXiv:2203.13654v2 (28 Mar 2022)][Burlacu2022]
* [K. Deb, A. Pratap, S. Agarwal, and T. Meyarivan, *A Fast and Elitist Multiobjective Genetic
  Algorithm: NSGA-II*][DebPratapAgarwalMeyarivan2002]
* [M. T. Jensen, *Reducing the Run-Time Complexity of Multiobjective EAs: The NSGA-II and Other
  Algorithms*][Jensen2003]
* [H. T. Kung, F. Luccio, and F. P. Preparata, *On Finding the Maxima of a Set of
  Vectors*][KungLuccioPreparata1975]
-/

public section

namespace Cslib.Algorithms.Sorting.NonDominated

open Cslib.ForMathlib.Fin (foldl_invariant)

/-! ### Ordinal dominance sets and optimal pivot-objective selection -/

/-- Objective-`k` dominance set at provisional `rank`: indices `j` sharing `rank i` with strictly
larger ordinal rank in objective `k`. -/
@[expose] def kDomSet {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N)) (rank : Fin N → ℕ)
    (k : Fin M) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => rank i = rank j ∧ ordRankMatrix P k i < ordRankMatrix P k j

/-- Intersection of per-objective dominance sets `kDomSet P rank k i` over all `k : Fin M`. -/
@[expose] def domSetIntersect {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun k => kDomSet P rank k i

/-- For injective populations, `domSetIntersect` is the exact same-rank Pareto dominance set. -/
theorem mem_domSetIntersect_iff {α : Type*} [LE α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (rank : Fin N → ℕ) (i j : Fin N) :
    j ∈ domSetIntersect hM P rank i ↔ rank i = rank j ∧ ParetoDom (S i) (S j) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  change j ∈ Finset.univ.inf' Finset.univ_nonempty (fun k => kDomSet P rank k i) ↔ _
  rw [Finset.mem_inf']
  simp only [kDomSet, Finset.mem_univ, Finset.mem_filter, true_and, forall_and, forall_const,
    ← paretoDom_iff_forall_ordRank_lt_of_injective hM S hS P hP i j]

/-- Objective coordinate `k : Fin M` maximizing `ordRankMatrix P k i`. -/
@[expose] def argmaxOrdRank {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (i : Fin N) : Fin M :=
  Fin.foldl M (fun best k =>
    if ordRankMatrix P best i < ordRankMatrix P k i then k else best) ⟨0, hM⟩

/-- `argmaxOrdRank hM P i` achieves the maximum ordinal rank of `i` across all objectives. -/
theorem le_ordRankMatrix_argmaxOrdRank {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (i : Fin N) (k : Fin M) :
    ordRankMatrix P k i ≤ ordRankMatrix P (argmaxOrdRank hM P i) i := by
  let step : Fin M → Fin M → Fin M := fun best l =>
    if ordRankMatrix P best i < ordRankMatrix P l i then l else best
  have hstep : ∀ a b : Fin M,
      ordRankMatrix P a i ≤ ordRankMatrix P (step a b) i ∧
      ordRankMatrix P b i ≤ ordRankMatrix P (step a b) i := fun a b => by
    dsimp only [step]
    split_ifs with h
    · exact ⟨h.le, le_rfl⟩
    · exact ⟨le_rfl, not_lt.mp h⟩
  have hinv : ∀ (m : ℕ) (hm : m ≤ M) (init : Fin M),
      let res := Fin.foldl m
        (fun best (j : Fin m) => step best ⟨j.val, j.isLt.trans_le hm⟩) init
      ordRankMatrix P init i ≤ ordRankMatrix P res i ∧
        ∀ l : Fin M, l.val < m → ordRankMatrix P l i ≤ ordRankMatrix P res i := by
    intro m
    induction m with
    | zero =>
      intro _ _
      simp only [Fin.foldl_zero]
      exact ⟨le_rfl, fun _ hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm init
      simp only [Fin.foldl_succ_last]
      obtain ⟨hinit, hl⟩ := ih (Nat.le_of_succ_le hm) init
      obtain ⟨hs1, hs2⟩ := hstep _ ⟨m, hm⟩
      refine ⟨hinit.trans hs1, fun l hlm => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlm) with heq | hlt
      · exact (Fin.ext heq : l = ⟨m, hm⟩) ▸ hs2
      · exact (hl l hlt).trans hs1
  exact (hinv M le_rfl ⟨0, hM⟩).2 k k.isLt

private theorem card_filter_ordRankMatrix_gt {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N))
    (k : Fin M) (i : Fin N) :
    (Finset.univ.filter fun j => ordRankMatrix P k i < ordRankMatrix P k j).card =
      N - 1 - (ordRankMatrix P k i).val := by
  set a : Fin N := ordRankMatrix P k i
  have h1 : (Finset.univ.filter fun j => a < ordRankMatrix P k j).card =
      (Finset.univ.filter fun x : Fin N => a < x).card :=
    Finset.card_bij (fun j _ => ordRankMatrix P k j)
      (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => (P k).symm.injective h)
      (fun x hx => ⟨P k x, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [ordRankMatrix, Equiv.symm_apply_apply] using
          (Finset.mem_filter.mp hx).2⟩, Equiv.symm_apply_apply (P k) x⟩)
  have h2 : (Finset.univ.filter fun x : Fin N => ¬ a < x).card = a.val + 1 := by
    rw [← Finset.card_range (a.val + 1)]
    refine Finset.card_bij (fun (x : Fin N) _ => x.val) ?_ (fun _ _ _ _ => Fin.ext) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hx)
    · intro r hr
      have hra : r ≤ a.val := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      refine ⟨⟨r, hra.trans_lt a.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_def]
      exact hra
  rw [h1, Finset.card_filter_eq_sub, Finset.card_univ, Fintype.card_fin, h2]
  omega

/-- Selecting `argmaxOrdRank hM P i` minimizes the cardinality of the candidate successor set
`{j | ordRankMatrix P k i < ordRankMatrix P k j}` across all objectives `k`. -/
theorem argmaxOrdRank_minimizes_successors {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (i : Fin N) (k : Fin M) :
    (Finset.univ.filter fun j =>
      ordRankMatrix P (argmaxOrdRank hM P i) i <
        ordRankMatrix P (argmaxOrdRank hM P i) j).card ≤
      (Finset.univ.filter fun j => ordRankMatrix P k i < ordRankMatrix P k j).card := by
  have h : (ordRankMatrix P k i).val ≤ (ordRankMatrix P (argmaxOrdRank hM P i) i).val :=
    le_ordRankMatrix_argmaxOrdRank hM P i k
  rw [card_filter_ordRankMatrix_gt, card_filter_ordRankMatrix_gt]
  exact Nat.sub_le_sub_left h (N - 1)

/-! ### Prefix-maximum topological dynamic-programming invariant -/

private noncomputable def PrefixMaxInv {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N)) (t : ℕ) (rank : Fin N → ℕ) : Prop :=
  open Classical in
  ∀ x : Fin N, rank x =
    (Finset.univ.filter fun s : Fin N => s.val < t ∧ ParetoDom (S (ord s)) (S x)).sup
      fun s => paretoRank S (ord s) + 1

private theorem prefixMaxInv_zero {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N)) :
    PrefixMaxInv S ord 0 (fun _ => 0) := fun _ => by simp

private theorem prefixMaxInv_le_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N)) {t : ℕ}
    {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord t rank) (x : Fin N) :
    rank x ≤ paretoRank S x := by
  classical
  rw [hinv x, paretoRank_eq_sup]
  refine Finset.sup_le fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  exact Finset.le_sup (f := fun j => paretoRank S j + 1) ((mem_predSet_iff S).mpr hs.2)

private theorem prefixMaxInv_finish {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N))
    {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord N rank) :
    rank = paretoRank S := by
  classical
  funext x
  refine le_antisymm (prefixMaxInv_le_paretoRank S ord hinv x) ?_
  rw [hinv x, paretoRank_eq_sup]
  refine Finset.sup_le fun j hj => ?_
  have hdom := (mem_predSet_iff S).mp hj
  have hs : ord.symm j ∈
      Finset.univ.filter fun s : Fin N => s.val < N ∧ ParetoDom (S (ord s)) (S x) := by
    simp [hdom]
  simpa only [Equiv.apply_symm_apply] using
    Finset.le_sup (f := fun s => paretoRank S (ord s) + 1) hs

private theorem prefixMaxInv_step_bounds {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N))
    (htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) → ord.symm a < ord.symm b)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord t.val rank) :
    rank (ord t) = paretoRank S (ord t) ∧
      ∀ j : Fin N, ParetoDom (S (ord t)) (S j) → rank (ord t) ≤ rank j := by
  classical
  have hmem_of : ∀ {u x : Fin N}, ParetoDom (S u) (S (ord t)) → ParetoDom (S u) (S x) →
      ord.symm u ∈
        Finset.univ.filter fun s : Fin N => s.val < t.val ∧ ParetoDom (S (ord s)) (S x) := by
    intro u x hut hux
    have hlt : (ord.symm u).val < t.val := by
      simpa only [Equiv.symm_apply_apply, Fin.lt_def] using htopo u (ord t) hut
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by rwa [ord.apply_symm_apply]⟩
  have hrank : rank (ord t) = paretoRank S (ord t) := by
    refine le_antisymm (prefixMaxInv_le_paretoRank S ord hinv (ord t)) ?_
    rw [hinv (ord t), paretoRank_eq_sup]
    refine Finset.sup_le fun j hj => ?_
    have hdom := (mem_predSet_iff S).mp hj
    simpa only [ord.apply_symm_apply] using
      Finset.le_sup (f := fun s => paretoRank S (ord s) + 1) (hmem_of hdom hdom)
  refine ⟨hrank, fun j hj => ?_⟩
  rw [hrank]
  cases h : paretoRank S (ord t) with
  | zero => exact Nat.zero_le _
  | succ r =>
    obtain ⟨u, hu_dom, hu_rank⟩ := exists_pred_of_paretoRank_succ S h
    rw [hinv j]
    simpa [ord.apply_symm_apply, hu_rank] using
      Finset.le_sup (f := fun s => paretoRank S (ord s) + 1)
        (hmem_of hu_dom (paretoDom_trans hu_dom hj))

open Classical in
private theorem prefixMaxInv_step_update {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N))
    (htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) → ord.symm a < ord.symm b)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord t.val rank) :
    PrefixMaxInv S ord (t.val + 1)
      fun j => if ParetoDom (S (ord t)) (S j) ∧ rank (ord t) = rank j
        then rank j + 1 else rank j := by
  intro x
  obtain ⟨hrank_t, hle⟩ := prefixMaxInv_step_bounds S ord htopo t hinv
  have hsplit : ∀ s : Fin N, s.val < t.val + 1 ↔ s = t ∨ s.val < t.val := fun s =>
    ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr fun he => Or.inl (Fin.ext he),
     fun h => h.elim (fun hs => hs ▸ Nat.lt_succ_self _) Nat.lt_succ_of_lt⟩
  by_cases hdom : ParetoDom (S (ord t)) (S x)
  · have hfilter :
        (Finset.univ.filter fun s : Fin N => s.val < t.val + 1 ∧ ParetoDom (S (ord s)) (S x)) =
          insert t (Finset.univ.filter fun s : Fin N =>
            s.val < t.val ∧ ParetoDom (S (ord s)) (S x)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hsplit s]
      exact ⟨fun ⟨hs, hd⟩ => hs.imp_right fun h => ⟨h, hd⟩,
        fun h => h.elim (fun hs => ⟨Or.inl hs, hs.symm ▸ hdom⟩) fun ⟨hl, hd⟩ => ⟨Or.inr hl, hd⟩⟩
    rw [hfilter, Finset.sup_insert, ← hinv x, ← hrank_t]
    simp only [hdom, true_and]
    split_ifs with heq
    · rw [heq, max_eq_left (Nat.le_succ _)]
    · rw [max_eq_right (Nat.succ_le_of_lt (lt_of_le_of_ne (hle x hdom) heq))]
  · have hfilter :
        (Finset.univ.filter fun s : Fin N => s.val < t.val + 1 ∧ ParetoDom (S (ord s)) (S x)) =
          Finset.univ.filter fun s : Fin N => s.val < t.val ∧ ParetoDom (S (ord s)) (S x) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsplit s]
      exact ⟨fun ⟨hs, hd⟩ => ⟨hs.resolve_left fun he => hdom (he ▸ hd), hd⟩,
        fun ⟨hl, hd⟩ => ⟨Or.inr hl, hd⟩⟩
    rw [hfilter, ← hinv x]
    simp [hdom]

/-! ### Ordinal-rank non-dominated sorting -/

/-- Ordered list of candidate successor indices visited by the inner loop of `rankOrdinal` at outer
step `t`: for pivot `i = P 0 t` and objective `k = argmaxOrdRank hM P i`, enumerates `P k r` over
all positions `r > ordRankMatrix P k i` in increasing order
([Burlacu2022], arXiv:2203.13654v2, §3.1, Algorithm 1, lines 6–9, p. 5).
When `ordRankMatrix P k i` is the last position `N - 1`, this list is empty
(lines 7–8 `continue`). -/
@[expose] def rankOrdSuccessors {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (t : Fin N) : List (Fin N) :=
  let i := P ⟨0, hM⟩ t
  let k := argmaxOrdRank hM P i
  let r₀ := ordRankMatrix P k i
  List.ofFn fun d : Fin (N - 1 - r₀.val) => P k ⟨r₀.val + 1 + d.val, by omega⟩

/-- The candidate successor list `rankOrdSuccessors hM P t` has no duplicate solution indices. -/
theorem rankOrdSuccessors_nodup {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (t : Fin N) : (rankOrdSuccessors hM P t).Nodup := by
  dsimp only [rankOrdSuccessors]
  refine List.nodup_ofFn.mpr fun a b h => Fin.ext ?_
  have hfin := (P (argmaxOrdRank hM P (P ⟨0, hM⟩ t))).injective h
  simp only [Fin.mk.injEq] at hfin
  omega

/-- Membership in `rankOrdSuccessors hM P t` is exact strict succession in the pivot objective
`argmaxOrdRank hM P (P 0 t)`. -/
theorem mem_rankOrdSuccessors_iff {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (t j : Fin N) :
    j ∈ rankOrdSuccessors hM P t ↔
      ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) (P ⟨0, hM⟩ t) <
        ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) j := by
  dsimp only [rankOrdSuccessors]
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨d, rfl⟩
    simp only [ordRankMatrix, Equiv.symm_apply_apply, Fin.lt_def]
    omega
  · intro hlt
    have hval_lt :
        (ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) (P ⟨0, hM⟩ t)).val <
          (ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) j).val := hlt
    have hltN : (ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) j).val < N :=
      (ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) j).isLt
    refine ⟨⟨(ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) j).val -
        (ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) (P ⟨0, hM⟩ t)).val - 1,
        by omega⟩, ?_⟩
    have hpos :
        (⟨(ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) (P ⟨0, hM⟩ t)).val + 1 +
            ((ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) j).val -
              (ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) (P ⟨0, hM⟩ t)).val - 1),
          by omega⟩ : Fin N) =
          ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) j := Fin.ext (by dsimp only; omega)
    rw [hpos, perm_apply_ordRankMatrix]

private theorem foldl_pointUpdateCount_of_nodup {N : ℕ} (i : Fin N) (cond : Fin N → Prop)
    [DecidablePred cond] (L : List (Fin N)) (hnodup : L.Nodup) (hi : i ∉ L)
    (rank : Fin N → ℕ) (acc : ℕ) :
    L.foldl (fun (st : (Fin N → ℕ) × ℕ) j =>
      if st.1 i = st.1 j ∧ cond j then
        (fun x => if x = j then st.1 j + 1 else st.1 x, st.2 + 1)
      else st) (rank, acc) =
    (fun x => if x ∈ L ∧ rank i = rank x ∧ cond x then rank x + 1 else rank x,
      acc + L.countP (fun x => decide (rank i = rank x ∧ cond x))) := by
  induction L generalizing rank acc with
  | nil => simp
  | cons j js ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hj_not_mem, hjs_nodup⟩ := hnodup
    rw [List.mem_cons, not_or] at hi
    obtain ⟨hij, hi_js⟩ := hi
    dsimp only [List.foldl_cons]
    by_cases hcond : rank i = rank j ∧ cond j
    · rw [ite_eq_left hcond]
      let rank' : Fin N → ℕ := fun x => if x = j then rank j + 1 else rank x
      have hri : rank' i = rank i := ite_eq_right hij
      have hrx : ∀ x ∈ js, rank' x = rank x := fun x hx =>
        ite_eq_right fun (hxj : x = j) => hj_not_mem (hxj ▸ hx)
      rw [ih hjs_nodup hi_js rank' (acc + 1)]
      refine Prod.ext (funext fun x => ?_) ?_
      · by_cases hxj : x = j
        · subst hxj
          simp only [hj_not_mem, false_and, ↓reduceIte, List.mem_cons, true_or, true_and, hcond,
            rank']
        · by_cases hxjs : x ∈ js
          · simp only [hxjs, List.mem_cons, or_true, true_and, hri, hrx x hxjs]
          · simp only [hxjs, false_and, ↓reduceIte, List.mem_cons, hxj, or_self, rank']
      · have hcount :
            js.countP (fun x => decide (rank' i = rank' x ∧ cond x)) =
              js.countP (fun x => decide (rank i = rank x ∧ cond x)) := by
          refine List.countP_congr fun x hx => ?_
          rw [hri, hrx x hx]
        rw [hcount, List.countP_cons, decide_eq_true hcond, ite_eq_left rfl]
        omega
    · rw [ite_eq_right hcond, ih hjs_nodup hi_js rank acc]
      refine Prod.ext (funext fun x => ?_) ?_
      · by_cases hxj : x = j
        · subst hxj
          simp only [hj_not_mem, false_and, ↓reduceIte, List.mem_cons, true_or, true_and, hcond]
        · simp only [List.mem_cons, hxj, false_or]
      · rw [List.countP_cons, decide_eq_false hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]

private theorem foldl_pointUpdate_of_nodup {N : ℕ} (i : Fin N) (cond : Fin N → Prop)
    [DecidablePred cond] (L : List (Fin N)) (hnodup : L.Nodup) (hi : i ∉ L)
    (rank : Fin N → ℕ) :
    L.foldl (fun r j =>
      if r i = r j ∧ cond j then (fun x => if x = j then r j + 1 else r x) else r) rank =
    fun x => if x ∈ L ∧ rank i = rank x ∧ cond x then rank x + 1 else rank x := by
  have hproj : ∀ (L : List (Fin N)) (rank : Fin N → ℕ) (acc : ℕ),
      (L.foldl (fun (st : (Fin N → ℕ) × ℕ) j =>
        if st.1 i = st.1 j ∧ cond j then
          (fun x => if x = j then st.1 j + 1 else st.1 x, st.2 + 1)
        else st) (rank, acc)).1 =
      L.foldl (fun r j =>
        if r i = r j ∧ cond j then (fun x => if x = j then r j + 1 else r x) else r) rank := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons j js ih =>
      intro rank acc
      dsimp only [List.foldl_cons]
      split_ifs <;> exact ih _ _
  rw [← hproj L rank 0, foldl_pointUpdateCount_of_nodup i cond L hnodup hi rank 0]

/-- Functional specification of ordinal-rank non-dominated sorting
([Burlacu2022], arXiv:2203.13654v2, §3.1, Algorithm 1 `RankOrdinal`, p. 5, lines 5–11): sweeps
pivots `i = P 0 t` along `P 0` and folds over the candidate successor list
`rankOrdSuccessors hM P t` in pivot objective `argmaxOrdRank hM P i`, incrementing `rank j` on
same-rank successors dominated in every coordinate of `ordRankMatrix P`.
Operates on a pre-sorted permutation matrix `P` and does not model machine running time. -/
@[expose] def rankOrdinal {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : Fin N → ℕ :=
  Fin.foldl N (fun rank t =>
    let i := P ⟨0, hM⟩ t
    (rankOrdSuccessors hM P t).foldl (fun r j =>
      if r i = r j ∧ (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j) then
        fun x => if x = j then r j + 1 else r x
      else r) rank) fun _ => 0

/-- Duplicate-safe functional specification of ordinal-rank non-dominated sorting
([Burlacu2022], arXiv:2203.13654v2, §3.1.1, p. 4, extending Algorithm 1 / Eqs. (11)–(12) with the
tie guard `S i ≠ S j`) over general populations.
Operates on a pre-sorted permutation matrix `P` and does not model machine running time. -/
@[expose] def rankOrdinalDupSafe {α : Type*} [DecidableEq α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N)) : Fin N → ℕ :=
  Fin.foldl N (fun rank t =>
    let i := P ⟨0, hM⟩ t
    (rankOrdSuccessors hM P t).foldl (fun r j =>
      if r i = r j ∧ (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j) ∧ S i ≠ S j then
        fun x => if x = j then r j + 1 else r x
      else r) rank) fun _ => 0

private def rankOrdStepAux {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Fin N → ℕ :=
  let i := P ⟨0, hM⟩ t
  (rankOrdSuccessors hM P t).foldl (fun r j =>
    if r i = r j ∧ (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j) then
      fun x => if x = j then r j + 1 else r x
    else r) rank

private theorem rankOrdStepAux_eq {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) :
    let i := P ⟨0, hM⟩ t
    rankOrdStepAux hM P rank t =
      fun j =>
        if rank i = rank j ∧ (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j) then
          rank j + 1
        else rank j := by
  dsimp only [rankOrdStepAux]
  have hi : P ⟨0, hM⟩ t ∉ rankOrdSuccessors hM P t := by
    rw [mem_rankOrdSuccessors_iff]
    exact lt_irrefl _
  rw [foldl_pointUpdate_of_nodup (P ⟨0, hM⟩ t)
    (fun j => ∀ l : Fin M, ordRankMatrix P l (P ⟨0, hM⟩ t) < ordRankMatrix P l j)
    (rankOrdSuccessors hM P t) (rankOrdSuccessors_nodup hM P t) hi rank]
  funext j
  refine if_congr ?_ rfl rfl
  rw [mem_rankOrdSuccessors_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.2 _, h⟩⟩

private theorem rankOrdStepAux_preserves_inv {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S (P ⟨0, hM⟩) t.val rank) :
    PrefixMaxInv S (P ⟨0, hM⟩) (t.val + 1) (rankOrdStepAux hM P rank t) := by
  classical
  have htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) →
      (P ⟨0, hM⟩).symm a < (P ⟨0, hM⟩).symm b := fun _ _ hab =>
    ordRankMatrix_lt_of_paretoDom S P hP hab ⟨0, hM⟩
  have heq : rankOrdStepAux hM P rank t =
      fun j => if ParetoDom (S (P ⟨0, hM⟩ t)) (S j) ∧ rank (P ⟨0, hM⟩ t) = rank j
        then rank j + 1 else rank j := by
    rw [rankOrdStepAux_eq]
    funext j
    exact if_congr
      (by
        rw [paretoDom_iff_forall_ordRank_lt_of_injective hM S hS P hP]
        exact and_comm)
      rfl rfl
  exact heq ▸ prefixMaxInv_step_update S (P ⟨0, hM⟩) htopo t hinv

/-- **Functional correctness of `rankOrdinal`:** for any injective population `S` over a partial
order and any valid permutation matrix `P`, `rankOrdinal hM P = paretoRank S`
([Burlacu2022], arXiv:2203.13654v2, §3.1, Algorithm 1, p. 5). -/
theorem rankOrdinal_eq_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankOrdinal hM P = paretoRank S :=
  prefixMaxInv_finish S (P ⟨0, hM⟩) <|
    foldl_invariant (PrefixMaxInv S (P ⟨0, hM⟩)) (rankOrdStepAux hM P) (fun _ => 0)
      (prefixMaxInv_zero S _) fun t _ => rankOrdStepAux_preserves_inv hM S hS P hP t

/-- **Functional correctness of `rankOrdinalDupSafe`:** computes `paretoRank S` for any population
`S` (including populations with duplicate objective vectors) and valid permutation matrix `P`
([Burlacu2022], arXiv:2203.13654v2, §3.1.1, p. 4). -/
theorem rankOrdinalDupSafe_eq_paretoRank {α : Type*} [PartialOrder α] [DecidableEq α] {N M : ℕ}
    (hM : 0 < M) (S : Fin N → Fin M → α)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankOrdinalDupSafe hM S P = paretoRank S := by
  classical
  have htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) →
      (P ⟨0, hM⟩).symm a < (P ⟨0, hM⟩).symm b := fun _ _ hab =>
    ordRankMatrix_lt_of_paretoDom S P hP hab ⟨0, hM⟩
  refine prefixMaxInv_finish S (P ⟨0, hM⟩) <|
    foldl_invariant (PrefixMaxInv S (P ⟨0, hM⟩)) _ (fun _ => 0)
      (prefixMaxInv_zero S _) fun t rank hinv => ?_
  have hi : P ⟨0, hM⟩ t ∉ rankOrdSuccessors hM P t := by
    rw [mem_rankOrdSuccessors_iff]
    exact lt_irrefl _
  have heq : (rankOrdSuccessors hM P t).foldl (fun r j =>
        if r (P ⟨0, hM⟩ t) = r j ∧
            (∀ l : Fin M, ordRankMatrix P l (P ⟨0, hM⟩ t) < ordRankMatrix P l j) ∧
            S (P ⟨0, hM⟩ t) ≠ S j then
          fun x => if x = j then r j + 1 else r x
        else r) rank =
      fun j => if ParetoDom (S (P ⟨0, hM⟩ t)) (S j) ∧ rank (P ⟨0, hM⟩ t) = rank j
        then rank j + 1 else rank j := by
    rw [foldl_pointUpdate_of_nodup (P ⟨0, hM⟩ t)
      (fun j => (∀ l : Fin M, ordRankMatrix P l (P ⟨0, hM⟩ t) < ordRankMatrix P l j) ∧
        S (P ⟨0, hM⟩ t) ≠ S j)
      (rankOrdSuccessors hM P t) (rankOrdSuccessors_nodup hM P t) hi rank]
    funext j
    refine if_congr ?_ rfl rfl
    rw [mem_rankOrdSuccessors_iff, paretoDom_iff_forall_ordRank_lt_and_ne S P hP]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.1.1 _, h.2, h.1⟩⟩
  exact heq ▸ prefixMaxInv_step_update S (P ⟨0, hM⟩) htopo t hinv

/-! ### Level-set intersection non-dominated sorting -/

/-- Level set of solution indices currently assigned rank `r`. -/
@[expose] def rankSet {N : ℕ} (rank : Fin N → ℕ) (r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j => rank j = r

/-- Same-rank dominance set computed at step `t` of `rankIntersect` along `P (M - 1)`, intersecting
the prefix-objective dominance set, final-objective dominance set, and pivot level set. -/
@[expose] def rankIntDomSet {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Finset (Fin N) :=
  let lastK : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  let i := P lastK t
  (Finset.univ.filter fun j =>
      ∀ k : Fin M, k.val + 1 < M → ordRankMatrix P k i < ordRankMatrix P k j) ∩
    Finset.univ.filter (fun j => ordRankMatrix P lastK i < ordRankMatrix P lastK j) ∩
    rankSet rank (rank i)

/-- One rank-update step of intersection-based non-dominated sorting along `P (M - 1)`. -/
@[expose] def rankIntStep {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Fin N → ℕ :=
  let v := rankIntDomSet hM P rank t
  fun j => if j ∈ v then rank j + 1 else rank j

/-- Functional specification of level-set intersection non-dominated sorting
([Burlacu2022], arXiv:2203.13654v2, §3.2, Algorithm 2 `RankIntersect`, p. 9, lines 12–25;
0-indexed ranks). Operates on a pre-sorted permutation matrix `P` and does not model bitset
word-level machine cost. -/
@[expose] def rankIntersect {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : Fin N → ℕ :=
  Fin.foldl N (rankIntStep hM P) fun _ => 0

private theorem mem_rankIntDomSet_iff {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (rank : Fin N → ℕ) (t j : Fin N) :
    let i := P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t
    j ∈ rankIntDomSet hM P rank t ↔
      (∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j) ∧ rank i = rank j := by
  simp only [rankIntDomSet, Finset.mem_inter, rankSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun k => ?_, h3.symm⟩,
    fun ⟨h, h3⟩ => ⟨⟨fun k _ => h k, h _⟩, h3.symm⟩⟩
  by_cases hk : k.val + 1 < M
  · exact h1 k hk
  · have hkeq : k = ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ := Fin.ext <| by
      dsimp only
      have := k.isLt
      omega
    exact hkeq ▸ h2

/-- `rankIntStep` removes `rankIntDomSet hM P rank t` from level set `r` and adjoins it to `r + 1`,
where `r = rank (P (M - 1) t)`. -/
theorem rankSet_after_rankIntStep {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (rank : Fin N → ℕ) (t : Fin N) :
    let r := rank (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t)
    let v := rankIntDomSet hM P rank t
    rankSet (rankIntStep hM P rank t) r = rankSet rank r \ v ∧
      rankSet (rankIntStep hM P rank t) (r + 1) = rankSet rank (r + 1) ∪ v := by
  refine ⟨Finset.ext fun j => ?_, Finset.ext fun j => ?_⟩
  · simp only [rankSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [rankIntStep]
    split_ifs with hj
    · have hji := ((mem_rankIntDomSet_iff hM P rank t j).mp hj).2
      exact ⟨fun h => by omega, fun h => (h.2 hj).elim⟩
    · exact ⟨fun h => ⟨h, hj⟩, fun h => h.1⟩
  · simp only [rankSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [rankIntStep]
    split_ifs with hj
    · have hji := ((mem_rankIntDomSet_iff hM P rank t j).mp hj).2
      exact ⟨fun _ => Or.inr hj, fun _ => by omega⟩
    · exact ⟨Or.inl, fun h => h.resolve_right hj⟩

private theorem rankIntStep_preserves_inv {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) (t : Fin N)
    {rank : Fin N → ℕ}
    (hinv : PrefixMaxInv S (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) t.val rank) :
    PrefixMaxInv S (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) (t.val + 1)
      (rankIntStep hM P rank t) := by
  classical
  let lastK : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  have htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) →
      (P lastK).symm a < (P lastK).symm b := fun _ _ hab =>
    ordRankMatrix_lt_of_paretoDom S P hP hab lastK
  have heq : rankIntStep hM P rank t =
      fun j => if ParetoDom (S (P lastK t)) (S j) ∧ rank (P lastK t) = rank j
        then rank j + 1 else rank j := funext fun j =>
    if_congr
      ((mem_rankIntDomSet_iff hM P rank t j).trans <|
        and_congr_left' (paretoDom_iff_forall_ordRank_lt_of_injective hM S hS P hP _ j).symm)
      rfl rfl
  exact heq ▸ prefixMaxInv_step_update S (P lastK) htopo t hinv

/-- **Functional correctness of `rankIntersect`:** for any injective population `S` over a partial
order and any valid permutation matrix `P`, `rankIntersect hM P = paretoRank S`
([Burlacu2022], arXiv:2203.13654v2, §3.2, Algorithm 2, p. 9). -/
theorem rankIntersect_eq_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankIntersect hM P = paretoRank S :=
  let lastK : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  prefixMaxInv_finish S (P lastK) <|
    foldl_invariant (PrefixMaxInv S (P lastK)) (rankIntStep hM P) (fun _ => 0)
      (prefixMaxInv_zero S _) fun t _ => rankIntStep_preserves_inv hM S hS P hP t

/-! ### Exact rank-increment accounting and inner-loop iteration bounds -/

/-- Number of inner-loop candidate-successor iterations executed by `rankOrdinal` at outer step `t`:
the length of `rankOrdSuccessors hM P t` ([Burlacu2022], arXiv:2203.13654v2, §3.1, Algorithm 1,
line 9, p. 5). This is a combinatorial loop-iteration count, not a machine running-time cost (it
omits the `O(M)` dominance check per inner iteration and `O(M)` `argmaxOrdRank` scan). -/
@[expose] def rankOrdInnerIters {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (t : Fin N) : ℕ :=
  (rankOrdSuccessors hM P t).length

/-- Closed-form expression for `rankOrdInnerIters`: the number of successors of `i = P 0 t` in
pivot objective `argmaxOrdRank hM P i` equals `N - 1 - (ordRankMatrix P (argmaxOrdRank hM P i) i)`
([Burlacu2022], arXiv:2203.13654v2, §3.1.3, pp. 5–6). -/
theorem rankOrdInnerIters_eq {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (t : Fin N) :
    rankOrdInnerIters hM P t =
      N - 1 - (ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) (P ⟨0, hM⟩ t)).val :=
  List.length_ofFn

/-- Total number of inner-loop candidate-successor iterations performed by `rankOrdinal`:
`∑ t, (rankOrdSuccessors hM P t).length` ([Burlacu2022], arXiv:2203.13654v2, §3.1.3, pp. 5–6).
This is a combinatorial loop-iteration count and **not** a Word-RAM or Turing-machine running-time
bound (it omits the `O(M)` per-iteration dominance check and `O(M N log N)` sorting
preprocessing). -/
@[expose] def rankOrdTotalIters {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : ℕ :=
  ∑ t : Fin N, rankOrdInnerIters hM P t

/-- Cumulative number of rank increments performed during the inner-loop fold of `rankOrdinal`
([Burlacu2022], arXiv:2203.13654v2, §3, p. 3). -/
@[expose] def rankOrdTotalUpdates {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : ℕ :=
  (Fin.foldl N (fun (st : (Fin N → ℕ) × ℕ) t =>
    let i := P ⟨0, hM⟩ t
    (rankOrdSuccessors hM P t).foldl (fun s j =>
      if s.1 i = s.1 j ∧ (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j) then
        (fun x => if x = j then s.1 j + 1 else s.1 x, s.2 + 1)
      else s) st) (fun _ => 0, 0)).2

private theorem countP_eq_card_filter_of_nodup {N : ℕ} (L : List (Fin N)) (hnodup : L.Nodup)
    (p : Fin N → Prop) [DecidablePred p] :
    L.countP (fun x => decide (p x)) = (Finset.univ.filter fun x => x ∈ L ∧ p x).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- **Exact rank-update accounting** ([Burlacu2022], arXiv:2203.13654v2, §3, p. 3): the cumulative
number of rank increments performed by `rankOrdinal` equals `∑ j, paretoRank S j`. -/
theorem rankOrdTotalUpdates_eq_sum_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankOrdTotalUpdates hM P = ∑ j : Fin N, paretoRank S j := by
  have hinv := foldl_invariant
    (fun k (st : (Fin N → ℕ) × ℕ) =>
      PrefixMaxInv S (P ⟨0, hM⟩) k st.1 ∧ st.2 = ∑ j : Fin N, st.1 j)
    (fun st t =>
      let i := P ⟨0, hM⟩ t
      (rankOrdSuccessors hM P t).foldl (fun s j =>
        if s.1 i = s.1 j ∧ (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j) then
          (fun x => if x = j then s.1 j + 1 else s.1 x, s.2 + 1)
        else s) st)
    (fun _ => 0, 0)
    ⟨prefixMaxInv_zero S _, by simp⟩
    fun t st h => by
      have hi : P ⟨0, hM⟩ t ∉ rankOrdSuccessors hM P t := by
        rw [mem_rankOrdSuccessors_iff]
        exact lt_irrefl _
      rw [foldl_pointUpdateCount_of_nodup (P ⟨0, hM⟩ t)
        (fun j => ∀ l : Fin M, ordRankMatrix P l (P ⟨0, hM⟩ t) < ordRankMatrix P l j)
        (rankOrdSuccessors hM P t) (rankOrdSuccessors_nodup hM P t) hi st.1 st.2]
      have hstep :
          (fun x =>
            if x ∈ rankOrdSuccessors hM P t ∧
                st.1 (P ⟨0, hM⟩ t) = st.1 x ∧
                (∀ l : Fin M, ordRankMatrix P l (P ⟨0, hM⟩ t) < ordRankMatrix P l x) then
              st.1 x + 1
            else st.1 x) = rankOrdStepAux hM P st.1 t := by
        rw [rankOrdStepAux_eq]
        funext x
        refine if_congr ?_ rfl rfl
        rw [mem_rankOrdSuccessors_iff]
        exact ⟨fun hx => hx.2, fun hx => ⟨hx.2 _, hx⟩⟩
      refine ⟨hstep ▸ rankOrdStepAux_preserves_inv hM S hS P hP t h.1, ?_⟩
      dsimp only
      rw [h.2, countP_eq_card_filter_of_nodup _ (rankOrdSuccessors_nodup hM P t),
        Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega
  exact hinv.2.trans (by rw [prefixMaxInv_finish S (P ⟨0, hM⟩) hinv.1])

/-- Every inner-loop iteration of `rankOrdinal` performs at most one rank increment, so
`rankOrdTotalUpdates hM P ≤ rankOrdTotalIters hM P`. -/
theorem rankOrdTotalUpdates_le_rankOrdTotalIters {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) :
    rankOrdTotalUpdates hM P ≤ rankOrdTotalIters hM P := by
  have hinv := foldl_invariant
    (fun k (st : (Fin N → ℕ) × ℕ) =>
      st.2 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), rankOrdInnerIters hM P t)
    (fun st t =>
      let i := P ⟨0, hM⟩ t
      (rankOrdSuccessors hM P t).foldl (fun s j =>
        if s.1 i = s.1 j ∧ (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j) then
          (fun x => if x = j then s.1 j + 1 else s.1 x, s.2 + 1)
        else s) st)
    (fun _ => 0, 0)
    (by simp)
    fun t st h => by
      have hi : P ⟨0, hM⟩ t ∉ rankOrdSuccessors hM P t := by
        rw [mem_rankOrdSuccessors_iff]
        exact lt_irrefl _
      rw [foldl_pointUpdateCount_of_nodup (P ⟨0, hM⟩ t)
        (fun j => ∀ l : Fin M, ordRankMatrix P l (P ⟨0, hM⟩ t) < ordRankMatrix P l j)
        (rankOrdSuccessors hM P t) (rankOrdSuccessors_nodup hM P t) hi st.1 st.2]
      dsimp only
      have hfilter :
          (Finset.univ.filter fun s : Fin N => s.val < t.val + 1) =
            insert t (Finset.univ.filter fun s : Fin N => s.val < t.val) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun hs => (Nat.lt_succ_iff_lt_or_eq.mp hs).elim Or.inr fun he => Or.inl (Fin.ext he),
          fun hs => hs.elim (fun he => he ▸ Nat.lt_succ_self _) Nat.lt_succ_of_lt⟩
      have ht_not_mem : t ∉ Finset.univ.filter fun s : Fin N => s.val < t.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
      rw [hfilter, Finset.sum_insert ht_not_mem]
      have hcount :
          (rankOrdSuccessors hM P t).countP
            (fun x => decide (st.1 (P ⟨0, hM⟩ t) = st.1 x ∧
              ∀ l : Fin M, ordRankMatrix P l (P ⟨0, hM⟩ t) < ordRankMatrix P l x)) ≤
            rankOrdInnerIters hM P t :=
        List.countP_le_length
      omega
  exact hinv.trans_eq (by simp only [rankOrdTotalIters, Fin.is_lt, Finset.filter_true])

private theorem sum_range_min_step2 (N : ℕ) :
    ∑ i ∈ Finset.range (N + 2), min i (N + 1 - i) =
      N + ∑ i ∈ Finset.range N, min i (N - 1 - i) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ',
    show min (N + 1) (N + 1 - (N + 1)) = 0 by omega,
    show min 0 (N + 1 - 0) = 0 by omega, add_zero, add_zero]
  have h : ∑ i ∈ Finset.range N, min (i + 1) (N + 1 - (i + 1)) =
      ∑ i ∈ Finset.range N, (min i (N - 1 - i) + 1) :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.mp hi
      omega
  rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    add_comm]

private theorem sum_range_min_le_sq_div_four (N : ℕ) :
    ∑ i ∈ Finset.range N, min i (N - 1 - i) ≤ N ^ 2 / 4 := by
  match N with
  | 0 | 1 => simp
  | N + 2 =>
    change ∑ i ∈ Finset.range (N + 2), min i (N + 1 - i) ≤ (N + 2) ^ 2 / 4
    rw [sum_range_min_step2]
    have ih := sum_range_min_le_sq_div_four N
    have hsq : (N + 2) ^ 2 = N ^ 2 + 4 * N + 4 := by ring
    omega

/-- **Multi-objective single-front inner-loop iteration bound** ([Burlacu2022], arXiv:2203.13654v2,
§3.1.3, Eqs. (13)–(15), p. 5): whenever two objective columns `k₀, k₁` are reverses of each other
(`P k₁ = Fin.revPerm.trans (P k₀)`, with arbitrary permutations in remaining objectives), the
combinatorial inner-loop iteration count `rankOrdTotalIters hM P` is at most `N ^ 2 / 4`.
This bounds only candidate-successor iterations, not machine running time. -/
theorem rankOrdTotalIters_le_of_revPerm {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) {k₀ k₁ : Fin M}
    (hrev : P k₁ = Fin.revPerm.trans (P k₀)) :
    rankOrdTotalIters hM P ≤ N ^ 2 / 4 := by
  refine le_trans ?_ (sum_range_min_le_sq_div_four N)
  rw [rankOrdTotalIters, ← Fin.sum_univ_eq_sum_range fun i => min i (N - 1 - i)]
  let e : Equiv.Perm (Fin N) := (P ⟨0, hM⟩).trans (P k₀).symm
  rw [← Equiv.sum_comp e fun r => min r.val (N - 1 - r.val)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [rankOrdInnerIters_eq]
  set i : Fin N := P ⟨0, hM⟩ t
  have he : e t = ordRankMatrix P k₀ i := rfl
  have hk0 : (ordRankMatrix P k₀ i).val ≤ (ordRankMatrix P (argmaxOrdRank hM P i) i).val :=
    le_ordRankMatrix_argmaxOrdRank hM P i k₀
  have hk1 :
      N - 1 - (ordRankMatrix P k₀ i).val ≤ (ordRankMatrix P (argmaxOrdRank hM P i) i).val := by
    have h := le_ordRankMatrix_argmaxOrdRank hM P i k₁
    have hr1 : (ordRankMatrix P k₁ i).val = N - 1 - (ordRankMatrix P k₀ i).val := by
      have hsym : ordRankMatrix P k₁ i = (ordRankMatrix P k₀ i).rev := by
        simp [ordRankMatrix, hrev, Fin.revPerm_symm]
      rw [hsym, Fin.val_rev]
      omega
    have hval : (ordRankMatrix P k₁ i).val ≤ (ordRankMatrix P (argmaxOrdRank hM P i) i).val := h
    omega
  rw [he]
  exact le_min (by omega) (by omega)

/-- **Worst-case inner-loop iteration upper bound** ([Burlacu2022], arXiv:2203.13654v2, §3.1.3,
Eqs. (16)–(18), pp. 5–6): `rankOrdTotalIters hM P ≤ N * (N - 1) / 2` for every permutation matrix
`P` (exact 0-indexed sum of the `N - 1, …, 0` per-pivot counts in Eq. (17), whereas Eq. (18) sums
`1..N` to `N * (N + 1) / 2`). This bounds only candidate-successor iterations, not machine running
time. -/
theorem rankOrdTotalIters_le {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) :
    rankOrdTotalIters hM P ≤ N * (N - 1) / 2 := by
  calc rankOrdTotalIters hM P
      ≤ ∑ t : Fin N, (N - 1 - t.val) := Finset.sum_le_sum fun t _ => by
        rw [rankOrdInnerIters_eq]
        have h := le_ordRankMatrix_argmaxOrdRank hM P (P ⟨0, hM⟩ t) ⟨0, hM⟩
        simp only [Fin.le_def, ordRankMatrix, Equiv.symm_apply_apply] at h
        exact Nat.sub_le_sub_left h (N - 1)
    _ = ∑ i ∈ Finset.range N, (N - 1 - i) := Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N
    _ = N * (N - 1) / 2 := (Finset.sum_range_reflect id N).trans (Finset.sum_range_id N)

/-- **Tightness of the worst-case inner-loop iteration bound** ([Burlacu2022], arXiv:2203.13654v2,
§3.1.3, Eqs. (16)–(18), pp. 5–6): when all objective permutations coincide,
`rankOrdTotalIters hM P = N * (N - 1) / 2`. -/
theorem rankOrdTotalIters_eq_of_all_eq {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (hall : ∀ k : Fin M, P k = P ⟨0, hM⟩) :
    rankOrdTotalIters hM P = N * (N - 1) / 2 := by
  calc rankOrdTotalIters hM P
      = ∑ t : Fin N, (N - 1 - t.val) := Finset.sum_congr rfl fun t _ => by
        rw [rankOrdInnerIters_eq]
        simp [ordRankMatrix, hall (argmaxOrdRank hM P (P ⟨0, hM⟩ t))]
    _ = ∑ i ∈ Finset.range N, (N - 1 - i) := Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N
    _ = N * (N - 1) / 2 := (Finset.sum_range_reflect id N).trans (Finset.sum_range_id N)

end Cslib.Algorithms.Sorting.NonDominated
