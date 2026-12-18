/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.Consistency
public import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.Coding.SetSeparator
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Inner Communication Game and Consistency Probability Bound

Section 5's single-segment inner communication game and entropy compression argument from Li, Liang,
Yu, and Zhou ([LiLiangYuZhou2023]; locators follow `arXiv:2306.02253v3`, printed page `p` = PDF page
`p + 1`), proving Lemma 5.1, Lemma 4.4, and Claim 4.2's far-candidate expectation bound.

Pinned source: [LiLiangYuZhou2023] (`arXiv:2306.02253v3`), Section 4.2, pp. 14–16 (PDF pp. 15–17);
Section 4.3, Claim 4.2, pp. 17–18 (PDF pp. 18–19), Definition 4.3, p. 17 (PDF p. 18), and
Lemma 4.4, p. 18 (PDF p. 19); Section 5, Lemma 5.1, p. 21 (PDF p. 22); Section 5.1, Steps 1–6 and
Eq. (10), pp. 22–23 (PDF pp. 23–24); Section 5.2, Eqs. (11)–(14) and binomial log estimates,
pp. 24–25 (PDF pp. 25–26).

Original formalization adaptations: (1) `IsCappedConsistent` and `IsSeedConsistent` incorporate the
deterministic `c = 1` probe cap `|S_A|, |S_B| ≤ m * t` on `{W = 1}`, avoiding conditional probe
inflation in Eq. (11); (2) Step 3 uses `exists_prefixFree_separator_code` (`β = 2`, expected length
`≤ 4 * m * t + 7`), yielding `6 * m * t` in `hbudget`; (3) key-value assignments are tracked on
`Fin V` (`1 ≤ V`) so the `+ (n + m) * log₂ V` value entropy cancels in Eq. (12).

## Main definitions

* `postMemDiffCode`: three-piece prefix-free difference code `(I_AB, Δ_set, C_A|_{Δ_set})`
  recovering post-segment memory `C_A` from `(mixMem C_bef C_A mask, ops_B)`.
* `IsSeedConsistent`: single-segment probe-capped consistency on `HardKeyValSeed`.
* `innerPoolDist`, `section5Dist`, `section5LtHalfDist`, `segmentRestDist`,
  `segmentRestLtHalfDist`: generic and specialized conditional `(seed, B)` candidate-pool
  distributions.

## Main results

* `postMemDiffCode_prefix_imp`, `length_postMemDiffCode_le`: prefix-free recovery of `(S_B, C_A)`
  and `2 * m * t + γ * m * w` length bound for `postMemDiffCode`.
* `toReal_innerPoolDist_apply`, `prob_innerPoolDist_eq`,
  `prob_and_expect_innerPoolDist_lt_half_le`: generic density, event-probability, and `< m / 2`
  intersection aggregation laws for `innerPoolDist`.
* `prob_isCappedConsistent_section5_le`, `prob_isCappedConsistent_section5_lt_half_le`: Lemma 5.1
  and Lemma 4.4 over `Finset.univ \ K`.
* `prob_isCappedConsistent_segmentRest_le`, `prob_isCappedConsistent_segmentRest_lt_half_le`,
  `expected_card_cappedConsistent_segmentRest_lt_half_le`: Lemma 5.1, Lemma 4.4, and Claim 4.2 over
  the remaining multi-round pool `s.insertedSet t₀ r_rest`.

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 4.2, 4.3, and 5 (`arXiv:2306.02253v3`).
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.BitString Cslib.Probability Cslib.Probability.Coding InformationTheory
open Finset (orderSubset orderSubset_apply image_orderSubset orderSubset_congr
  orderSubset_eq_of_embSetPermEquiv_fst image_perm_trans embSetPermEquiv
  embSetPermEquiv_symm_apply embSetPermEquiv_fst embSetPermEquiv_perm_trans)
open scoped BigOperators ENNReal

private def candPrefix {U V m : ℕ} (d b : Fin m → Fin U) (kv : Fin U → Fin V) (r : ℕ) :
    List (Dynamic.Op U) :=
  ((List.finRange m).take r).flatMap fun i =>
    [Dynamic.Op.query (d i), Dynamic.Op.delete (d i), Dynamic.Op.insert (b i) (kv (b i)).val]

private theorem length_candPrefix {U V m r : ℕ} (d b : Fin m → Fin U) (kv : Fin U → Fin V)
    (hr : r ≤ m) : (candPrefix d b kv r).length = 3 * r := by
  rw [candPrefix, List.length_flatMap_of_forall_length_eq (k := 3) (fun _ _ => rfl),
    List.length_take, List.length_finRange, Nat.min_eq_left hr, Nat.mul_comm]

private theorem candPrefix_succ {U V m r : ℕ} (d b : Fin m → Fin U) (kv : Fin U → Fin V)
    (hr : r < m) : candPrefix d b kv (r + 1) = candPrefix d b kv r ++
      [Dynamic.Op.query (d ⟨r, hr⟩), Dynamic.Op.delete (d ⟨r, hr⟩),
        Dynamic.Op.insert (b ⟨r, hr⟩) (kv (b ⟨r, hr⟩)).val] := by
  have hget : (List.finRange m)[r]'(by simpa using hr) = ⟨r, hr⟩ := by simp
  rw [candPrefix, List.take_add_one, List.getElem?_eq_getElem (by simpa using hr), hget]
  simp [candPrefix]

private def queryOutAt {U : ℕ} (outs : List (Σ o : Dynamic.Op U, Dynamic.Op.Result o)) (r : ℕ) :
    Option ℕ :=
  match outs[3 * r]? with | some ⟨.query _, res⟩ => res | _ => none

private theorem queryOutAt_runInterval {U V m cells w : ℕ}
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (t_start : ℕ) (mem : Mem cells w)
    (d b : Fin m → Fin U) (kv : Fin U → Fin V) (r : Fin m) :
    queryOutAt (D.runInterval t_start mem (candidateQueryDeleteInsertOps d b kv)).1 r.val =
      ((D.step (t_start + 3 * r.val) (.query (d r))).run
        (D.runInterval t_start mem (candPrefix d b kv r.val)).2).1 := by
  have hsplit : candidateQueryDeleteInsertOps d b kv = candPrefix d b kv r.val ++
      ([Dynamic.Op.query (d r), Dynamic.Op.delete (d r), Dynamic.Op.insert (b r) (kv (b r)).val] ++
        ((List.finRange m).drop (r.val + 1)).flatMap fun i =>
          [.query (d i), .delete (d i), .insert (b i) (kv (b i)).val]) := by
    have hfr : List.finRange m = (List.finRange m).take r.val ++
        (r :: (List.finRange m).drop (r.val + 1)) := by
      conv_lhs => rw [← List.take_append_drop r.val (List.finRange m)]
      rw [List.drop_eq_getElem_cons (by simp [r.isLt])]; simp
    simp only [candidateQueryDeleteInsertOps, candPrefix]
    conv_lhs => rw [hfr]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [hsplit, IndexedScheme.runInterval_append]
  have hlen_c := length_candPrefix d b kv r.isLt.le
  have hlen_l : (D.runInterval t_start mem (candPrefix d b kv r.val)).1.length = 3 * r.val :=
    (D.length_runInterval_fst t_start mem _).trans hlen_c
  rw [hlen_c, queryOutAt, List.getElem?_append_right hlen_l.le]
  simp [hlen_l, IndexedScheme.runInterval_cons]

private noncomputable def passesDeletionTest {U V m cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (step₀ : ℕ)
    (C_mix : Mem cells w) (mask : Finset (Fin cells)) (B : Finset (Fin U)) (hB : B.card = m)
    (π σ : Equiv.Perm (Fin m)) (kv : Fin U → Fin V)
    (D_cand : Finset (Fin U)) (hD : D_cand.card = m) : Prop :=
  let ops_cand := candidateQueryDeleteInsertOps (orderSubset D_cand hD σ) (orderSubset B hB π) kv
  D_det.probedCellsInterval step₀ C_mix ops_cand ⊆ mask ∧
    ∀ r : Fin m, (queryOutAt (D_det.runInterval step₀ C_mix ops_cand).1 r.val).isSome

private theorem step_candPrefix {U V n m k : ℕ}
    {pref_bef : List (Dynamic.Op U)} {d b : Fin m → Fin U} {kv : Fin U → Fin V} (hk : k < m)
    (hvh_k : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv k))
    (hcard_k : (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv k)).1).card ≤ n)
    (hd_some : (((Dynamic.spec U V n).run (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv k)).1 (d ⟨k, hk⟩)).isSome) :
    let s_k := ((Dynamic.spec U V n).run (Dictionary.empty U) (pref_bef ++ candPrefix d b kv k)).1
    (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
        (pref_bef ++ candPrefix d b kv (k + 1)) ∧
      ((Dynamic.spec U V n).run (Dictionary.empty U) (pref_bef ++ candPrefix d b kv (k + 1))).1 =
        Function.update (Function.update s_k (d ⟨k, hk⟩) none) (b ⟨k, hk⟩)
          (some (kv (b ⟨k, hk⟩)).val) ∧
      (Dictionary.dom (Function.update (Function.update s_k (d ⟨k, hk⟩) none) (b ⟨k, hk⟩)
        (some (kv (b ⟨k, hk⟩)).val))).card ≤ n := by
  set pref_k := pref_bef ++ candPrefix d b kv k
  set s_k := ((Dynamic.spec U V n).run (Dictionary.empty U) pref_k).1
  obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp hd_some
  have hpos : 1 ≤ (Dictionary.dom s_k).card :=
    Finset.card_pos.mpr ⟨d ⟨k, hk⟩, Dictionary.mem_dom_iff.mpr ⟨v₀, hv₀⟩⟩
  have hcard_del : (Dictionary.dom (Function.update s_k (d ⟨k, hk⟩) none)).card < n := by
    rw [Dynamic.card_dom_delete_eq_of_isSome hd_some]; omega
  have hupd_le (s : Dictionary.State U) (u : Fin U) (v : ℕ) :
      (Dictionary.dom (Function.update s u (some v))).card ≤ (Dictionary.dom s).card + 1 := by
    refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_insert_le u (Dictionary.dom s))
    by_cases hxu : x = u
    · subst hxu; exact Finset.mem_insert_self _ _
    · rw [Dictionary.mem_dom_iff, Function.update_of_ne hxu, ← Dictionary.mem_dom_iff] at hx
      exact Finset.mem_insert_of_mem hx
  dsimp only; rw [candPrefix_succ d b kv hk, ← List.append_assoc,
    StateTransitionSpec.validHistory_append,
    (Dynamic.spec U V n).run_append (Dictionary.empty U) pref_k]
  dsimp only
  exact ⟨⟨hvh_k, trivial, trivial, ⟨Or.inl hcard_del, (kv (b ⟨k, hk⟩)).isLt⟩, trivial⟩, rfl,
    (hupd_le _ _ _).trans (by omega)⟩

section DeletionTest

variable {U V n t₀ m cells w : ℕ}
  {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
  (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
    (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
  {pref_bef : List (Dynamic.Op U)} (hlen_bef : pref_bef.length = n + 3 * t₀)
  (ht : t₀ + m ≤ n)

include hcorr hlen_bef ht

private theorem queryOutAt_candPrefix_eq {d b : Fin m → Fin U} {kv : Fin U → Fin V} (r : Fin m)
    (hvh : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv r.val)) :
    queryOutAt (D_det.runInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
        (candidateQueryDeleteInsertOps d b kv)).1 r.val =
      ((Dynamic.spec U V n).run (Dictionary.empty U)
        (pref_bef ++ candPrefix d b kv r.val)).1 (d r) := by
  have hlen : (pref_bef ++ candPrefix d b kv r.val).length = n + 3 * t₀ + 3 * r.val := by
    rw [List.length_append, hlen_bef, length_candPrefix d b kv r.isLt.le]
  have hmem : (D_det.runSeq (pref_bef ++ candPrefix d b kv r.val)).2 =
      (D_det.runInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
        (candPrefix d b kv r.val)).2 := by
    rw [IndexedScheme.runSeq, IndexedScheme.runInterval_append, Nat.zero_add, hlen_bef]; rfl
  have hdec := congrFun (decodeDict_runSeq_eq (M := 4 * n) hcorr hvh (by omega)) (d r)
  dsimp only [decodeDict] at hdec
  rw [queryOutAt_runInterval, ← hmem, ← hlen, hdec]

private theorem subset_union_of_passesDeletionTest
    (hvh_bef : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_bef)
    (hK_le : (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1).card ≤ n)
    {C_after : Mem cells w} {mask : Finset (Fin cells)} {B D_cand : Finset (Fin U)}
    (hB : B.card = m) (hD : D_cand.card = m) {π σ : Equiv.Perm (Fin m)} {kv : Fin U → Fin V}
    (hpass : passesDeletionTest D_det (n + 3 * t₀)
      (mixMem (D_det.runSeq pref_bef).2 C_after mask) mask B hB π σ kv D_cand hD) :
    D_cand ⊆ Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1 ∪ B := by
  set s₀ := ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1
  set d_c := orderSubset D_cand hD σ; set b_c := orderSubset B hB π
  obtain ⟨hsub_mask, hqs⟩ := hpass
  have hrun_eq := (D_det.runInterval_eq_of_eq_on_probedCellsInterval (n + 3 * t₀)
    (candidateQueryDeleteInsertOps d_c b_c kv) fun _ hj => (mixMem_of_mem (hsub_mask hj)).symm).1
  have hind : ∀ k ≤ m,
      let pref_k := pref_bef ++ candPrefix d_c b_c kv k
      let s_k := ((Dynamic.spec U V n).run (Dictionary.empty U) pref_k).1
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_k ∧
        (Dictionary.dom s_k).card ≤ n ∧ Dictionary.dom s_k ⊆ Dictionary.dom s₀ ∪ B ∧
        ∀ r : Fin m, r.val < k → d_c r ∈ Dictionary.dom s₀ ∪ B := fun k hk => by
    induction k with
    | zero =>
      simp only [candPrefix, List.take_zero, List.flatMap_nil, List.append_nil]
      exact ⟨hvh_bef, hK_le, Finset.subset_union_left, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    | succ k ih =>
      obtain ⟨hvh_k, hcard_k, hdom_k, hmem_k⟩ := ih (Nat.le_of_succ_le hk)
      let r₀ : Fin m := ⟨k, hk⟩
      have hsk_some : (((Dynamic.spec U V n).run (Dictionary.empty U)
          (pref_bef ++ candPrefix d_c b_c kv k)).1 (d_c r₀)).isSome := by
        rw [← queryOutAt_candPrefix_eq hcorr hlen_bef ht r₀ hvh_k, hrun_eq]; exact hqs r₀
      have hd_in_sk : d_c r₀ ∈ Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U)
          (pref_bef ++ candPrefix d_c b_c kv k)).1 :=
        Dictionary.mem_dom_iff.mpr (Option.isSome_iff_exists.mp hsk_some)
      obtain ⟨hvh_s, hrun_s, hcard_s⟩ := step_candPrefix hk hvh_k hcard_k hsk_some
      dsimp only; rw [hrun_s]; refine ⟨hvh_s, hcard_s, fun x hx => ?_, fun r hr =>
        (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (hmem_k r)
          fun heq => (Fin.ext heq : r = r₀) ▸ hdom_k hd_in_sk⟩
      by_cases hxb : x = b_c r₀
      · exact hxb ▸ Finset.mem_union_right _
          (by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem _ _ _)
      · rw [Dictionary.mem_dom_iff, Function.update_of_ne hxb] at hx
        by_cases hxd : x = d_c r₀
        · subst hxd; rw [Function.update_self] at hx; obtain ⟨_, hx⟩ := hx; cases hx
        · rw [Function.update_of_ne hxd, ← Dictionary.mem_dom_iff] at hx; exact hdom_k hx
  intro x hx; rw [← image_orderSubset D_cand hD σ, Finset.mem_image] at hx
  obtain ⟨r, _, rfl⟩ := hx
  obtain ⟨_, _, _, hmem⟩ := hind m le_rfl
  exact hmem r r.isLt

private theorem passesDeletionTest_and_queryOutAt_eq
    (hvh_bef : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_bef)
    (hK_le : (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1).card ≤ n)
    {B D : Finset (Fin U)} (hB : B.card = m) (hD : D.card = m)
    (hDK : D ⊆ Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1)
    (hBK : Disjoint B (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1))
    {kv : Fin U → Fin V}
    (hs₀_val : ∀ u ∈ Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1,
      ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1 u = some (kv u).val)
    {C_after : Mem cells w} {mask : Finset (Fin cells)} {π σ : Equiv.Perm (Fin m)}
    (hmask : D_det.probedCellsInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
      (candidateQueryDeleteInsertOps (orderSubset D hD σ) (orderSubset B hB π) kv) ⊆ mask) :
    let C_mix := mixMem (D_det.runSeq pref_bef).2 C_after mask
    let ops_B := candidateQueryDeleteInsertOps (orderSubset D hD σ) (orderSubset B hB π) kv
    passesDeletionTest D_det (n + 3 * t₀) C_mix mask B hB π σ kv D hD ∧
      ∀ r : Fin m, queryOutAt (D_det.runInterval (n + 3 * t₀) C_mix ops_B).1 r.val =
        some (kv (orderSubset D hD σ r)).val := by
  dsimp only
  set C_bef := (D_det.runSeq pref_bef).2; set C_mix := mixMem C_bef C_after mask
  set d := orderSubset D hD σ; set b := orderSubset B hB π
  set ops_B := candidateQueryDeleteInsertOps d b kv
  obtain ⟨hout_eq, _, hcells_eq, _⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D_det (n + 3 * t₀) C_bef C_after mask
      ops_B hmask
  have hind : ∀ k ≤ m,
      let pref_k := pref_bef ++ candPrefix d b kv k
      let s_k := ((Dynamic.spec U V n).run (Dictionary.empty U) pref_k).1
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_k ∧
        (Dictionary.dom s_k).card ≤ n ∧
        ∀ r : Fin m, k ≤ r.val → s_k (d r) = some (kv (d r)).val := fun k hk => by
    induction k with
    | zero =>
      simp only [candPrefix, List.take_zero, List.flatMap_nil, List.append_nil, Nat.zero_le,
        forall_const]
      exact ⟨hvh_bef, hK_le, fun r =>
        hs₀_val (d r) (hDK (by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem D hD (σ r)))⟩
    | succ k ih =>
      obtain ⟨hvh_k, hcard_k, hval_k⟩ := ih (Nat.le_of_succ_le hk)
      let r₀ : Fin m := ⟨k, hk⟩
      have hsk_some : (((Dynamic.spec U V n).run (Dictionary.empty U)
          (pref_bef ++ candPrefix d b kv k)).1 (d r₀)).isSome := by rw [hval_k r₀ le_rfl]; rfl
      obtain ⟨hvh_s, hrun_s, hcard_s⟩ := step_candPrefix hk hvh_k hcard_k hsk_some
      dsimp only; rw [hrun_s]; refine ⟨hvh_s, hcard_s, fun r hr => ?_⟩
      have hne_d : d r ≠ d r₀ := fun heq => by
        have := congrArg Fin.val (d.injective heq); dsimp [r₀] at this; omega
      have hbr₀ : b r₀ ∈ B := by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem B hB (π r₀)
      have hdr : d r ∈ D := by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem D hD (σ r)
      have hne_b : d r ≠ b r₀ := fun heq => Finset.disjoint_left.mp hBK (heq ▸ hbr₀) (hDK hdr)
      rw [Function.update_of_ne hne_b, Function.update_of_ne hne_d]
      exact hval_k r (Nat.le_of_succ_le hr)
  have hq_eq : ∀ r : Fin m,
      queryOutAt (D_det.runInterval (n + 3 * t₀) C_mix ops_B).1 r.val = some (kv (d r)).val := by
    intro r; obtain ⟨hvh_r, _, hval_r⟩ := hind r.val r.isLt.le
    rw [hout_eq, queryOutAt_candPrefix_eq hcorr hlen_bef ht r hvh_r]
    exact hval_r r le_rfl
  exact ⟨⟨hcells_eq ▸ hmask, fun r => by rw [hq_eq r]; rfl⟩, hq_eq⟩

end DeletionTest

@[ext]
private structure InnerKeyConfig (U n m g : ℕ) where
  K : Finset (Fin U)
  D : Finset (Fin U)
  A : Finset (Fin U)
  B : Finset (Fin U)
  card_K : K.card = n
  D_sub : D ⊆ K
  card_D : D.card = m
  disj_AK : Disjoint A K
  card_A : A.card = m
  disj_BK : Disjoint B K
  card_B : B.card = m
  card_inter : (A ∩ B).card = g
  deriving DecidableEq

private abbrev innerKeySigma (U n m g : ℕ) :=
  Σ (K : ↥((Finset.univ : Finset (Fin U)).powersetCard n)),
    ↥(K.val.powersetCard m) ×
      Σ (A : ↥((Finset.univ \ K.val).powersetCard m)),
        ↥(((Finset.univ \ K.val).powersetCard m).filter fun B => (A.val ∩ B).card = g)

private def innerKeyEquivSigma (U n m g : ℕ) :
    InnerKeyConfig U n m g ≃ innerKeySigma U n m g where
  toFun c :=
    ⟨⟨c.K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.card_K⟩⟩,
      ⟨c.D, Finset.mem_powersetCard.mpr ⟨c.D_sub, c.card_D⟩⟩,
      ⟨c.A, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, c.disj_AK⟩, c.card_A⟩⟩,
      ⟨c.B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, c.disj_BK⟩, c.card_B⟩, c.card_inter⟩⟩⟩
  invFun s :=
    match s with
    | ⟨⟨K, hK⟩, ⟨D, hD⟩, ⟨A, hA⟩, ⟨B, hB⟩⟩ =>
      let ⟨_, hKc⟩ := Finset.mem_powersetCard.mp hK
      let ⟨hDK, hDc⟩ := Finset.mem_powersetCard.mp hD
      let ⟨hAs, hAc⟩ := Finset.mem_powersetCard.mp hA
      let ⟨hBm, hBi⟩ := Finset.mem_filter.mp hB
      let ⟨hBs, hBc⟩ := Finset.mem_powersetCard.mp hBm
      ⟨K, D, A, B, hKc, hDK, hDc, (Finset.subset_sdiff.mp hAs).2, hAc,
        (Finset.subset_sdiff.mp hBs).2, hBc, hBi⟩
  left_inv c := by cases c; rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl

private instance (U n m g : ℕ) : Fintype (InnerKeyConfig U n m g) :=
  Fintype.ofEquiv (innerKeySigma U n m g) (innerKeyEquivSigma U n m g).symm

private abbrev InnerTarget (U V n m g : ℕ) :=
  Σ c : InnerKeyConfig U n m g, (↥(c.K ∪ c.B) → Fin V)

private theorem card_innerTarget (U V n m g : ℕ) :
    Fintype.card (InnerTarget U V n m g) = U.choose n * n.choose m * (U - n).choose m *
      m.choose g * (U - n - m).choose (m - g) * V ^ (n + m) := by
  have hcfg : Fintype.card (InnerKeyConfig U n m g) =
      U.choose n * n.choose m * (U - n).choose m * m.choose g * (U - n - m).choose (m - g) := by
    rw [Fintype.card_congr (innerKeyEquivSigma U n m g), Fintype.card_sigma]
    have hK (K : ↥((Finset.univ : Finset (Fin U)).powersetCard n)) :
        Fintype.card (↥(K.val.powersetCard m) × Σ (A : ↥((Finset.univ \ K.val).powersetCard m)),
          ↥(((Finset.univ \ K.val).powersetCard m).filter fun B => (A.val ∩ B).card = g)) =
        n.choose m * ((U - n).choose m * (m.choose g * (U - n - m).choose (m - g))) := by
      have hKc := (Finset.mem_powersetCard.mp K.property).2
      have hsdiff : (Finset.univ \ K.val).card = U - n := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K.val)
        simp only [Finset.card_univ, Fintype.card_fin, hKc] at h; omega
      rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, hKc, Fintype.card_sigma]
      have hA (A : ↥((Finset.univ \ K.val).powersetCard m)) :
          Fintype.card ↥(((Finset.univ \ K.val).powersetCard m).filter
            fun B => (A.val ∩ B).card = g) = m.choose g * (U - n - m).choose (m - g) := by
        obtain ⟨hAsub, hAc⟩ := Finset.mem_powersetCard.mp A.property
        rw [Fintype.card_coe, card_inter_filter_powersetCard hAsub hAc, hsdiff]
      simp_rw [hA, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe,
        Finset.card_powersetCard, hsdiff]
    simp_rw [hK, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    ring
  rw [Fintype.card_sigma]
  have hval (c : InnerKeyConfig U n m g) : Fintype.card (↥(c.K ∪ c.B) → Fin V) = V ^ (n + m) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.card_union_of_disjoint c.disj_BK.symm, c.card_K, c.card_B]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcfg]

private def InnerKeyConfig.perm {U n m g : ℕ} (τ : Equiv.Perm (Fin U))
    (c : InnerKeyConfig U n m g) : InnerKeyConfig U n m g where
  K := c.K.map τ.toEmbedding
  D := c.D.map τ.toEmbedding
  A := c.A.map τ.toEmbedding
  B := c.B.map τ.toEmbedding
  card_K := by simp [c.card_K]
  D_sub := Finset.map_subset_map.mpr c.D_sub
  card_D := by simp [c.card_D]
  disj_AK := (Finset.disjoint_map τ.toEmbedding).mpr c.disj_AK
  card_A := by simp [c.card_A]
  disj_BK := (Finset.disjoint_map τ.toEmbedding).mpr c.disj_BK
  card_B := by simp [c.card_B]
  card_inter := by rw [← Finset.map_inter, Finset.card_map, c.card_inter]

private def cfgTag {U n m g : ℕ} (c : InnerKeyConfig U n m g) (x : Fin U) :
    Bool × Bool × Bool × Bool :=
  (decide (x ∈ c.K), decide (x ∈ c.D), decide (x ∈ c.A), decide (x ∈ c.B))

private def cfgFiberCard (U n m g : ℕ) : Bool × Bool × Bool × Bool → ℕ
  | (true, true, false, false) => m
  | (true, false, false, false) => n - m
  | (false, false, true, true) => g
  | (false, false, true, false) => m - g
  | (false, false, false, true) => m - g
  | (false, false, false, false) => U - (n + (2 * m - g))
  | _ => 0

private theorem card_cfgTag_fiber {U n m g : ℕ} (c : InnerKeyConfig U n m g)
    (b : Bool × Bool × Bool × Bool) :
    Fintype.card {x : Fin U // cfgTag c x = b} = cfgFiberCard U n m g b := by
  rw [Fintype.card_subtype]
  have hA_K (x : Fin U) (hx : x ∈ c.A) : x ∉ c.K := Finset.disjoint_left.mp c.disj_AK hx
  have hB_K (x : Fin U) (hx : x ∈ c.B) : x ∉ c.K := Finset.disjoint_left.mp c.disj_BK hx
  let bp : Bool → Prop → Prop | true, p => p | false, p => ¬p
  have hS (S : Finset (Fin U)) {b₁ b₂ b₃ b₄ : Bool}
      (h : ∀ x, (bp b₁ (x ∈ c.K) ∧ bp b₂ (x ∈ c.D) ∧ bp b₃ (x ∈ c.A) ∧ bp b₄ (x ∈ c.B)) ↔ x ∈ S) :
      (Finset.univ.filter fun x => cfgTag c x = (b₁, b₂, b₃, b₄)).card = S.card :=
    congrArg Finset.card (Finset.ext fun x => by
      have hb (q : Bool) (p : Prop) [Decidable p] : decide p = q ↔ bp q p := by
        cases q <;> simp [bp]
      rw [Finset.mem_filter, cfgTag, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, hb, hb, hb, hb]
      exact ⟨fun ⟨_, h'⟩ => (h x).mp h', fun hx => ⟨Finset.mem_univ _, (h x).mpr hx⟩⟩)
  rcases b with ⟨bK, bD, bA, bB⟩
  cases bK <;> cases bD <;> cases bA <;> cases bB
  all_goals try exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ h => by
    simp only [cfgTag, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with ⟨hK, hD, hA, hB⟩
    first | exact hK (c.D_sub hD) | exact hA_K x hA hK | exact hB_K x hB hK)
  · refine (hS (Finset.univ \ (c.K ∪ (c.A ∪ c.B))) fun x => by
      simp only [bp, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]
      exact ⟨fun ⟨hK, _, hA, hB⟩ => ⟨hK, hA, hB⟩,
        fun ⟨hK, hA, hB⟩ => ⟨hK, fun hD => hK (c.D_sub hD), hA, hB⟩⟩).trans ?_
    dsimp only [cfgFiberCard]
    finset_card [c.card_K, c.card_A, c.card_B, c.card_inter, c.disj_AK, c.disj_BK]
  · refine (hS (c.B \ c.A) fun x => ⟨fun ⟨_, _, hA, hB⟩ => Finset.mem_sdiff.mpr ⟨hB, hA⟩,
      fun h => let ⟨hB, hA⟩ := Finset.mem_sdiff.mp h
        ⟨hB_K x hB, fun hD => hB_K x hB (c.D_sub hD), hA, hB⟩⟩).trans ?_
    rw [← Finset.sdiff_inter_self_left, Finset.inter_comm,
      Finset.card_sdiff_of_subset Finset.inter_subset_right, c.card_B, c.card_inter]; rfl
  · refine (hS (c.A \ c.B) fun x => ⟨fun ⟨_, _, hA, hB⟩ => Finset.mem_sdiff.mpr ⟨hA, hB⟩,
      fun h => let ⟨hA, hB⟩ := Finset.mem_sdiff.mp h
        ⟨hA_K x hA, fun hD => hA_K x hA (c.D_sub hD), hA, hB⟩⟩).trans ?_
    rw [← Finset.sdiff_inter_self_left, Finset.card_sdiff_of_subset Finset.inter_subset_left,
      c.card_A, c.card_inter]; rfl
  · exact (hS (c.A ∩ c.B) fun x => ⟨fun ⟨_, _, hA, hB⟩ => Finset.mem_inter.mpr ⟨hA, hB⟩,
      fun h => let ⟨hA, hB⟩ := Finset.mem_inter.mp h
        ⟨hA_K x hA, fun hD => hA_K x hA (c.D_sub hD), hA, hB⟩⟩).trans c.card_inter
  · refine (hS (c.K \ c.D) fun x => ⟨fun ⟨hK, hD, _, _⟩ => Finset.mem_sdiff.mpr ⟨hK, hD⟩,
      fun h => let ⟨hK, hD⟩ := Finset.mem_sdiff.mp h
        ⟨hK, hD, fun hA => hA_K x hA hK, fun hB => hB_K x hB hK⟩⟩).trans ?_
    rw [Finset.card_sdiff_of_subset c.D_sub, c.card_K, c.card_D]; rfl
  · exact (hS c.D fun x => ⟨fun ⟨_, hD, _, _⟩ => hD, fun hD =>
      ⟨c.D_sub hD, hD, fun hA => hA_K x hA (c.D_sub hD),
        fun hB => hB_K x hB (c.D_sub hD)⟩⟩).trans c.card_D

private theorem exists_perm_innerKeyConfig {U n m g : ℕ}
    (c₁ c₂ : InnerKeyConfig U n m g) : ∃ τ : Equiv.Perm (Fin U), c₁.perm τ = c₂ := by
  have hc (b : Bool × Bool × Bool × Bool) :
      Fintype.card {x // cfgTag c₁ x = b} = Fintype.card {x // cfgTag c₂ x = b} :=
    (card_cfgTag_fiber c₁ b).trans (card_cfgTag_fiber c₂ b).symm
  let τ : Equiv.Perm (Fin U) :=
    (Equiv.sigmaFiberEquiv (cfgTag c₁)).symm.trans
      ((Equiv.sigmaCongrRight fun b => Fintype.equivOfCardEq (hc b)).trans
        (Equiv.sigmaFiberEquiv (cfgTag c₂)))
  have htag (x : Fin U) : cfgTag c₂ (τ x) = cfgTag c₁ x :=
    ((Fintype.equivOfCardEq (hc (cfgTag c₁ x))) ⟨x, rfl⟩).property
  have hiff (y : Fin U) :
      (τ.symm y ∈ c₁.K ↔ y ∈ c₂.K) ∧ (τ.symm y ∈ c₁.D ↔ y ∈ c₂.D) ∧
        (τ.symm y ∈ c₁.A ↔ y ∈ c₂.A) ∧ (τ.symm y ∈ c₁.B ↔ y ∈ c₂.B) := by
    have h := htag (τ.symm y); rw [τ.apply_symm_apply] at h
    simpa only [cfgTag, Prod.mk.injEq, decide_eq_decide] using h.symm
  refine ⟨τ, InnerKeyConfig.ext ?_ ?_ ?_ ?_⟩ <;> ext y <;>
    simp only [InnerKeyConfig.perm, Finset.mem_map_equiv, hiff]

private def offsetEmb {N : ℕ} (off m : ℕ) (h : off + m ≤ N) : Fin m ↪ Fin N :=
  (Fin.natAddEmb off).trans (Fin.castLEEmb h)

@[simp]
private theorem offsetEmb_apply {N : ℕ} (off m : ℕ) (h : off + m ≤ N) (r : Fin m) :
    offsetEmb off m h r = ⟨off + r.val, by omega⟩ := rfl

private def slotEmb {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n) : Fin m ⊕ Fin m ↪ Fin (2 * n) where
  toFun := Sum.elim (offsetEmb t₀ m (by omega)) (offsetEmb (n + t₀) m (by omega))
  inj' a b h := by
    rcases a with a | a <;> rcases b with b | b <;>
      have hv := congrArg Fin.val h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, offsetEmb_apply] at hv
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))

private noncomputable def slotPerm {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * n)) :=
  Equiv.Perm.viaEmbeddingHom (slotEmb t₀ m ht) (Equiv.sumCongr α β)

private theorem slotPerm_del {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) (r : Fin m) :
    slotPerm t₀ m ht α β ⟨t₀ + r.val, by omega⟩ = ⟨t₀ + (α r).val, by omega⟩ :=
  Equiv.Perm.viaEmbedding_apply (Equiv.sumCongr α β) (slotEmb t₀ m ht) (Sum.inl r)

private theorem slotPerm_ins {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) (r : Fin m) :
    slotPerm t₀ m ht α β ⟨n + t₀ + r.val, by omega⟩ = ⟨n + t₀ + (β r).val, by omega⟩ :=
  Equiv.Perm.viaEmbedding_apply (Equiv.sumCongr α β) (slotEmb t₀ m ht) (Sum.inr r)

private theorem slotPerm_mem_Ico {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) {L R : ℕ}
    (h₁ : (∀ r : Fin m, L ≤ t₀ + r.val ∧ t₀ + r.val < R) ∨
      (∀ r : Fin m, ¬(L ≤ t₀ + r.val ∧ t₀ + r.val < R)))
    (h₂ : (∀ r : Fin m, L ≤ n + t₀ + r.val ∧ n + t₀ + r.val < R) ∨
      (∀ r : Fin m, ¬(L ≤ n + t₀ + r.val ∧ n + t₀ + r.val < R)))
    (i : Fin (2 * n)) :
    (L ≤ (slotPerm t₀ m ht α β i).val ∧ (slotPerm t₀ m ht α β i).val < R) ↔
      (L ≤ i.val ∧ i.val < R) := by
  by_cases hi : i ∈ Set.range (slotEmb t₀ m ht)
  · rcases hi with ⟨r | r, rfl⟩
    · rw [slotPerm, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
      change (L ≤ t₀ + (α r).val ∧ t₀ + (α r).val < R) ↔ (L ≤ t₀ + r.val ∧ t₀ + r.val < R)
      rcases h₁ with h | h <;> simp [h]
    · rw [slotPerm, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
      change (L ≤ n + t₀ + (β r).val ∧ n + t₀ + (β r).val < R) ↔
        (L ≤ n + t₀ + r.val ∧ n + t₀ + r.val < R)
      rcases h₂ with h | h <;> simp [h]
  · rw [slotPerm, Equiv.Perm.viaEmbeddingHom_apply,
      Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hi]

private theorem image_offsetEmb_perm_eq {U N L k : ℕ} (h : L + k ≤ N) (γ : Equiv.Perm (Fin N))
    (hγ : ∀ i : Fin N, (L ≤ (γ i).val ∧ (γ i).val < L + k) ↔ (L ≤ i.val ∧ i.val < L + k))
    (pk : Fin N ↪ Fin U) :
    Finset.univ.image ((offsetEmb L k h).trans (γ.toEmbedding.trans pk)) =
      Finset.univ.image ((offsetEmb L k h).trans pk) := by
  ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    offsetEmb_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨r, rfl⟩
    have hi := (hγ ⟨L + r.val, by omega⟩).mpr (by dsimp; omega)
    exact ⟨⟨(γ ⟨L + r.val, by omega⟩).val - L, by omega⟩, congrArg pk (Fin.ext (by dsimp; omega))⟩
  · rintro ⟨r, rfl⟩
    let j := γ.symm ⟨L + r.val, by omega⟩
    have hj : L ≤ j.val ∧ j.val < L + k := by
      rw [← hγ j]; dsimp [j]; rw [Equiv.apply_symm_apply]; dsimp; omega
    refine ⟨⟨j.val - L, by omega⟩, ?_⟩
    have heq : (⟨L + (j.val - L), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    rw [heq]; dsimp [j]; rw [Equiv.apply_symm_apply]

open Classical in
/-- Three-piece prefix-free difference code `(I_AB, Δ_set, C_A|_{Δ_set})` recovering the true
post-segment memory `C_A` from `(mixMem C_bef C_A mask, ops_B)`. -/
@[expose] noncomputable def postMemDiffCode {Op : Type*} {Result : Op → Type} {cells w : ℕ}
    (D : IndexedScheme Op Result cells w) (step₀ : ℕ) (C_bef : Mem cells w)
    (mask : Finset (Fin cells)) (ops_A ops_B : List Op) : List Bool :=
  let C_A := (D.runInterval step₀ C_bef ops_A).2
  let C_mix := mixMem C_bef C_A mask
  let SB_sim := D.probedCellsInterval step₀ C_mix ops_B
  let CB_sim := (D.runInterval step₀ C_mix ops_B).2
  let I_AB := D.probedCellsInterval step₀ C_bef ops_A ∩ SB_sim
  let Δ_set := I_AB.filter fun j => C_A j ≠ CB_sim j
  encodeRestr SB_sim (fun j => decide (j ∈ I_AB)) ++
    (encodeRestr I_AB (fun j => decide (j ∈ Δ_set)) ++ encodeRestr Δ_set C_A)

open Classical in
/-- Given matching mixed memories `C_mix` and candidate operations `ops_B`, a prefix relation on
`postMemDiffCode ... ++ tail` equates the difference codes, preserves the tail prefix, equates
`S_B`, and recovers `C_A`. -/
theorem postMemDiffCode_prefix_imp {Op : Type*} {Result : Op → Type} {cells w : ℕ}
    (D : IndexedScheme Op Result cells w) (step₀ : ℕ)
    {C_bef₁ C_bef₂ : Mem cells w} {mask₁ mask₂ : Finset (Fin cells)}
    {ops_A₁ ops_A₂ ops_B₁ ops_B₂ : List Op} {tail₁ tail₂ : List Bool}
    (hcm : mixMem C_bef₁ (D.runInterval step₀ C_bef₁ ops_A₁).2 mask₁ =
      mixMem C_bef₂ (D.runInterval step₀ C_bef₂ ops_A₂).2 mask₂)
    (hopsB : ops_B₁ = ops_B₂)
    (hsub₁ : D.probedCellsInterval step₀ C_bef₁ ops_B₁ ⊆ mask₁)
    (hsub₂ : D.probedCellsInterval step₀ C_bef₂ ops_B₂ ⊆ mask₂)
    (hdisj₁ : Disjoint (D.probedCellsInterval step₀ C_bef₁ ops_A₁ \
      D.probedCellsInterval step₀ C_bef₁ ops_B₁) mask₁)
    (hdisj₂ : Disjoint (D.probedCellsInterval step₀ C_bef₂ ops_A₂ \
      D.probedCellsInterval step₀ C_bef₂ ops_B₂) mask₂)
    (hpref : postMemDiffCode D step₀ C_bef₁ mask₁ ops_A₁ ops_B₁ ++ tail₁ <+:
      postMemDiffCode D step₀ C_bef₂ mask₂ ops_A₂ ops_B₂ ++ tail₂) :
    postMemDiffCode D step₀ C_bef₁ mask₁ ops_A₁ ops_B₁ =
      postMemDiffCode D step₀ C_bef₂ mask₂ ops_A₂ ops_B₂ ∧
      tail₁ <+: tail₂ ∧
      D.probedCellsInterval step₀ C_bef₁ ops_B₁ = D.probedCellsInterval step₀ C_bef₂ ops_B₂ ∧
      (D.runInterval step₀ C_bef₁ ops_A₁).2 = (D.runInterval step₀ C_bef₂ ops_A₂).2 := by
  set C_A₁ := (D.runInterval step₀ C_bef₁ ops_A₁).2
  set C_A₂ := (D.runInterval step₀ C_bef₂ ops_A₂).2
  set C_mix₁ := mixMem C_bef₁ C_A₁ mask₁; set C_mix₂ := mixMem C_bef₂ C_A₂ mask₂
  set SB₁ := D.probedCellsInterval step₀ C_mix₁ ops_B₁
  set SB₂ := D.probedCellsInterval step₀ C_mix₂ ops_B₂
  set CB₁ := (D.runInterval step₀ C_mix₁ ops_B₁).2
  set CB₂ := (D.runInterval step₀ C_mix₂ ops_B₂).2
  set I₁ := D.probedCellsInterval step₀ C_bef₁ ops_A₁ ∩ SB₁
  set I₂ := D.probedCellsInterval step₀ C_bef₂ ops_A₂ ∩ SB₂
  set Δ₁ := I₁.filter fun j => C_A₁ j ≠ CB₁ j
  set Δ₂ := I₂.filter fun j => C_A₂ j ≠ CB₂ j
  have hSB_sim : SB₁ = SB₂ := by dsimp only [SB₁, SB₂]; rw [hcm, hopsB]
  obtain ⟨_, _, hSB_eq₁, _⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef₁ C_A₁ mask₁ ops_B₁ hsub₁
  obtain ⟨_, _, hSB_eq₂, _⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef₂ C_A₂ mask₂ ops_B₂ hsub₂
  change encodeRestr SB₁ (fun j => decide (j ∈ I₁)) ++
      (encodeRestr I₁ (fun j => decide (j ∈ Δ₁)) ++ encodeRestr Δ₁ C_A₁) ++ tail₁ <+:
    encodeRestr SB₂ (fun j => decide (j ∈ I₂)) ++
      (encodeRestr I₂ (fun j => decide (j ∈ Δ₂)) ++ encodeRestr Δ₂ C_A₂) ++ tail₂ at hpref
  simp only [List.append_assoc] at hpref
  obtain ⟨hm₁, hp2⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hSB_sim]) hpref
  have hI : I₁ = I₂ :=
    encodeRestr_subset_inj Finset.inter_subset_right Finset.inter_subset_right hSB_sim hm₁
  obtain ⟨hm₂, hp3⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hI]) hp2
  have hΔ : Δ₁ = Δ₂ :=
    encodeRestr_subset_inj (Finset.filter_subset _ _) (Finset.filter_subset _ _) hI hm₂
  obtain ⟨hm₃, htail⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hΔ]) hp3
  refine ⟨show encodeRestr SB₁ _ ++ (encodeRestr I₁ _ ++ encodeRestr Δ₁ C_A₁) = _ by
      rw [hm₁, hm₂, hm₃]; rfl,
    htail, hSB_eq₁.symm.trans (hSB_sim.trans hSB_eq₂), funext fun j => ?_⟩
  by_cases hjΔ : j ∈ Δ₁
  · exact encodeRestr_inj hΔ hm₃ j hjΔ
  · by_cases hjI : j ∈ I₁
    · have h1 : C_A₁ j = CB₁ j := of_not_not fun hne => hjΔ (Finset.mem_filter.mpr ⟨hjI, hne⟩)
      have h2 : C_A₂ j = CB₂ j :=
        of_not_not fun hne => (hΔ ▸ hjΔ) (Finset.mem_filter.mpr ⟨hI ▸ hjI, hne⟩)
      simp only [h1, h2, CB₁, CB₂, hcm, hopsB]
    · have hrec {C_bef : Mem cells w} {mask : Finset (Fin cells)} {ops_A ops_B : List Op}
          (hSB_eq : D.probedCellsInterval step₀
            (mixMem C_bef (D.runInterval step₀ C_bef ops_A).2 mask) ops_B =
            D.probedCellsInterval step₀ C_bef ops_B)
          (hdisj : Disjoint (D.probedCellsInterval step₀ C_bef ops_A \
            D.probedCellsInterval step₀ C_bef ops_B) mask)
          (hnot : j ∉ D.probedCellsInterval step₀ C_bef ops_A ∩
            D.probedCellsInterval step₀
              (mixMem C_bef (D.runInterval step₀ C_bef ops_A).2 mask) ops_B) :
          (D.runInterval step₀ C_bef ops_A).2 j =
            mixMem C_bef (D.runInterval step₀ C_bef ops_A).2 mask j :=
        (mixMem_eq_postMem_of_notMem_inter D step₀ C_bef ops_A mask _ (fun x hx => by
          obtain ⟨hxm, hxA⟩ := Finset.mem_inter.mp hx; by_contra hnxB
          exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxA, hnxB⟩) hxm)
          (by rwa [hSB_eq] at hnot)).symm
      exact (hrec hSB_eq₁ hdisj₁ hjI).trans ((congrFun hcm j).trans
        (hrec hSB_eq₂ hdisj₂ (show j ∉ I₂ from hI ▸ hjI)).symm)

open Classical in
/-- Under a disagreement bound `|(S_A ∩ S_B) ∩ {j | C_A j ≠ C_B j}| ≤ γ * m`, probe cap
`|S_B| ≤ m * t`, and `S_B ⊆ mask`, the 3-piece post-memory difference code has length at most
`2 * m * t + γ * m * w`. -/
theorem length_postMemDiffCode_le {Op : Type*} {Result : Op → Type} {cells w m : ℕ} {γ t : ℝ}
    (D : IndexedScheme Op Result cells w) (step₀ : ℕ) (C_bef : Mem cells w)
    (mask : Finset (Fin cells)) (ops_A ops_B : List Op)
    (hΔ_le :
      ((((D.probedCellsInterval step₀ C_bef ops_A ∩
          D.probedCellsInterval step₀ C_bef ops_B).filter fun j =>
          (D.runInterval step₀ C_bef ops_A).2 j ≠
            (D.runInterval step₀ C_bef ops_B).2 j).card : ℕ) : ℝ) ≤ γ * (m : ℝ))
    (hSB_cap : ((D.probedCellsInterval step₀ C_bef ops_B).card : ℝ) ≤ (m : ℝ) * t)
    (hsub : D.probedCellsInterval step₀ C_bef ops_B ⊆ mask) :
    ((postMemDiffCode D step₀ C_bef mask ops_A ops_B).length : ℝ) ≤
      2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) := by
  set C_A := (D.runInterval step₀ C_bef ops_A).2
  set C_mix := mixMem C_bef C_A mask
  obtain ⟨_, _, hSB_eq, hCB_on⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef C_A mask ops_B hsub
  have hΔ_eq :
      ((D.probedCellsInterval step₀ C_bef ops_A ∩
          D.probedCellsInterval step₀ C_mix ops_B).filter fun j =>
          C_A j ≠ (D.runInterval step₀ C_mix ops_B).2 j).card =
      ((D.probedCellsInterval step₀ C_bef ops_A ∩
          D.probedCellsInterval step₀ C_bef ops_B).filter fun j =>
          C_A j ≠ (D.runInterval step₀ C_bef ops_B).2 j).card := by
    rw [hSB_eq]; congr 1
    exact Finset.filter_congr fun j hj => by rw [hCB_on j (Finset.inter_subset_right hj)]
  have hI_le : (((D.probedCellsInterval step₀ C_bef ops_A ∩
      D.probedCellsInterval step₀ C_mix ops_B).card : ℕ) : ℝ) ≤ (m : ℝ) * t := by
    rw [hSB_eq]
    exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hSB_cap
  have hΔ_w : (((w * ((D.probedCellsInterval step₀ C_bef ops_A ∩
      D.probedCellsInterval step₀ C_mix ops_B).filter fun j =>
      C_A j ≠ (D.runInterval step₀ C_mix ops_B).2 j).card : ℕ) : ℝ)) ≤
      γ * (m : ℝ) * (w : ℝ) := by
    rw [hΔ_eq, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hΔ_le (Nat.cast_nonneg w)
  have hlenΔ :
      ∀ (S : Finset (Fin cells)) (f : Mem cells w), (encodeRestr S f).length = w * S.card :=
    fun S f => by rw [length_encodeRestr, card_bitVec, ← pow_mul, Nat.clog_pow _ _ Nat.one_lt_two]
  simp only [postMemDiffCode, List.length_append, length_encodeRestr_bool, hlenΔ, Nat.cast_add]
  linarith [hSB_eq ▸ hSB_cap]

/-- Single-segment probe-capped consistency on `HardKeyValSeed` ([LiLiangYuZhou2023], Definition 4.3
and Section 5.1, adapted with the deterministic `c = 1` probe cap `|S_A|, |S_B| ≤ m * t`). -/
@[expose] def IsSeedConsistent {U V n cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) (γ t : ℝ) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    Prop :=
  ∃ hB : B.card = m,
    IsCappedConsistent D_det (n + 3 * t₀) (D_det.runSeq (s.ops.take (n + 3 * t₀))).2 γ m t
      (elemSlice n 3 s.ops t₀ (t₀ + m)) (s.candidateOps t₀ m ht₀ B hB)

private def pkeyActive {U n : ℕ} (pk : Fin (2 * n) ↪ Fin U) (t₀ : ℕ) (ht : t₀ ≤ n) :
    Finset (Fin U) := Finset.univ.map (windowEmb pk t₀ ht)

private def pkeyDelEmb {U n : ℕ} (pk : Fin (2 * n) ↪ Fin U) (t₀ m : ℕ) (ht : t₀ + m ≤ n) :
    Fin m ↪ Fin U := segDeletedKeys pk (1 : Equiv.Perm (Fin n)) t₀ m ht

private def pkeyInsEmb {U n : ℕ} (pk : Fin (2 * n) ↪ Fin U) (t₀ r : ℕ) (ht : t₀ + r ≤ n) :
    Fin r ↪ Fin U := (offsetEmb (n + t₀) r (by omega)).trans pk

private theorem segInsertedKeys_eq_pkeyInsEmb {U V n t₀ r : ℕ} (s : HardKeyValSeed U V n)
    (ht : t₀ + r ≤ n) :
    segInsertedKeys s.keys t₀ r ht = pkeyInsEmb s.permKeyEmb t₀ r ht := by
  apply Function.Embedding.ext; intro j
  simp only [pkeyInsEmb, HardKeyValSeed.permKeyEmb, segInsertedKeys_apply,
    Function.Embedding.trans_apply, offsetEmb_apply, Equiv.coe_toEmbedding]
  rw [liftDelPerm_apply_ge s.delPerm (by omega) (by omega)]
  exact congrArg s.keys (Fin.ext (by dsimp; omega))

private theorem segDeletedKeys_eq_pkeyDelEmb {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n)
    (ht : t₀ + m ≤ n) :
    segDeletedKeys s.keys s.delPerm t₀ m ht = pkeyDelEmb s.permKeyEmb t₀ m ht := by
  apply Function.Embedding.ext; intro r
  simp only [pkeyDelEmb, HardKeyValSeed.permKeyEmb, segDeletedKeys_apply, Equiv.Perm.coe_one,
    id_eq, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  rw [liftDelPerm_apply_lt s.delPerm (by omega)]

private theorem insertedSet_eq_pkeyInsEmb {U V n t₀ r : ℕ} (s : HardKeyValSeed U V n)
    (ht : t₀ + r ≤ n) :
    s.insertedSet t₀ r ht = Finset.univ.image (pkeyInsEmb s.permKeyEmb t₀ r ht) := by
  rw [HardKeyValSeed.insertedSet, segInsertedKeys_eq_pkeyInsEmb]

private theorem pkeyActive_eq_image_offsetEmb {U n : ℕ} (pk : Fin (2 * n) ↪ Fin U) (t₀ : ℕ)
    (ht : t₀ ≤ n) :
    pkeyActive pk t₀ ht = Finset.univ.image ((offsetEmb t₀ n (by omega)).trans pk) := by
  ext u; simp [pkeyActive]

private theorem pkeyDelEmb_subset_pkeyActive {U n t₀ m : ℕ} (pk : Fin (2 * n) ↪ Fin U)
    (ht₀ : t₀ + m ≤ n) :
    Finset.univ.image (pkeyDelEmb pk t₀ m ht₀) ⊆ pkeyActive pk t₀ (Nat.le_of_add_right_le ht₀) := by
  intro u hu
  simp only [pkeyDelEmb, pkeyActive, Finset.mem_image, Finset.mem_map, Finset.mem_univ,
    true_and, segDeletedKeys_apply, windowEmb_apply, Equiv.Perm.coe_one, id_eq] at hu ⊢
  obtain ⟨r, rfl⟩ := hu
  exact ⟨⟨r.val, by have := r.isLt; omega⟩, rfl⟩

private theorem pkeyActive_slotPerm {U n t₀ m : ℕ} (ht₀ : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) (pk : Fin (2 * n) ↪ Fin U) :
    pkeyActive ((slotPerm t₀ m ht₀ α β).toEmbedding.trans pk) t₀ (Nat.le_of_add_right_le ht₀) =
      pkeyActive pk t₀ (Nat.le_of_add_right_le ht₀) := by
  rw [pkeyActive_eq_image_offsetEmb, pkeyActive_eq_image_offsetEmb]
  exact image_offsetEmb_perm_eq _ _ (slotPerm_mem_Ico t₀ m ht₀ α β
    (Or.inl fun _ => by omega) (Or.inr fun _ => by omega)) pk

private theorem pkeyDelEmb_slotPerm {U n t₀ m : ℕ} (ht₀ : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) (pk : Fin (2 * n) ↪ Fin U) :
    pkeyDelEmb ((slotPerm t₀ m ht₀ α β).toEmbedding.trans pk) t₀ m ht₀ =
      α.toEmbedding.trans (pkeyDelEmb pk t₀ m ht₀) :=
  Function.Embedding.ext fun r => by
    simp only [pkeyDelEmb, segDeletedKeys_apply, Equiv.Perm.coe_one, id_eq,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact congrArg pk (slotPerm_del t₀ m ht₀ α β r)

private theorem pkeyInsEmb_slotPerm {U n t₀ m : ℕ} (ht₀ : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) (pk : Fin (2 * n) ↪ Fin U) :
    pkeyInsEmb ((slotPerm t₀ m ht₀ α β).toEmbedding.trans pk) t₀ m ht₀ =
      β.toEmbedding.trans (pkeyInsEmb pk t₀ m ht₀) :=
  Function.Embedding.ext fun r => by
    simp only [pkeyInsEmb, Function.Embedding.trans_apply, offsetEmb_apply,
      Equiv.coe_toEmbedding]
    exact congrArg pk (slotPerm_ins t₀ m ht₀ α β r)

private theorem image_pkeyInsEmb_trans_perm {U n t₀ r : ℕ} (hr : t₀ + r ≤ n)
    (τ : Equiv.Perm (Fin U)) (pk : Fin (2 * n) ↪ Fin U) :
    Finset.univ.image (pkeyInsEmb (pk.trans τ.toEmbedding) t₀ r hr) =
      (Finset.univ.image (pkeyInsEmb pk t₀ r hr)).map τ.toEmbedding := by
  rw [Finset.map_eq_image, Finset.image_image]; rfl

open Classical in
/-- Joint `(seed, B)` distribution drawing `s` uniformly from `HardKeyValSeed U V n` and `B`
uniformly from a nonempty candidate pool `F s`. -/
noncomputable def innerPoolDist {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) (hne : ∀ s, (F s).Nonempty) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  (PMF.uniformOfFintype (HardKeyValSeed U V n)).bind fun s =>
    letI : Nonempty ↥(F s) := (hne s).to_subtype
    (PMF.uniformOfFintype ↥(F s)).map fun B => (s, B.val)

/-- A seed and candidate occur in the pool distribution exactly when the candidate belongs
to that seed's pool. -/
theorem mem_support_innerPoolDist_iff {U V n : ℕ} {hU : 2 * n ≤ U} {hV : 1 ≤ V}
    {F : HardKeyValSeed U V n → Finset (Finset (Fin U))} {hne : ∀ s, (F s).Nonempty}
    {sb : HardKeyValSeed U V n × Finset (Fin U)} :
    sb ∈ (innerPoolDist hU hV F hne).support ↔ sb.2 ∈ F sb.1 := by
  classical
  rcases sb with ⟨s, B⟩
  simp [innerPoolDist, Subtype.exists]

open Classical in
/-- Event probability under `innerPoolDist` when every pool `F s` has constant cardinality `C`. -/
theorem prob_innerPoolDist_eq {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) {C : ℕ}
    (hC : ∀ s, (F s).card = C) (hne : ∀ s, (F s).Nonempty)
    (ev : HardKeyValSeed U V n → Finset (Fin U) → Prop) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    (((innerPoolDist hU hV F hne).map fun sb => decide (ev sb.1 sb.2)) true).toReal =
      (C : ℝ)⁻¹ * ∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F s).filter (ev s)).card : ℝ) := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  rw [innerPoolDist, _root_.PMF.map_bind, PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : Nonempty ↥(F s) := (hne s).to_subtype
  rw [_root_.PMF.map_comp, PMF.map_apply_toReal]
  have hinner : (∑ b : ↥(F s),
      if true = decide (ev s b.val) then ((PMF.uniformOfFintype ↥(F s)) b).toReal else 0) =
      (C : ℝ)⁻¹ * (((F s).filter (ev s)).card : ℝ) := by
    simp only [PMF.uniformOfFintype_apply_toReal, Fintype.card_coe, hC s, true_eq_decide_iff]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1; norm_cast
    rw [Finset.card_filter, Finset.sum_coe_sort (F s) fun B => if ev s B then 1 else 0,
      Finset.card_filter]
  dsimp only [Function.comp_def]; rw [hinner]; ring

open Classical in
/-- Pointwise probability mass of `innerPoolDist` at `(s, B)`. -/
theorem toReal_innerPoolDist_apply {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) (hne : ∀ s, (F s).Nonempty)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    ((innerPoolDist hU hV F hne) (s, B)).toReal =
      if B ∈ F s then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / ((F s).card : ℝ)
      else 0 := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  rw [innerPoolDist, PMF.bind_apply_toReal, Finset.sum_eq_single s (fun s' _ hs' => by
    have : Nonempty ↥(F s') := (hne s').to_subtype
    simp [Ne.symm hs']) (by simp)]
  have : Nonempty ↥(F s) := (hne s).to_subtype
  rw [PMF.map_apply_toReal]
  split_ifs with hB
  · rw [Finset.sum_eq_single ⟨B, hB⟩
      (fun b _ hb => by simp [show B ≠ b.val from fun h => hb (Subtype.ext h.symm)]) (by simp)]
    simp [div_eq_mul_inv]
  · rw [Finset.sum_eq_zero fun b _ => by simp [show B ≠ b.val from fun h => hB (h ▸ b.property)],
      mul_zero]

private theorem innerTarget_mk_eq {U V n m g : ℕ} {c₁ c₂ : InnerKeyConfig U n m g}
    {kv₁ kv₂ : Fin U → Fin V} (hc : c₁ = c₂) (hv : ∀ u ∈ c₁.K ∪ c₁.B, kv₁ u = kv₂ u) :
    (⟨c₁, fun u => kv₁ u.val⟩ : InnerTarget U V n m g) = ⟨c₂, fun u => kv₂ u.val⟩ := by
  subst hc; exact congrArg (Sigma.mk c₁) (funext fun ⟨u, hu⟩ => hv u hu)

private theorem logb_card_innerTarget {U V n m g : ℕ} (hU : 4 * n ≤ U) (hV : 1 ≤ V)
    (hm_n : 2 * m ≤ n) (hg : g < m / 2) :
    Real.logb 2 (Fintype.card (InnerTarget U V n m g)) =
      Real.logb 2 (U.choose n) + Real.logb 2 (n.choose m) + Real.logb 2 ((U - n).choose m) +
        Real.logb 2 (m.choose g) + Real.logb 2 ((U - n - m).choose (m - g)) +
        ((n + m : ℕ) : ℝ) * Real.logb 2 V := by
  rw [card_innerTarget U V n m g]
  have hc {a b : ℕ} (h : b ≤ a) : (0 : ℝ) < (a.choose b : ℝ) := by exact_mod_cast Nat.choose_pos h
  have hc1 := hc (show n ≤ U by omega)
  have hc2 := hc (show m ≤ n by omega)
  have hc3 := hc (show m ≤ U - n by omega)
  have hc4 := hc (show g ≤ m by omega)
  have hc5 := hc (show m - g ≤ U - n - m by omega)
  have hcV : (0 : ℝ) < (V : ℝ) ^ (n + m) := pow_pos (by exact_mod_cast hV) _
  push_cast
  rw [Real.logb_mul (by positivity) hcV.ne', Real.logb_mul (by positivity) hc5.ne',
    Real.logb_mul (by positivity) hc4.ne', Real.logb_mul (by positivity) hc3.ne',
    Real.logb_mul hc1.ne' hc2.ne', Real.logb_pow]
  push_cast; ring

private theorem log_innerPool_budget_le {U V n m g w : ℕ} {γ R t pW : ℝ}
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm_n : 2 * m ≤ n) (hg : g < m / 2)
    (hγ : 0 < γ) (hm_lo : (n : ℝ) ^ (1 - γ / 2) ≤ (m : ℝ))
    (hbudget : R + 11 * (m : ℝ) + 6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
      (3 / 2) * γ * (m : ℝ) * Real.logb 2 U ≤ ((m : ℝ) / 2) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
    (hpW_pos : 0 < pW)
    (hineq : Real.logb 2 pW + Real.logb 2 (Fintype.card (InnerTarget U V n m g)) ≤
      Real.logb 2 (U.choose m) + Real.logb 2 (U.choose n) + ((n + m : ℕ) : ℝ) * Real.logb 2 V +
        R + Real.logb 2 ((n + m).choose m) + Real.logb 2 (n.choose m) +
        6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 11) :
    pW ≤ (U : ℝ) ^ (-γ * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hlog_tgt := logb_card_innerTarget hU hV hm_n hg
  have h_mg : (0 : ℝ) ≤ Real.logb 2 (m.choose g) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.choose_pos (by omega))
  have h_Um : Real.logb 2 (U.choose m) - Real.logb 2 ((U - n).choose m) ≤ (m : ℝ) :=
    logb_choose_sub_logb_choose_sub_le (by omega) (by omega)
  have h_Umg1 : Real.logb 2 ((U - m).choose (m - g)) -
      Real.logb 2 ((U - n - m).choose (m - g)) ≤ ((m - g : ℕ) : ℝ) := by
    simpa [Nat.sub_right_comm U m n] using
      logb_choose_sub_logb_choose_sub_le (U := U - m) (d := n) (k := m - g) (by omega) (by omega)
  have h_Umg2 : ((m - g : ℕ) : ℝ) * (Real.logb 2 U - 1 - Real.logb 2 m) ≤
      Real.logb 2 ((U - m).choose (m - g)) := by
    have hmg_pos : (0 : ℝ) < ((m - g : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - g by omega)
    have h2 : (U : ℝ) / (2 * (m : ℝ)) ≤ ((U - m : ℕ) : ℝ) / ((m - g : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hmg_pos]
      have hUm : (U : ℝ) ≤ 2 * ((U - m : ℕ) : ℝ) := by
        exact_mod_cast (show U ≤ 2 * (U - m) by omega)
      calc (U : ℝ) * ((m - g : ℕ) : ℝ) ≤ (2 * ((U - m : ℕ) : ℝ)) * (m : ℝ) := by
            gcongr; exact_mod_cast Nat.sub_le m g
        _ = ((U - m : ℕ) : ℝ) * (2 * (m : ℝ)) := by ring
    have hlog2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by norm_num) hm_pos.ne',
      Real.logb_self_eq_one one_lt_two] at hlog2
    exact (mul_le_mul_of_nonneg_left (by linarith only [hlog2]) (Nat.cast_nonneg (m - g))).trans
      (mul_logb_div_le_logb_choose (k := m - g) (N := U - m) (by omega) (by omega))
  have h_nm : Real.logb 2 ((n + m).choose m) ≤
      (m : ℝ) * Real.logb 2 n - (m : ℝ) * Real.logb 2 m + 3 * (m : ℝ) := by
    have h := logb_add_choose_le (n := n) (m := m) (by omega) (by omega)
    rw [Real.logb_div hn_pos.ne' hm_pos.ne'] at h; linarith only [h]
  have hlog_Um_ge : 0 ≤ Real.logb 2 U - 1 - Real.logb 2 m := by
    have hl := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show 2 * (m : ℝ) ≤ (U : ℝ) by exact_mod_cast (show 2 * m ≤ U by omega))
    rw [Real.logb_mul (by norm_num) hm_pos.ne', Real.logb_self_eq_one one_lt_two] at hl
    linarith only [hl]
  have hhalf_Umg : ((m : ℝ) / 2) * (Real.logb 2 U - 1 - Real.logb 2 m) ≤
      ((m - g : ℕ) : ℝ) * (Real.logb 2 U - 1 - Real.logb 2 m) :=
    mul_le_mul_of_nonneg_right
      ((div_le_iff₀ zero_lt_two).mpr (by exact_mod_cast (show m ≤ (m - g) * 2 by omega)))
      hlog_Um_ge
  have hm_logm : ((m : ℝ) / 2) * ((1 - γ / 2) * Real.logb 2 n) ≤ ((m : ℝ) / 2) * Real.logb 2 m := by
    have hl := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hn_pos _) hm_lo
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hl
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  rw [Real.logb_div hU_pos.ne' hn_pos.ne'] at hbudget
  have hγ_nU := mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le one_lt_two hn_pos (Nat.cast_le.mpr (show n ≤ U by omega)))
    (mul_pos hγ hm_pos).le
  have hγ_U := mul_nonneg (mul_pos hγ hm_pos).le
    (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (show 1 ≤ U by omega)))
  have hlog_pW : Real.logb 2 pW ≤ (-γ * (m : ℝ)) * Real.logb 2 U := by
    cast_linarith [hineq, hlog_tgt, h_mg, h_Um, h_Umg1, h_Umg2, hhalf_Umg, h_nm, hm_logm, hbudget,
      hγ_nU, hγ_U, show 2 ≤ m by omega, Nat.sub_le m g]
  rw [← Real.logb_rpow_eq_mul_logb_of_pos hU_pos] at hlog_pW
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_pW
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hpW_pos,
    Real.rpow_logb (by norm_num) (by norm_num) (Real.rpow_pos_of_pos hU_pos _)] at hrpow

/-- Equivariant candidate-pool specification over key embeddings `pk : Fin (2 * n) ↪ Fin U`. -/
private structure IsEquivPoolPk {U n : ℕ}
    (pool : (Fin (2 * n) ↪ Fin U) → Finset (Fin U)) (t₀ m P : ℕ) (ht₀ : t₀ + m ≤ n) : Prop where
  card_pool : ∀ pk, (pool pk).card = P
  ins_subset : ∀ pk, Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ⊆ pool pk
  disjoint_active : ∀ pk, Disjoint (pool pk) (pkeyActive pk t₀ (Nat.le_of_add_right_le ht₀))
  slot_inv : ∀ (α β : Equiv.Perm (Fin m)) pk,
    pool ((slotPerm t₀ m ht₀ α β).toEmbedding.trans pk) = pool pk
  univ_equiv : ∀ (τ : Equiv.Perm (Fin U)) pk,
    pool (pk.trans τ.toEmbedding) = (pool pk).map τ.toEmbedding

private def innerSlicePk {U n : ℕ} (pool : (Fin (2 * n) ↪ Fin U) → Finset (Fin U))
    (t₀ m g : ℕ) (ht₀ : t₀ + m ≤ n) (pk : Fin (2 * n) ↪ Fin U) : Finset (Finset (Fin U)) :=
  ((pool pk).powersetCard m).filter fun B =>
    (Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ∩ B).card = g

private abbrev InnerPoolΩ {U V n : ℕ} (pool : (Fin (2 * n) ↪ Fin U) → Finset (Fin U))
    (t₀ m g : ℕ) (ht₀ : t₀ + m ≤ n) :=
  Σ s : HardKeyValSeed U V n, ↥(innerSlicePk pool t₀ m g ht₀ s.permKeyEmb)

private abbrev InnerObs (m : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)

section InnerPool

variable {U V n t₀ m g P cells w : ℕ} {ht₀ : t₀ + m ≤ n}
  {pool : (Fin (2 * n) ↪ Fin U) → Finset (Fin U)}

private theorem card_innerSlicePk (hp : IsEquivPoolPk pool t₀ m P ht₀) (pk : Fin (2 * n) ↪ Fin U) :
    (innerSlicePk pool t₀ m g ht₀ pk).card = m.choose g * (P - m).choose (m - g) := by
  rw [innerSlicePk, card_inter_filter_powersetCard (hp.ins_subset pk)
    (by simp [Finset.card_image_of_injective _ (pkeyInsEmb pk t₀ m ht₀).injective]), hp.card_pool]

private def innerPoolCfg (hp : IsEquivPoolPk pool t₀ m P ht₀)
    (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) : InnerKeyConfig U n m g :=
  have hBm := Finset.mem_filter.mp ω.2.property
  have hBp := Finset.mem_powersetCard.mp hBm.1
  { K := pkeyActive ω.1.permKeyEmb t₀ (Nat.le_of_add_right_le ht₀)
    D := Finset.univ.image (pkeyDelEmb ω.1.permKeyEmb t₀ m ht₀)
    A := Finset.univ.image (pkeyInsEmb ω.1.permKeyEmb t₀ m ht₀)
    B := ω.2.val
    card_K := (Finset.card_map _).trans (Finset.card_fin n)
    D_sub := pkeyDelEmb_subset_pkeyActive ω.1.permKeyEmb ht₀
    card_D := (Finset.card_image_of_injective _ (pkeyDelEmb _ t₀ m ht₀).injective).trans
      (Finset.card_fin m)
    disj_AK := Finset.disjoint_of_subset_left (hp.ins_subset _) (hp.disjoint_active _)
    card_A := (Finset.card_image_of_injective _ (pkeyInsEmb _ t₀ m ht₀).injective).trans
      (Finset.card_fin m)
    disj_BK := Finset.disjoint_of_subset_left hBp.1 (hp.disjoint_active _)
    card_B := hBp.2
    card_inter := hBm.2 }

private noncomputable def innerPoolObs (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) : InnerObs m :=
  ((embSetPermEquiv (Fin U) m (segInsertedKeys ω.1.keys t₀ m ht₀)).2,
    (embSetPermEquiv (Fin U) m (segDeletedKeys ω.1.keys ω.1.delPerm t₀ m ht₀)).2)

private def innerPoolTarget (hp : IsEquivPoolPk pool t₀ m P ht₀)
    (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) : InnerTarget U V n m g :=
  ⟨innerPoolCfg hp ω, fun u => ω.1.kv u.val⟩

private theorem orderSubset_innerPoolCfg_D (hp : IsEquivPoolPk pool t₀ m P ht₀)
    (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) :
    orderSubset (innerPoolCfg hp ω).D (innerPoolCfg hp ω).card_D (innerPoolObs ω).2 =
      segDeletedKeys ω.1.keys ω.1.delPerm t₀ m ht₀ :=
  orderSubset_eq_of_embSetPermEquiv_fst (Subtype.ext (by
    rw [embSetPermEquiv_fst]; dsimp [innerPoolCfg]; rw [segDeletedKeys_eq_pkeyDelEmb]))

open Classical in
/-- Universe-permutation symmetry: over uniform `ω : InnerPoolΩ`, the marginal distribution of
`innerPoolCfg hp ω` on `InnerKeyConfig U n m g` is constant. -/
private theorem innerPool_cfg_const (hp : IsEquivPoolPk pool t₀ m P ht₀)
    [Nonempty (InnerPoolΩ (V := V) pool t₀ m g ht₀)] (c₁ c₂ : InnerKeyConfig U n m g) :
    (((PMF.uniformOfFintype (InnerPoolΩ (V := V) pool t₀ m g ht₀)).map
        (innerPoolCfg hp)) c₂).toReal =
      (((PMF.uniformOfFintype (InnerPoolΩ (V := V) pool t₀ m g ht₀)).map
        (innerPoolCfg hp)) c₁).toReal := by
  let Ω := InnerPoolΩ (V := V) pool t₀ m g ht₀
  obtain ⟨τ, rfl⟩ := exists_perm_innerKeyConfig c₁ c₂
  let unSeed (τ' : Equiv.Perm (Fin U)) (s : HardKeyValSeed U V n) : HardKeyValSeed U V n :=
    ⟨s.keys.trans τ'.toEmbedding, s.kv ∘ τ'.symm, s.delPerm⟩
  let eSeed : Equiv.Perm (HardKeyValSeed U V n) :=
    { toFun := unSeed τ, invFun := unSeed τ.symm
      left_inv := fun s => by ext i <;> simp [unSeed]
      right_inv := fun s => by ext i <;> simp [unSeed] }
  have hFs_u (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
      B ∈ innerSlicePk pool t₀ m g ht₀ s.permKeyEmb ↔
        τ.finsetCongr B ∈ innerSlicePk pool t₀ m g ht₀ (eSeed s).permKeyEmb := by
    change B ∈ innerSlicePk pool t₀ m g ht₀ s.permKeyEmb ↔
      B.map τ.toEmbedding ∈ innerSlicePk pool t₀ m g ht₀ (s.permKeyEmb.trans τ.toEmbedding)
    simp only [innerSlicePk, hp.univ_equiv, image_pkeyInsEmb_trans_perm, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.card_map, ← Finset.map_inter, Finset.map_subset_map]
  let eΩ : Ω ≃ Ω := Equiv.sigmaCongr eSeed fun s => τ.finsetCongr.subtypeEquiv (hFs_u s)
  let eCfg : InnerKeyConfig U n m g ≃ InnerKeyConfig U n m g :=
    { toFun := InnerKeyConfig.perm τ, invFun := InnerKeyConfig.perm τ.symm
      left_inv := fun c => by ext <;> simp [InnerKeyConfig.perm]
      right_inv := fun c => by ext <;> simp [InnerKeyConfig.perm] }
  refine PMF.toReal_map_apply_equiv (PMF.uniformOfFintype Ω) (innerPoolCfg hp) eΩ eCfg
    (fun _ => by simp [PMF.uniformOfFintype_apply]) (fun ⟨s, ⟨B, hB⟩⟩ => ?_) c₁
  change innerPoolCfg hp ⟨unSeed τ s, ⟨τ.finsetCongr B, (hFs_u s B).mp hB⟩⟩ = _
  refine InnerKeyConfig.ext ?_ ?_ ?_ rfl <;> ext x <;>
    simp [innerPoolCfg, eCfg, unSeed, InnerKeyConfig.perm, pkeyActive, pkeyDelEmb, pkeyInsEmb,
      HardKeyValSeed.permKeyEmb, ← Equiv.eq_symm_apply]

open Classical in
/-- Section 5.1 symmetry lemma: over uniform `ω : InnerPoolΩ`, the joint distribution of
`(innerPoolObs, innerPoolTarget)` is uniform on `InnerObs m × InnerTarget U V n m g` via
value swaps on `K ∪ B`, segment slot permutations, and universe permutations. -/
private theorem innerPool_obs_target_uniform (hV : 1 ≤ V) (hp : IsEquivPoolPk pool t₀ m P ht₀)
    [Nonempty (InnerPoolΩ (V := V) pool t₀ m g ht₀)] :
    let μ := PMF.uniformOfFintype (InnerPoolΩ (V := V) pool t₀ m g ht₀)
    ∀ ot, ((μ.map fun ω => (innerPoolObs ω, innerPoolTarget hp ω)) ot).toReal =
      (Fintype.card (InnerObs m × InnerTarget U V n m g) : ℝ)⁻¹ := by
  let Ω := InnerPoolΩ (V := V) pool t₀ m g ht₀
  let μ : PMF Ω := PMF.uniformOfFintype Ω
  let g_ot (ω : Ω) : InnerObs m × InnerTarget U V n m g := (innerPoolObs ω, innerPoolTarget hp ω)
  let q : PMF (InnerObs m × InnerTarget U V n m g) := μ.map g_ot
  have hμ_inv (e : Ω ≃ Ω) (ω : Ω) : (μ (e ω)).toReal = (μ ω).toReal := by
    simp [μ, PMF.uniformOfFintype_apply]
  have hval_eq (o₀ : InnerObs m) (c₀ : InnerKeyConfig U n m g) (v₁ v₂ : ↥(c₀.K ∪ c₀.B) → Fin V) :
      (q (o₀, ⟨c₀, v₂⟩)).toReal = (q (o₀, ⟨c₀, v₁⟩)).toReal := by
    let ψ (u : Fin U) : Equiv.Perm (Fin V) :=
      if hu : u ∈ c₀.K ∪ c₀.B then Equiv.swap (v₁ ⟨u, hu⟩) (v₂ ⟨u, hu⟩) else Equiv.refl _
    let fV : Ω → Ω := fun ⟨s, b⟩ => ⟨⟨s.keys, fun u => ψ u (s.kv u), s.delPerm⟩, b⟩
    have hfV_inv : Function.Involutive fV := fun ⟨⟨keys, kv, delPerm⟩, b⟩ => by
      have hkv : (fun u => ψ u (ψ u (kv u))) = kv :=
        funext fun u => by dsimp [ψ]; split_ifs <;> simp
      exact Sigma.ext (HardKeyValSeed.ext rfl hkv rfl) HEq.rfl
    let eβ₁ : (InnerObs m × InnerTarget U V n m g) ≃ (InnerObs m × InnerTarget U V n m g) :=
      Equiv.prodCongr (Equiv.refl _)
        (Equiv.sigmaCongrRight fun c => Equiv.piCongrRight fun u : ↥(c.K ∪ c.B) => ψ u.val)
    have hb : eβ₁ (o₀, ⟨c₀, v₁⟩) = (o₀, ⟨c₀, v₂⟩) := Prod.ext rfl
      (congrArg (Sigma.mk c₀) (funext fun ⟨u, hu⟩ => by
        change ψ u (v₁ ⟨u, hu⟩) = v₂ ⟨u, hu⟩
        simp only [ψ, hu, ↓reduceDIte, Equiv.swap_apply_left]))
    rw [← hb]
    exact PMF.toReal_map_apply_equiv μ g_ot hfV_inv.toPerm eβ₁ (hμ_inv _) (fun ⟨_, _⟩ => rfl) _
  have hslot_eq (o₁ o₂ : InnerObs m) (tgt : InnerTarget U V n m g) :
      (q (o₂, tgt)).toReal = (q (o₁, tgt)).toReal := by
    let α := o₂.2.trans o₁.2.symm
    let β := o₂.1.trans o₁.1.symm
    let coordinates := HardKeyValSeed.permKeyEquiv U V n
    let reorder := (((slotPerm t₀ m ht₀ α β).symm.embeddingCongr (Equiv.refl (Fin U))).prodCongr
      (Equiv.refl (Equiv.Perm (Fin n)))).prodCongr (Equiv.refl (Fin U → Fin V))
    let eSeed := (coordinates.trans reorder).trans coordinates.symm
    have hsl_pk (s : HardKeyValSeed U V n) :
        (eSeed s).permKeyEmb = (slotPerm t₀ m ht₀ α β).toEmbedding.trans s.permKeyEmb :=
      congrArg (fun ((pk, _), _) => pk) (coordinates.apply_symm_apply (reorder (coordinates s)))
    have hFs_sl (s : HardKeyValSeed U V n) :
        innerSlicePk pool t₀ m g ht₀ (eSeed s).permKeyEmb =
          innerSlicePk pool t₀ m g ht₀ s.permKeyEmb := by
      dsimp only [innerSlicePk]
      rw [hsl_pk, hp.slot_inv α β, pkeyInsEmb_slotPerm, image_perm_trans]
    let eΩ₂ : Ω ≃ Ω := Equiv.sigmaCongr eSeed fun s =>
      Equiv.subtypeEquivRight fun B => by rw [hFs_sl s]
    let eβ₂ : (InnerObs m × InnerTarget U V n m g) ≃ (InnerObs m × InnerTarget U V n m g) :=
      Equiv.prodCongr (Equiv.prodCongr (Equiv.mulRight β) (Equiv.mulRight α)) (Equiv.refl _)
    have hcomm : ∀ ω : Ω, g_ot (eΩ₂ ω) = eβ₂ (g_ot ω) := fun ⟨s, ⟨B, hB⟩⟩ => by
      have hc_eq : innerPoolCfg hp (eΩ₂ ⟨s, ⟨B, hB⟩⟩) = innerPoolCfg hp ⟨s, ⟨B, hB⟩⟩ := by
        refine InnerKeyConfig.ext ?_ ?_ ?_ rfl
        · change pkeyActive (eSeed s).permKeyEmb t₀ _ = pkeyActive s.permKeyEmb t₀ _
          rw [hsl_pk, pkeyActive_slotPerm]
        · change Finset.univ.image (pkeyDelEmb (eSeed s).permKeyEmb t₀ m ht₀) =
            Finset.univ.image (pkeyDelEmb s.permKeyEmb t₀ m ht₀)
          rw [hsl_pk, pkeyDelEmb_slotPerm, image_perm_trans]
        · change Finset.univ.image (pkeyInsEmb (eSeed s).permKeyEmb t₀ m ht₀) =
            Finset.univ.image (pkeyInsEmb s.permKeyEmb t₀ m ht₀)
          rw [hsl_pk, pkeyInsEmb_slotPerm, image_perm_trans]
      refine Prod.ext (Prod.ext ?_ ?_) (innerTarget_mk_eq hc_eq fun _ _ => rfl)
      · change (embSetPermEquiv (Fin U) m (segInsertedKeys (eSeed s).keys t₀ m ht₀)).2 =
          β.trans (embSetPermEquiv (Fin U) m (segInsertedKeys s.keys t₀ m ht₀)).2
        rw [segInsertedKeys_eq_pkeyInsEmb, segInsertedKeys_eq_pkeyInsEmb, hsl_pk,
          pkeyInsEmb_slotPerm, embSetPermEquiv_perm_trans]
      · change (embSetPermEquiv (Fin U) m
            (segDeletedKeys (eSeed s).keys (eSeed s).delPerm t₀ m ht₀)).2 =
          α.trans (embSetPermEquiv (Fin U) m (segDeletedKeys s.keys s.delPerm t₀ m ht₀)).2
        rw [segDeletedKeys_eq_pkeyDelEmb, segDeletedKeys_eq_pkeyDelEmb, hsl_pk,
          pkeyDelEmb_slotPerm, embSetPermEquiv_perm_trans]
    have hb : eβ₂ (o₁, tgt) = (o₂, tgt) :=
      Prod.ext (Prod.ext (Equiv.ext fun r => o₁.1.apply_symm_apply (o₂.1 r))
        (Equiv.ext fun r => o₁.2.apply_symm_apply (o₂.2 r))) rfl
    rw [← hb]
    exact PMF.toReal_map_apply_equiv μ g_ot eΩ₂ eβ₂ (hμ_inv _) hcomm _
  have hmul_cfg (o₀ : InnerObs m) (c₀ : InnerKeyConfig U n m g) (v₀ : ↥(c₀.K ∪ c₀.B) → Fin V) :
      ((Fintype.card (InnerObs m) * V ^ (n + m) : ℕ) : ℝ) * (q (o₀, ⟨c₀, v₀⟩)).toReal =
        ((μ.map (innerPoolCfg hp)) c₀).toReal := by
    have hmap_c : q.map (fun (_, ⟨c, _⟩) => c) = μ.map (innerPoolCfg hp) :=
      _root_.PMF.map_comp _ _ _
    rw [← hmap_c, PMF.map_apply_toReal q, Fintype.sum_prod_type]
    have hinner (o : InnerObs m) :
        (∑ cv : InnerTarget U V n m g, if c₀ = cv.1 then (q (o, cv)).toReal else 0) =
          (V ^ (n + m) : ℝ) * (q (o₀, ⟨c₀, v₀⟩)).toReal := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single c₀
        (fun c _ hc => Finset.sum_eq_zero fun _ _ => by simp only [hc.symm, ↓reduceIte])
        (fun h => (h (Finset.mem_univ c₀)).elim)]
      simp only [↓reduceIte, fun v => (hval_eq o c₀ v₀ v).trans (hslot_eq o₀ o _),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, Finset.card_union_of_disjoint c₀.disj_BK.symm, c₀.card_K, c₀.card_B,
        Nat.cast_pow]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, mul_assoc]
  have hpos_m : (0 : ℝ) < ((Fintype.card (InnerObs m) * V ^ (n + m) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    positivity
  exact PMF.toReal_eq_inv_card_of_const q fun ⟨o₁, ⟨c₁, v₁⟩⟩ ⟨o₂, ⟨c₂, v₂⟩⟩ =>
    mul_left_cancel₀ hpos_m.ne' ((hmul_cfg o₁ c₁ v₁).trans
      ((innerPool_cfg_const hp c₂ c₁).trans (hmul_cfg o₂ c₂ v₂).symm))

private abbrev innerOpsA (s : HardKeyValSeed U V n) (t₀ m : ℕ) : List (Dynamic.Op U) :=
  elemSlice n 3 s.ops t₀ (t₀ + m)

private noncomputable abbrev innerOpsB (hp : IsEquivPoolPk pool t₀ m P ht₀)
    (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) : List (Dynamic.Op U) :=
  ω.1.candidateOps t₀ m ht₀ (innerPoolCfg hp ω).B (innerPoolCfg hp ω).card_B

private abbrev innerPostMem (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (s : HardKeyValSeed U V n) (t₀ m : ℕ) : Mem cells w :=
  (D_det.runInterval (n + 3 * t₀) (memAt D_det s.ops (n + 3 * t₀)) (innerOpsA s t₀ m)).2

private noncomputable abbrev innerProbedPair
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (hp : IsEquivPoolPk pool t₀ m P ht₀)
    (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) : Finset (Fin cells) × Finset (Fin cells) :=
  let C_bef := memAt D_det ω.1.ops (n + 3 * t₀)
  let S_B := D_det.probedCellsInterval (n + 3 * t₀) C_bef (innerOpsB hp ω)
  (S_B, D_det.probedCellsInterval (n + 3 * t₀) C_bef (innerOpsA ω.1 t₀ m) \ S_B)

open Classical in
/-- Post-segment memory `C_A` decodes to the indicator dictionary on `(K \ D) ∪ A`. -/
private theorem decodeDict_segPostMem_eq
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (s : HardKeyValSeed U V n) :
    decodeDict D_det (n + 3 * (t₀ + m)) (innerPostMem D_det s t₀ m) =
      fun u => if u ∈ (pkeyActive s.permKeyEmb t₀ (Nat.le_of_add_right_le ht₀) \
          Finset.univ.image (pkeyDelEmb s.permKeyEmb t₀ m ht₀)) ∪
          Finset.univ.image (pkeyInsEmb s.permKeyEmb t₀ m ht₀)
        then some (s.kv u).val else none := by
  rw [innerPostMem, ← memAt_eq_runInterval_elemSlice D_det n 3 s.ops (Nat.le_add_right t₀ m)]
  have hd := s.decodeDict_memAt_modeOps true
    (by simpa [modeHorizon, modeStride, show n + 3 * n = 4 * n by ring] using hcorr) ht₀
  simp only [modeStride, HardKeyValSeed.modeOps, ↓reduceIte] at hd
  rw [hd]
  funext u
  refine if_congr ?_ rfl rfl
  rw [s.activeKeys_add ht₀]
  simp only [HardKeyValSeed.activeKeys, pkeyActive, segDeletedKeys_eq_pkeyDelEmb,
    insertedSet_eq_pkeyInsEmb]

open Classical in
private noncomputable def innerDeletionPassSet
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (hp : IsEquivPoolPk pool t₀ m P ht₀) (mask : Finset (Fin cells))
    (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) : Finset (Finset (Fin U)) :=
  let c := innerPoolCfg hp ω
  let C_mix := mixMem (memAt D_det ω.1.ops (n + 3 * t₀)) (innerPostMem D_det ω.1 t₀ m) mask
  ((Finset.univ : Finset (Fin U)).powersetCard m).filter fun D_c =>
    ∃ hD : D_c.card = m, passesDeletionTest D_det (n + 3 * t₀) C_mix mask c.B c.card_B
      (innerPoolObs ω).1 (innerPoolObs ω).2 ω.1.kv D_c hD

open Classical in
/-- Deletion-test pass-set characterization: the true deleted set `D` passes, at most
`(n + m).choose m` candidates pass, and replaying `innerOpsB` on `C_mix` recovers every
deleted key's value. -/
private theorem innerDeletionPassSet_spec
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (hp : IsEquivPoolPk pool t₀ m P ht₀) (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀)
    (mask : Finset (Fin cells)) (hmask : (innerProbedPair D_det hp ω).1 ⊆ mask) :
    let c := innerPoolCfg hp ω
    let C_mix := mixMem (memAt D_det ω.1.ops (n + 3 * t₀)) (innerPostMem D_det ω.1 t₀ m) mask
    c.D ∈ innerDeletionPassSet D_det hp mask ω ∧
      (innerDeletionPassSet D_det hp mask ω).card ≤ (n + m).choose m ∧
      ∀ r : Fin m,
        queryOutAt (D_det.runInterval (n + 3 * t₀) C_mix (innerOpsB hp ω)).1 r.val =
          some (ω.1.kv (orderSubset c.D c.card_D (innerPoolObs ω).2 r)).val := by
  dsimp only
  set c := innerPoolCfg hp ω
  have hst₀ : ((Dynamic.spec U V n).run (Dictionary.empty U) (ω.1.ops.take (n + 3 * t₀))).1 =
      fun u => if u ∈ c.K then some (ω.1.kv u).val else none :=
    (ω.1.run_take_ops_fst (Nat.le_of_add_right_le ht₀)).trans
      (ω.1.windowDict_eq_ite (Nat.le_of_add_right_le ht₀))
  have hvh_b : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
      (ω.1.ops.take (n + 3 * t₀)) :=
    ω.1.validHistory_take_modeOps true (Nat.le_of_add_right_le ht₀)
  have hlen_b : (ω.1.ops.take (n + 3 * t₀)).length = n + 3 * t₀ :=
    ω.1.length_take_modeOps true (Nat.le_of_add_right_le ht₀)
  have hdom_b : Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U)
      (ω.1.ops.take (n + 3 * t₀))).1 = c.K := hst₀ ▸ dom_ite_eq _ _
  have hK_le : (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U)
      (ω.1.ops.take (n + 3 * t₀))).1).card ≤ n := (hdom_b ▸ c.card_K).le
  have hopsB : innerOpsB hp ω =
      candidateQueryDeleteInsertOps (orderSubset c.D c.card_D (innerPoolObs ω).2)
        (orderSubset c.B c.card_B (innerPoolObs ω).1) ω.1.kv := by
    rw [innerOpsB, HardKeyValSeed.candidateOps_eq, orderSubset_innerPoolCfg_D hp ω]; rfl
  rw [innerProbedPair, hopsB] at hmask
  rw [hopsB]
  obtain ⟨hpass_D, hq_D⟩ := passesDeletionTest_and_queryOutAt_eq hcorr hlen_b ht₀ hvh_b hK_le
    c.card_B c.card_D (hdom_b.symm ▸ c.D_sub) (hdom_b.symm ▸ c.disj_BK)
    (fun u hu => by rw [congrFun hst₀ u, ite_eq_left (hdom_b ▸ hu)]) hmask
  have hsub_KB : innerDeletionPassSet D_det hp mask ω ⊆ (c.K ∪ c.B).powersetCard m :=
    fun D_c hDc => by
      simp only [innerDeletionPassSet, Finset.mem_filter, Finset.mem_powersetCard] at hDc ⊢
      obtain ⟨⟨_, hDc_m⟩, _, hpc⟩ := hDc
      exact ⟨hdom_b ▸ subset_union_of_passesDeletionTest hcorr hlen_b ht₀ hvh_b hK_le
        c.card_B hDc_m hpc, hDc_m⟩
  have hcard_KB : (c.K ∪ c.B).card = n + m := by
    rw [Finset.card_union_of_disjoint c.disj_BK.symm, c.card_K, c.card_B]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.card_D⟩,
      ⟨c.card_D, hpass_D⟩⟩,
    (Finset.card_le_card hsub_KB).trans_eq (by rw [Finset.card_powersetCard, hcard_KB]), hq_D⟩

open Classical in
/-- Seven-part prefix-free encoding of `(K, D, A, B, kv|_{K ∪ B})` given `(π, σ)` in Section 5.1
([LiLiangYuZhou2023], Steps 1–6, pp. 22–23): `(B, kv|_B, C_mix, enc_sep, D ∈ F_pass,
postMemDiffCode, A ∈ powersetCard m K_after)`. -/
private noncomputable def innerPoolMsg
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (hp : IsEquivPoolPk pool t₀ m P ht₀)
    (enc_sep : Finset (Fin cells) × Finset (Fin cells) → List Bool)
    (sep : List Bool → Fin cells → Bool)
    (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) : List Bool :=
  let c := innerPoolCfg hp ω
  let C_bef := memAt D_det ω.1.ops (n + 3 * t₀)
  let m₄ := enc_sep (innerProbedPair D_det hp ω)
  let mask := sepSet sep m₄
  let C_mix := mixMem C_bef (innerPostMem D_det ω.1 t₀ m) mask
  let K_after := Dictionary.dom (decodeDict D_det (n + 3 * (t₀ + m)) (innerPostMem D_det ω.1 t₀ m))
  encodeMemFinset ((Finset.univ : Finset (Fin U)).powersetCard m) (U.choose m) c.B ++
    (encodeRestr c.B ω.1.kv ++
      (encodeFintype C_mix ++
        (m₄ ++
          (encodeMemFinset (innerDeletionPassSet D_det hp mask ω) ((n + m).choose m) c.D ++
            (postMemDiffCode D_det (n + 3 * t₀) C_bef mask (innerOpsA ω.1 t₀ m) (innerOpsB hp ω) ++
              encodeMemFinset (K_after.powersetCard m) (n.choose m) c.A)))))

open Classical in
/-- Section 5.1 Steps 1–6 unique decoding: given equal observations `(π, σ)`, a prefix relation
`innerPoolMsg ω₁ <+: innerPoolMsg ω₂` determines `innerPoolTarget ω₁ = innerPoolTarget ω₂`. -/
private theorem innerPoolMsg_prefix_imp_target
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (hp : IsEquivPoolPk pool t₀ m P ht₀)
    {enc_sep : Finset (Fin cells) × Finset (Fin cells) → List Bool}
    {sep : List Bool → Fin cells → Bool}
    (hpf_sep : IsPrefixFree (Set.range enc_sep))
    (hsep_corr : ∀ S₁ S₂ : Finset (Fin cells), Disjoint S₁ S₂ →
      (∀ x ∈ S₁, sep (enc_sep (S₁, S₂)) x = true) ∧
      (∀ x ∈ S₂, sep (enc_sep (S₁, S₂)) x = false))
    {ω₁ ω₂ : InnerPoolΩ (V := V) pool t₀ m g ht₀}
    (hobs : innerPoolObs ω₁ = innerPoolObs ω₂)
    (hp_all : innerPoolMsg D_det hp enc_sep sep ω₁ <+: innerPoolMsg D_det hp enc_sep sep ω₂) :
    innerPoolTarget hp ω₁ = innerPoolTarget hp ω₂ := by
  dsimp only [innerPoolMsg] at hp_all
  set c₁ := innerPoolCfg hp ω₁
  set c₂ := innerPoolCfg hp ω₂
  let mask (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) :=
    sepSet sep (enc_sep (innerProbedPair D_det hp ω))
  let K_after (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) :=
    Dictionary.dom (decodeDict D_det (n + 3 * (t₀ + m)) (innerPostMem D_det ω.1 t₀ m))
  have hmask_prop (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) :
      (innerProbedPair D_det hp ω).1 ⊆ mask ω ∧ Disjoint (innerProbedPair D_det hp ω).2 (mask ω) :=
    let hs := hsep_corr _ _ Finset.disjoint_sdiff
    subset_sepSet_and_disjoint hs.1 hs.2
  have hπ : (innerPoolObs ω₁).1 = (innerPoolObs ω₂).1 := congrArg Prod.fst hobs
  have hσ : (innerPoolObs ω₁).2 = (innerPoolObs ω₂).2 := congrArg Prod.snd hobs
  obtain ⟨hm₁, hp2⟩ := prefix_append_of_length_eq (by simp [length_encodeMemFinset]) hp_all
  obtain ⟨hm₂, hp3⟩ := prefix_append_of_length_eq
    (by simp [length_encodeRestr, c₁.card_B, c₂.card_B]) hp2
  obtain ⟨hm₃, hp4⟩ := prefix_append_of_length_eq (by simp [length_encodeFintype]) hp3
  obtain ⟨hm₄, hp5⟩ := prefix_append_of_isPrefixFree hpf_sep ⟨_, rfl⟩ ⟨_, rfl⟩ hp4
  obtain ⟨hm₅, hp6⟩ := prefix_append_of_length_eq (by simp [length_encodeMemFinset]) hp5
  have hB : c₁.B = c₂.B := encodeMemFinset_inj
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c₁.card_B⟩)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c₂.card_B⟩) (by simp) hm₁
  have hkvB : ∀ x ∈ c₁.B, ω₁.1.kv x = ω₂.1.kv x := encodeRestr_inj hB hm₂
  have hcm : mixMem (memAt D_det ω₁.1.ops (n + 3 * t₀)) (innerPostMem D_det ω₁.1 t₀ m) (mask ω₁) =
      mixMem (memAt D_det ω₂.1.ops (n + 3 * t₀)) (innerPostMem D_det ω₂.1 t₀ m) (mask ω₂) :=
    encodeFintype_injective hm₃
  have hmask_eq : mask ω₁ = mask ω₂ := congrArg (sepSet sep) hm₄
  have hcand {D₁ D₂ : Finset (Fin U)} (hD₁ : D₁.card = m) (hD₂ : D₂.card = m) (hDeq : D₁ = D₂) :
      candidateQueryDeleteInsertOps (orderSubset D₁ hD₁ (innerPoolObs ω₁).2)
        (orderSubset c₁.B c₁.card_B (innerPoolObs ω₁).1) ω₁.1.kv =
      candidateQueryDeleteInsertOps (orderSubset D₂ hD₂ (innerPoolObs ω₂).2)
        (orderSubset c₂.B c₂.card_B (innerPoolObs ω₂).1) ω₂.1.kv := by
    rw [candidateQueryDeleteInsertOps_congr _ c₁.card_B _ hkvB,
      orderSubset_congr hDeq hσ, orderSubset_congr hB hπ]
  have hF_eq : innerDeletionPassSet D_det hp (mask ω₁) ω₁ =
      innerDeletionPassSet D_det hp (mask ω₂) ω₂ := by
    ext D_c
    simp only [innerDeletionPassSet, Finset.mem_filter]
    refine and_congr_right fun _ => exists_congr fun hD => ?_
    simp only [passesDeletionTest]
    rw [hcand hD hD rfl, hcm, hmask_eq]
  obtain ⟨hD₁, hFcard₁, hq₁_all⟩ := innerDeletionPassSet_spec hcorr hp ω₁ (mask ω₁)
    (hmask_prop ω₁).1
  obtain ⟨hD₂, _, hq₂_all⟩ := innerDeletionPassSet_spec hcorr hp ω₂ (mask ω₂) (hmask_prop ω₂).1
  have hD : c₁.D = c₂.D :=
    encodeMemFinset_inj hD₁ (hF_eq ▸ hD₂) hFcard₁ (by simpa only [mask, hF_eq] using hm₅)
  have hopsB : innerOpsB hp ω₁ = innerOpsB hp ω₂ := by
    rw [innerOpsB, innerOpsB, HardKeyValSeed.candidateOps_eq, HardKeyValSeed.candidateOps_eq,
      ← orderSubset_innerPoolCfg_D hp ω₁, ← orderSubset_innerPoolCfg_D hp ω₂]
    exact hcand c₁.card_D c₂.card_D hD
  obtain ⟨_, hp9, _, hCA⟩ := postMemDiffCode_prefix_imp D_det (n + 3 * t₀) hcm hopsB
    (hmask_prop ω₁).1 (hmask_prop ω₂).1 (hmask_prop ω₁).2 (hmask_prop ω₂).2 hp6
  have hm₉ := hp9.eq_of_length (by simp only [length_encodeMemFinset])
  have hKa_eq : K_after ω₁ = K_after ω₂ :=
    congrArg (fun C => Dictionary.dom (decodeDict D_det (n + 3 * (t₀ + m)) C)) hCA
  have hKa_prop (ω : InnerPoolΩ (V := V) pool t₀ m g ht₀) :
      let c := innerPoolCfg hp ω
      c.A ∈ (K_after ω).powersetCard m ∧ ((K_after ω).powersetCard m).card ≤ n.choose m ∧
        c.K = (K_after ω \ c.A) ∪ c.D := by
    set c := innerPoolCfg hp ω
    have hKa : K_after ω = (c.K \ c.D) ∪ c.A := by
      dsimp only [K_after]; rw [decodeDict_segPostMem_eq (ht₀ := ht₀) hcorr ω.1, dom_ite_eq]; rfl
    have hdisj : Disjoint (c.K \ c.D) c.A :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset c.disj_AK.symm
    have hKa_card : (K_after ω).card = n := by
      rw [hKa, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset c.D_sub,
        c.card_K, c.card_D, c.card_A,
        Nat.sub_add_cancel
          (c.card_D.symm.trans_le ((Finset.card_le_card c.D_sub).trans_eq c.card_K))]
    exact ⟨Finset.mem_powersetCard.mpr ⟨hKa ▸ Finset.subset_union_right, c.card_A⟩,
      by rw [Finset.card_powersetCard, hKa_card],
      by rw [hKa, Finset.union_sdiff_cancel_right hdisj, Finset.sdiff_union_of_subset c.D_sub]⟩
  obtain ⟨hA₁, hKcard₁, hKeq₁⟩ := hKa_prop ω₁
  obtain ⟨hA₂, _, hKeq₂⟩ := hKa_prop ω₂
  have hA : c₁.A = c₂.A :=
    encodeMemFinset_inj hA₁ (by rwa [hKa_eq]) hKcard₁ (by simpa only [K_after, hKa_eq] using hm₉)
  have hK : c₁.K = c₂.K := by rw [hKeq₁, hKeq₂, hKa_eq, hA, hD]
  have hcfg : c₁ = c₂ := InnerKeyConfig.ext hK hD hA hB
  refine innerTarget_mk_eq hcfg fun u hu => ?_
  by_cases huB : u ∈ c₁.B
  · exact hkvB u huB
  · have huK : u ∈ c₁.K := (Finset.mem_union.mp hu).resolve_right huB
    by_cases huD : u ∈ c₁.D
    · obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp (by rwa [Finset.image_orderSubset] :
        u ∈ Finset.univ.image (orderSubset c₁.D c₁.card_D (innerPoolObs ω₁).2))
      have hq₂ := hq₂_all r₁
      rw [← orderSubset_congr (h₁ := c₁.card_D) hD hσ, ← hcm, ← hopsB] at hq₂
      exact Fin.ext (Option.some.inj ((hq₁_all r₁).symm.trans hq₂))
    · have hdec := congrFun (congrArg (decodeDict D_det (n + 3 * (t₀ + m))) hCA) u
      rw [decodeDict_segPostMem_eq (ht₀ := ht₀) hcorr ω₁.1,
        decodeDict_segPostMem_eq (ht₀ := ht₀) hcorr ω₂.1] at hdec
      have hmem₁ : u ∈ (c₁.K \ c₁.D) ∪ c₁.A :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huK, huD⟩)
      have hmem₂ : u ∈ (c₂.K \ c₂.D) ∪ c₂.A := hcfg ▸ hmem₁
      simp only [c₁, c₂, innerPoolCfg] at hmem₁ hmem₂
      simp only [hmem₁, hmem₂, ↓reduceIte, Option.some.injEq] at hdec
      exact Fin.ext hdec

open Classical in
/-- Section 5.2 expected code-length upper bound for `innerPoolMsg` over a distribution `p`
supported on capped-consistent `(seed, B)` outcomes. -/
private theorem expected_length_innerPoolMsg_le {γ R t : ℝ}
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm_n : 2 * m ≤ n)
    (hspace : ((cells * w : ℕ) : ℝ) ≤ Real.logb 2 (U.choose n) + (n : ℝ) * Real.logb 2 V + R)
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (hp : IsEquivPoolPk pool t₀ m P ht₀) (p : PMF (InnerPoolΩ (V := V) pool t₀ m g ht₀))
    (hp_supp : ∀ ω ∈ p.support,
      IsCappedConsistent D_det (n + 3 * t₀) (memAt D_det ω.1.ops (n + 3 * t₀)) γ m t
        (innerOpsA ω.1 t₀ m) (innerOpsB hp ω))
    {enc_sep : Finset (Fin cells) × Finset (Fin cells) → List Bool}
    {sep : List Bool → Fin cells → Bool}
    (hsep_corr : ∀ S₁ S₂ : Finset (Fin cells), Disjoint S₁ S₂ →
      (∀ x ∈ S₁, sep (enc_sep (S₁, S₂)) x = true) ∧
      (∀ x ∈ S₂, sep (enc_sep (S₁, S₂)) x = false))
    (hsep_len : ∑ ω, (p ω).toReal * ((enc_sep (innerProbedPair D_det hp ω)).length : ℝ) ≤
      2 * (∑ ω, (p ω).toReal *
        (((innerProbedPair D_det hp ω).1.card + (innerProbedPair D_det hp ω).2.card : ℕ) : ℝ)) +
        7) :
    ∑ ω, (p ω).toReal * ((innerPoolMsg D_det hp enc_sep sep ω).length : ℝ) ≤
      Real.logb 2 (U.choose m) + Real.logb 2 (U.choose n) + ((n + m : ℕ) : ℝ) * Real.logb 2 V +
        R + Real.logb 2 ((n + m).choose m) + Real.logb 2 (n.choose m) +
        6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 11 := by
  have hsep_exp : ∑ ω, (p ω).toReal * ((enc_sep (innerProbedPair D_det hp ω)).length : ℝ) ≤
      4 * (m : ℝ) * t + 7 := by
    have hcard : ∑ ω, (p ω).toReal *
        (((innerProbedPair D_det hp ω).1.card + (innerProbedPair D_det hp ω).2.card : ℕ) : ℝ) ≤
        2 * (m : ℝ) * t := by
      refine PMF.sum_toReal_mul_le_of_support p fun ω hω => ?_
      obtain ⟨_, hSA_c, hSB_c⟩ := hp_supp ω hω
      cast_linarith [show (innerProbedPair D_det hp ω).2.card ≤
          (D_det.probedCellsInterval (n + 3 * t₀) (memAt D_det ω.1.ops (n + 3 * t₀))
            (innerOpsA ω.1 t₀ m)).card from Finset.card_le_card Finset.sdiff_subset,
        hSA_c, hSB_c]
    linarith only [hsep_len, hcard]
  set C_const := Real.logb 2 (U.choose m) + (m : ℝ) * Real.logb 2 V + ((cells * w : ℕ) : ℝ) +
    Real.logb 2 ((n + m).choose m) + Real.logb 2 (n.choose m) +
    2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 4
  have hclog_Um := (clog_two_lt_logb_add_one (Nat.choose_pos (show m ≤ U by omega))).le
  have hclog_nm := (clog_two_lt_logb_add_one (Nat.choose_pos (Nat.le_add_left m n))).le
  have hclog_n := (clog_two_lt_logb_add_one (Nat.choose_pos (show m ≤ n by omega))).le
  have hpt : ∑ ω, (p ω).toReal * ((innerPoolMsg D_det hp enc_sep sep ω).length : ℝ) ≤
      ∑ ω, (p ω).toReal * (C_const + ((enc_sep (innerProbedPair D_det hp ω)).length : ℝ)) := by
    refine PMF.sum_toReal_mul_mono_support p fun ω hω => ?_
    set mask := sepSet sep (enc_sep (innerProbedPair D_det hp ω))
    have hm2 : ((encodeRestr (innerPoolCfg hp ω).B ω.1.kv).length : ℝ) ≤
        (m : ℝ) * Real.logb 2 V + 1 := by
      simpa only [length_encodeRestr, Fintype.card_fin, (innerPoolCfg hp ω).card_B, Nat.cast_pow,
        Real.logb_pow] using (clog_two_lt_logb_add_one (pow_pos (by omega : 0 < V) m)).le
    have hm3 : ((encodeFintype (mixMem (memAt D_det ω.1.ops (n + 3 * t₀))
        (innerPostMem D_det ω.1 t₀ m) mask)).length : ℝ) = ((cells * w : ℕ) : ℝ) := by
      simp only [length_encodeFintype, card_mem, ← pow_mul, Nat.clog_pow _ _ Nat.one_lt_two,
        mul_comm]
    have hs := hsep_corr _ _ (Finset.disjoint_sdiff :
      Disjoint (innerProbedPair D_det hp ω).1 (innerProbedPair D_det hp ω).2)
    have hmdiff := length_postMemDiffCode_le D_det (n + 3 * t₀) (memAt D_det ω.1.ops (n + 3 * t₀))
      mask (innerOpsA ω.1 t₀ m) (innerOpsB hp ω) (hp_supp ω hω).1 (hp_supp ω hω).2.2
      (subset_sepSet_and_disjoint hs.1 hs.2).1
    simp only [innerPoolMsg, List.length_append, length_encodeMemFinset, Nat.cast_add]
    dsimp only [C_const] at hm2 hm3 hmdiff ⊢
    linarith only [hm2, hm3, hmdiff, hclog_Um, hclog_nm, hclog_n]
  simp only [mul_add, Finset.sum_add_distrib, PMF.sum_toReal_mul_const] at hpt
  rw [Nat.cast_add]; dsimp only [C_const] at hpt
  linarith only [hpt, hspace, hsep_exp]

private theorem nonempty_pool_eq (hg_le : g ≤ m) (hP_ge : 2 * m - g ≤ P)
    (hp : IsEquivPoolPk pool t₀ m P ht₀) (pk : Fin (2 * n) ↪ Fin U) :
    (innerSlicePk pool t₀ m g ht₀ pk).Nonempty := by
  rw [← Finset.card_pos, card_innerSlicePk hp]
  exact mul_pos (Nat.choose_pos hg_le) (Nat.choose_pos (by omega))

private theorem nonempty_pool_lt (hm : 2 ≤ m) (hP_ge : 2 * m ≤ P)
    (hp : IsEquivPoolPk pool t₀ m P ht₀) (pk : Fin (2 * n) ↪ Fin U) :
    (((pool pk).powersetCard m).filter fun B =>
      (Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ∩ B).card < m / 2).Nonempty := by
  obtain ⟨B, hB⟩ := nonempty_pool_eq (g := 0) (Nat.zero_le m) (by omega) hp pk
  exact ⟨B, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1,
    by rw [(Finset.mem_filter.mp hB).2]; omega⟩⟩

end InnerPool

open Classical in
/-- Generic `< m / 2` intersection aggregation over `innerPoolDist`: if an event `ev` has
probability at most `Bnd` on every fixed-intersection slice `|A ∩ B| = g` (`g < m / 2`) of
`(pool s).powersetCard m` (`(pool s).card = P_size ≥ 2 * m`, `A ⊆ pool s`), then `ev` has
probability at most `Bnd` on the `< m / 2` pool and expected count at most `C(P_size, m) * Bnd`. -/
theorem prob_and_expect_innerPoolDist_lt_half_le {U V n t₀ m P_size : ℕ} {Bnd : ℝ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (ht₀ : t₀ + m ≤ n)
    (hP_ge : 2 * m ≤ P_size) (hBnd_nn : 0 ≤ Bnd)
    (pool : HardKeyValSeed U V n → Finset (Fin U))
    (hcard_pool : ∀ s, (pool s).card = P_size)
    (hA_pool : ∀ s, s.insertedSet t₀ m ht₀ ⊆ pool s)
    (ev : HardKeyValSeed U V n → Finset (Fin U) → Prop)
    (hprob_eq : ∀ g (_hg : g < m / 2)
      (hne_g : ∀ s, (((pool s).powersetCard m).filter
        fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g).Nonempty),
      (((innerPoolDist hU hV
        (fun s => ((pool s).powersetCard m).filter
          fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g) hne_g).map
          fun sb => decide (ev sb.1 sb.2)) true).toReal ≤ Bnd) :
    let F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
      ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    ∀ hne : ∀ s, (F_lt s).Nonempty,
      (((innerPoolDist hU hV F_lt hne).map fun sb => decide (ev sb.1 sb.2)) true).toReal ≤ Bnd ∧
      (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F_lt s).filter (ev s)).card : ℝ)) ≤ (P_size.choose m : ℝ) * Bnd := by
  dsimp only; intro hne
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  set F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
    ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
  let Fg (g : ℕ) (s : HardKeyValSeed U V n) : Finset (Finset (Fin U)) :=
    ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
  let cg (g : ℕ) : ℕ := m.choose g * (P_size - m).choose (m - g)
  have hFg_card (g : ℕ) (s : HardKeyValSeed U V n) : (Fg g s).card = cg g := by
    rw [card_inter_filter_powersetCard (hA_pool s)
      (by simp [HardKeyValSeed.insertedSet,
        Finset.card_image_of_injective _ (segInsertedKeys s.keys t₀ m ht₀).injective]), hcard_pool]
  have hFlt_biUnion (s : HardKeyValSeed U V n) :
      F_lt s = (Finset.range (m / 2)).biUnion fun g => Fg g s := by
    ext B; simp only [F_lt, Fg, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨hB, hlt⟩ => ⟨_, hlt, hB, rfl⟩, fun ⟨_, hg, hB, heq⟩ => ⟨hB, heq ▸ hg⟩⟩
  have hdisj_g (s : HardKeyValSeed U V n) :
      ((Finset.range (m / 2) : Set ℕ)).PairwiseDisjoint (fun g => Fg g s) :=
    fun _ _ _ _ hne_g => Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      hne_g ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  let clt : ℕ := ∑ g ∈ Finset.range (m / 2), cg g
  have hcard_Flt (s : HardKeyValSeed U V n) : (F_lt s).card = clt :=
    (congrArg Finset.card (hFlt_biUnion s)).trans
      ((Finset.card_biUnion (hdisj_g s)).trans (Finset.sum_congr rfl fun g _ => hFg_card g s))
  obtain ⟨s₀⟩ := ‹Nonempty (HardKeyValSeed U V n)›
  have hclt_pos : (0 : ℝ) < (clt : ℝ) :=
    hcard_Flt s₀ ▸ Nat.cast_pos.mpr (Finset.card_pos.mpr (hne s₀))
  have hclt_le : (clt : ℝ) ≤ (P_size.choose m : ℝ) := by
    rw [← hcard_Flt s₀]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_powersetCard, hcard_pool])
  have hexp_g (g : ℕ) (hg : g ∈ Finset.range (m / 2)) :
      (∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((Fg g s).filter (ev s)).card : ℝ)) ≤ (cg g : ℝ) * Bnd := by
    have hg_lt : g < m / 2 := Finset.mem_range.mp hg
    have hne_g (s : HardKeyValSeed U V n) : (Fg g s).Nonempty :=
      Finset.card_pos.mp (hFg_card g s ▸ mul_pos (Nat.choose_pos (by omega))
        (Nat.choose_pos (by omega)))
    have h1 := hprob_eq g hg_lt hne_g
    rw [prob_innerPoolDist_eq hU hV (Fg g) (hFg_card g) hne_g] at h1
    exact (inv_mul_le_iff₀
      (hFg_card g s₀ ▸ Nat.cast_pos.mpr (Finset.card_pos.mpr (hne_g s₀)))).mp h1
  have hexp_lt :
      (∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F_lt s).filter (ev s)).card : ℝ)) ≤ (clt : ℝ) * Bnd := by
    have hdecomp (s : HardKeyValSeed U V n) :
        (((F_lt s).filter (ev s)).card : ℝ) =
          ∑ g ∈ Finset.range (m / 2), (((Fg g s).filter (ev s)).card : ℝ) := by
      rw [hFlt_biUnion s, Finset.filter_biUnion]
      exact_mod_cast Finset.card_biUnion fun g₁ hg₁ g₂ hg₂ hne_g =>
        (hdisj_g s hg₁ hg₂ hne_g).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    simp_rw [hdecomp, Finset.mul_sum]; rw [Finset.sum_comm]
    exact (Finset.sum_le_sum hexp_g).trans_eq (by rw [← Finset.sum_mul]; simp [clt])
  refine ⟨?_, hexp_lt.trans (mul_le_mul_of_nonneg_right hclt_le hBnd_nn)⟩
  rw [prob_innerPoolDist_eq hU hV F_lt hcard_Flt hne]
  exact (inv_mul_le_iff₀ hclt_pos).mpr hexp_lt

private def sdiffPoolPk {U n : ℕ} (t₀ : ℕ) (ht : t₀ ≤ n) (pk : Fin (2 * n) ↪ Fin U) :
    Finset (Fin U) := Finset.univ \ pkeyActive pk t₀ ht

private def segRestPoolPk {U n : ℕ} (t₀ r_rest : ℕ) (hrest : t₀ + r_rest ≤ n)
    (pk : Fin (2 * n) ↪ Fin U) : Finset (Fin U) :=
  Finset.univ.image (pkeyInsEmb pk t₀ r_rest hrest)

private theorem disjoint_pkeyInsEmb_pkeyActive {U n t₀ r : ℕ} (hr : t₀ + r ≤ n)
    (pk : Fin (2 * n) ↪ Fin U) :
    Disjoint (Finset.univ.image (pkeyInsEmb pk t₀ r hr))
      (pkeyActive pk t₀ (Nat.le_of_add_right_le hr)) :=
  Finset.disjoint_left.mpr fun _ hu hk => by
    simp only [pkeyInsEmb, pkeyActive, Finset.mem_image, Finset.mem_map, Finset.mem_univ,
      true_and, windowEmb_apply, Function.Embedding.trans_apply, offsetEmb_apply] at hu hk
    obtain ⟨j, rfl⟩ := hu
    obtain ⟨k, hk⟩ := hk
    have := congrArg Fin.val (pk.injective hk); dsimp at this; omega

private theorem sdiffPoolPk_isEquivPoolPk {U n t₀ m : ℕ} (ht₀ : t₀ + m ≤ n) :
    IsEquivPoolPk (sdiffPoolPk (U := U) t₀ (Nat.le_of_add_right_le ht₀)) t₀ m (U - n) ht₀ where
  card_pool pk := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (pkeyActive pk t₀ (Nat.le_of_add_right_le ht₀)))
    rw [Finset.card_univ, Fintype.card_fin, pkeyActive, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] at h
    dsimp only [sdiffPoolPk, pkeyActive]; omega
  ins_subset pk := Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
    disjoint_pkeyInsEmb_pkeyActive ht₀ pk⟩
  disjoint_active _ := Finset.sdiff_disjoint
  slot_inv α β pk := by dsimp only [sdiffPoolPk]; rw [pkeyActive_slotPerm]
  univ_equiv τ pk := by
    ext x; simp only [sdiffPoolPk, pkeyActive, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_map, windowEmb_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun hn => ⟨τ.symm x, fun ⟨k, hk⟩ => hn ⟨k, by rw [hk, τ.apply_symm_apply]⟩,
      τ.apply_symm_apply x⟩, fun ⟨y, hy, hyx⟩ ⟨k, hk⟩ => hy ⟨k, τ.injective (hk.trans hyx.symm)⟩⟩

private theorem segRestPoolPk_isEquivPoolPk {U n t₀ m r_rest : ℕ} (ht₀ : t₀ + m ≤ n)
    (hm_rest : m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    IsEquivPoolPk (segRestPoolPk (U := U) t₀ r_rest hrest) t₀ m r_rest ht₀ where
  card_pool pk := by
    simp [segRestPoolPk, Finset.card_image_of_injective _ (pkeyInsEmb pk t₀ r_rest hrest).injective]
  ins_subset pk u hu := by
    simp only [segRestPoolPk, pkeyInsEmb, Finset.mem_image, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, offsetEmb_apply] at hu ⊢
    obtain ⟨r, rfl⟩ := hu; exact ⟨⟨r.val, by omega⟩, rfl⟩
  disjoint_active pk := disjoint_pkeyInsEmb_pkeyActive hrest pk
  slot_inv α β pk := image_offsetEmb_perm_eq _ _ (slotPerm_mem_Ico t₀ m ht₀ α β
    (Or.inr fun _ => by omega) (Or.inl fun _ => by omega)) pk
  univ_equiv τ pk := image_pkeyInsEmb_trans_perm hrest τ pk

open Classical in
/-- Conditional joint distribution of `(seed, B)` in the Section 5 Inner Game ([LiLiangYuZhou2023],
Section 5, p. 21 / PDF p. 22): `seed` is uniform on `HardKeyValSeed U V n` and `B` is
uniform among size-`m` subsets of `Finset.univ \ s.activeKeys t₀` with `|A ∩ B| = g`. -/
noncomputable def section5Dist {U V n : ℕ} (t₀ m g : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (ht₀ : t₀ + m ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m ht₀ ∩ B).card = g))
    (fun s => by
      simpa only [innerSlicePk, sdiffPoolPk, HardKeyValSeed.activeKeys, pkeyActive,
        insertedSet_eq_pkeyInsEmb] using
        nonempty_pool_eq (by omega) (by omega) (sdiffPoolPk_isEquivPoolPk ht₀) s.permKeyEmb)

open Classical in
/-- Conditional joint distribution of `(seed, B)` in the Section 5 Inner Game conditioned on
`|A ∩ B| < m / 2` ([LiLiangYuZhou2023], Section 4.3, Lemma 4.4, p. 18 / PDF p. 19 and Section 5,
p. 20 / PDF p. 21). -/
noncomputable def section5LtHalfDist {U V n : ℕ} (t₀ m : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (ht₀ : t₀ + m ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2))
    (fun s => by
      simpa only [sdiffPoolPk, HardKeyValSeed.activeKeys, pkeyActive,
        insertedSet_eq_pkeyInsEmb] using
        nonempty_pool_lt hm (by omega) (sdiffPoolPk_isEquivPoolPk ht₀) s.permKeyEmb)

open Classical in
/-- Conditional joint distribution of `(seed, B)` when `B` is drawn uniformly from size-`m` subsets
of the remaining multi-round pool `s.insertedSet t₀ r_rest` with `|A ∩ B| = g`
([LiLiangYuZhou2023], Section 4.2, p. 15 / PDF p. 16 and Section 4.3, Lemma 4.4, p. 18 /
PDF p. 19). -/
noncomputable def segmentRestDist {U V n : ℕ} (t₀ m r_rest g : ℕ)
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m (by omega) ∩ B).card = g))
    (fun s => by
      simpa only [innerSlicePk, segRestPoolPk, insertedSet_eq_pkeyInsEmb] using
        nonempty_pool_eq (by omega) (by omega)
          (segRestPoolPk_isEquivPoolPk (by omega) (by omega) hrest) s.permKeyEmb)

open Classical in
/-- Conditional joint distribution of `(seed, B)` when `B` is drawn uniformly from size-`m` subsets
of `s.insertedSet t₀ r_rest` with `|A ∩ B| < m / 2` ([LiLiangYuZhou2023], Section 4.3, Lemma 4.4,
p. 18 / PDF p. 19). -/
noncomputable def segmentRestLtHalfDist {U V n : ℕ} (t₀ m r_rest : ℕ)
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m (by omega) ∩ B).card < m / 2))
    (fun s => by
      simpa only [segRestPoolPk, insertedSet_eq_pkeyInsEmb] using
        nonempty_pool_lt hm hrest_ge
          (segRestPoolPk_isEquivPoolPk (by omega) (by omega) hrest) s.permKeyEmb)

open Classical in
/-- Pointwise probability density of `section5Dist` on seed-candidate pair `(s, B)`. -/
theorem toReal_section5Dist_apply {U V n : ℕ} (t₀ m g : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (ht₀ : t₀ + m ≤ n)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m ht₀ ∩ B').card = g
    ((section5Dist t₀ m g hU hV hg ht₀) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

open Classical in
/-- Pointwise probability density of `section5LtHalfDist` on seed-candidate pair `(s, B)`. -/
theorem toReal_section5LtHalfDist_apply {U V n : ℕ} (t₀ m : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (ht₀ : t₀ + m ≤ n)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m ht₀ ∩ B').card < m / 2
    ((section5LtHalfDist t₀ m hU hV hm ht₀) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

open Classical in
/-- Pointwise probability density of `segmentRestDist` on seed-candidate pair `(s, B)`. -/
theorem toReal_segmentRestDist_apply {U V n : ℕ} (t₀ m r_rest g : ℕ)
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m (by omega) ∩ B').card = g
    ((segmentRestDist t₀ m r_rest g hU hV hg hrest_ge hrest) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

open Classical in
/-- Pointwise probability density of `segmentRestLtHalfDist` on seed-candidate pair `(s, B)`. -/
theorem toReal_segmentRestLtHalfDist_apply {U V n : ℕ} (t₀ m r_rest : ℕ)
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m (by omega) ∩ B').card < m / 2
    ((segmentRestLtHalfDist t₀ m r_rest hU hV hm hrest_ge hrest) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

section PublicBounds

variable {U V n t₀ m cells w : ℕ} {γ R t : ℝ}
  (hU : 4 * n ≤ U) (hV : 1 ≤ V)
  (hγ : 0 < γ) (hm_lo : (n : ℝ) ^ (1 - γ / 2) ≤ (m : ℝ))
  (hspace : ((cells * w : ℕ) : ℝ) ≤ Real.logb 2 (U.choose n) + (n : ℝ) * Real.logb 2 V + R)
  (hbudget : R + 11 * (m : ℝ) + 6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
    (3 / 2) * γ * (m : ℝ) * Real.logb 2 U ≤ ((m : ℝ) / 2) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
  {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
  (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
    (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)

include hU hV hγ hm_lo hspace hbudget hcorr

open Classical in
private theorem prob_innerPool_eq_le (hm_n : 2 * m ≤ n) {g P : ℕ} (hg : g < m / 2)
    (ht₀ : t₀ + m ≤ n)
    {pool : (Fin (2 * n) ↪ Fin U) → Finset (Fin U)} (hp : IsEquivPoolPk pool t₀ m P ht₀)
    (F_pool : HardKeyValSeed U V n → Finset (Fin U))
    (hpool_eq : ∀ s, F_pool s = pool s.permKeyEmb) :
    let F_s : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
      ((F_pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
    ∀ hne : ∀ s, (F_s s).Nonempty,
      (((innerPoolDist (by omega) hV F_s hne).map fun sb =>
        decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
        (U : ℝ) ^ (-γ * (m : ℝ)) := by
  dsimp only; intro hne
  set F_s : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
    ((F_pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
  have hFs_eq (s : HardKeyValSeed U V n) : F_s s = innerSlicePk pool t₀ m g ht₀ s.permKeyEmb := by
    simp only [F_s, innerSlicePk, hpool_eq, insertedSet_eq_pkeyInsEmb]
  let s₀ : HardKeyValSeed U V n := ⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨s₀⟩
  let Ω := InnerPoolΩ (V := V) pool t₀ m g ht₀
  have : Nonempty Ω := ⟨⟨s₀, ⟨(hne s₀).choose, hFs_eq s₀ ▸ (hne s₀).choose_spec⟩⟩⟩
  let μ : PMF Ω := PMF.uniformOfFintype Ω
  let W (ω : Ω) : Bool := decide (IsCappedConsistent D_det (n + 3 * t₀)
    (memAt D_det ω.1.ops (n + 3 * t₀)) γ m t (innerOpsA ω.1 t₀ m) (innerOpsB hp ω))
  have hprob_μ : (((innerPoolDist (by omega) hV F_s hne).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal =
      ((μ.map W) true).toReal := by
    set cg := m.choose g * (P - m).choose (m - g)
    have hcard_Ω : Fintype.card Ω = Fintype.card (HardKeyValSeed U V n) * cg := by
      simp [Ω, Fintype.card_sigma, card_innerSlicePk hp, cg]
    rw [prob_innerPoolDist_eq (by omega) hV F_s (fun s => by rw [hFs_eq, card_innerSlicePk hp]) hne,
      PMF.map_apply_toReal μ, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hw_iff (b : ↥(innerSlicePk pool t₀ m g ht₀ s.permKeyEmb)) :
        (true = W ⟨s, b⟩) ↔ IsSeedConsistent D_det t₀ m ht₀ γ t s b.val := by
      simp only [W, true_eq_decide_iff, IsSeedConsistent]
      exact ⟨fun h => ⟨(innerPoolCfg hp ⟨s, b⟩).card_B, h⟩, fun ⟨_, h⟩ => h⟩
    simp only [μ, PMF.uniformOfFintype_apply_toReal, hcard_Ω, hw_iff]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    conv_rhs =>
      rw [Finset.card_filter, Finset.sum_coe_sort (innerSlicePk pool t₀ m g ht₀ s.permKeyEmb)
        fun B => if IsSeedConsistent D_det t₀ m ht₀ γ t s B then 1 else 0,
        ← hFs_eq, ← Finset.card_filter]
    dsimp only [cg]; push_cast; rw [mul_inv]; ring
  rw [hprob_μ]
  by_cases hW0 : (μ.map W) true = 0
  · rw [hW0, ENNReal.toReal_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg U) _
  set p : PMF Ω := PMF.conditionalSnd (μ.map fun ω => (W ω, ω)) true
  obtain ⟨enc_sep, sep, hpf_sep, hsep_corr, hsep_len⟩ :=
    exists_prefixFree_separator_code cells (p.map (innerProbedPair D_det hp)) (by
      rintro ab hab; obtain ⟨_, _, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hab
      exact Finset.disjoint_sdiff)
  rw [PMF.sum_map_mul, PMF.sum_map_mul] at hsep_len
  have : Nonempty (InnerTarget U V n m g) := ⟨innerPoolTarget hp (Classical.arbitrary _)⟩
  have hent_lo := logb_prob_add_logb_card_le_conditionalEntropy μ W innerPoolObs
    (innerPoolTarget hp) hW0 (fun ot => (innerPool_obs_target_uniform hV hp ot).le)
  have hcomp := conditionalEntropy_map_le_expected_length_of_prefix_imp p innerPoolObs
    (innerPoolTarget hp) (innerPoolMsg D_det hp enc_sep sep)
    fun _ _ _ _ => innerPoolMsg_prefix_imp_target hcorr hp hpf_sep hsep_corr
  have hexp := expected_length_innerPoolMsg_le hU hV hm_n hspace D_det hp p
    (fun ω hω => of_decide_eq_true (PMF.eq_of_mem_support_conditionalSnd_map μ W hW0 hω))
    hsep_corr hsep_len
  exact log_innerPool_budget_le hU hV hm_n hg hγ hm_lo hbudget
    (ENNReal.toReal_pos hW0 (PMF.apply_ne_top (μ.map W) true))
    (hent_lo.trans (hcomp.trans hexp))

open Classical in
private theorem prob_and_expect_innerPool_lt_half_le (hm_n : 2 * m ≤ n) {P : ℕ} (ht₀ : t₀ + m ≤ n)
    {pool : (Fin (2 * n) ↪ Fin U) → Finset (Fin U)} (hp : IsEquivPoolPk pool t₀ m P ht₀)
    (hP_ge : 2 * m ≤ P) (F_pool : HardKeyValSeed U V n → Finset (Fin U))
    (hpool_eq : ∀ s, F_pool s = pool s.permKeyEmb) :
    let F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
      ((F_pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    ∀ hne : ∀ s, (F_lt s).Nonempty,
      (((innerPoolDist (by omega) hV F_lt hne).map fun sb =>
        decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
          (U : ℝ) ^ (-γ * (m : ℝ)) ∧
        (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
          (((F_lt s).filter (IsSeedConsistent D_det t₀ m ht₀ γ t s)).card : ℝ)) ≤
          (P.choose m : ℝ) * (U : ℝ) ^ (-γ * (m : ℝ)) :=
  prob_and_expect_innerPoolDist_lt_half_le (by omega) hV ht₀ hP_ge
    (Real.rpow_nonneg (Nat.cast_nonneg U) _)
    F_pool (fun s => by rw [hpool_eq]; exact hp.card_pool s.permKeyEmb)
    (fun s => by rw [hpool_eq, insertedSet_eq_pkeyInsEmb]; exact hp.ins_subset s.permKeyEmb)
    (IsSeedConsistent D_det t₀ m ht₀ γ t)
    (fun _ hg hne_g => prob_innerPool_eq_le hU hV hγ hm_lo hspace hbudget hcorr hm_n hg ht₀
      hp F_pool hpool_eq hne_g)

open Classical in
/-- Inner Lemma ([LiLiangYuZhou2023], Section 5, Lemma 5.1, p. 21 / PDF p. 22, adapted with the
`c = 1` deterministic probe cap and Elias-gamma `β = 2` separator): conditioned on `|A ∩ B| = g`
(`g < m / 2`) for uniform size-`m` `B ⊆ Finset.univ \ K`, `Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`.

In the paper setting where `w = Θ(log U)`, hypothesis `hbudget` corresponds
to Lemma 5.1's premise `(1/2) * γ * m * log₂ U ≥ R + 5 * m + 2 * (β + 1) * m * t` (p. 21 / PDF
p. 22) and Eq. (14) (p. 24 / PDF p. 25) with `6 * m * t + 11 * m` separator and prefix-free
overhead, which holds for sufficiently small constant `γ > 0`. -/
theorem prob_isCappedConsistent_section5_le (hm_n : 2 * m ≤ n) {g : ℕ} (hg : g < m / 2)
    (ht₀ : t₀ + m ≤ n) :
    (((section5Dist t₀ m g hU hV hg ht₀).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) :=
  prob_innerPool_eq_le hU hV hγ hm_lo hspace hbudget hcorr hm_n hg ht₀
    (sdiffPoolPk_isEquivPoolPk ht₀) _ (fun _ => rfl) _

open Classical in
/-- Inner Lemma for `|A ∩ B| < m / 2` ([LiLiangYuZhou2023], Section 4.3, Lemma 4.4, p. 18 /
PDF p. 19 and Section 5.2, p. 25 / PDF p. 26): over `B ⊆ Finset.univ \ K` conditioned on
`|A ∩ B| < m / 2`, `Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`.

Under `w = Θ(log U)`, `hbudget` reflects Lemma 5.1's premise
`(1/2) * γ * m * log₂ U ≥ R + 5 * m + 2 * (β + 1) * m * t` (p. 21 / PDF p. 22) and Eq. (14)
(p. 24 / PDF p. 25). -/
theorem prob_isCappedConsistent_section5_lt_half_le (hm_n : 2 * m ≤ n) (hm : 2 ≤ m)
    (ht₀ : t₀ + m ≤ n) :
    (((section5LtHalfDist t₀ m hU hV hm ht₀).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) :=
  (prob_and_expect_innerPool_lt_half_le hU hV hγ hm_lo hspace hbudget hcorr hm_n ht₀
    (sdiffPoolPk_isEquivPoolPk ht₀) (by omega) _ (fun _ => rfl) _).1

open Classical in
/-- Inner Lemma on the multi-round remaining pool ([LiLiangYuZhou2023], Section 4.2, p. 15 /
PDF p. 16 and Section 5, Lemma 5.1, p. 21 / PDF p. 22): conditioned on `|A ∩ B| = g` (`g < m / 2`)
for uniform `B ⊆ s.insertedSet t₀ r_rest` (`2 * m ≤ r_rest`),
`Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`. -/
theorem prob_isCappedConsistent_segmentRest_le {r_rest g : ℕ} (hg : g < m / 2)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    (((segmentRestDist t₀ m r_rest g (by omega) hV hg hrest_ge hrest).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m (by omega) γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) :=
  prob_innerPool_eq_le hU hV hγ hm_lo hspace hbudget hcorr (by omega) hg (by omega)
    (segRestPoolPk_isEquivPoolPk (by omega) (by omega) hrest) _
    (fun s => insertedSet_eq_pkeyInsEmb s hrest) _

open Classical in
/-- Inner Lemma on the multi-round remaining pool for `|A ∩ B| < m / 2` ([LiLiangYuZhou2023],
Section 4.3, Lemma 4.4, p. 18 / PDF p. 19): conditioned on `|A ∩ B| < m / 2` for uniform
`B ⊆ s.insertedSet t₀ r_rest` (`2 * m ≤ r_rest`), `Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`. -/
theorem prob_isCappedConsistent_segmentRest_lt_half_le {r_rest : ℕ} (hm : 2 ≤ m)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    (((segmentRestLtHalfDist t₀ m r_rest (by omega) hV hm hrest_ge hrest).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m (by omega) γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) :=
  (prob_and_expect_innerPool_lt_half_le hU hV hγ hm_lo hspace hbudget hcorr (by omega) (by omega)
    (segRestPoolPk_isEquivPoolPk (by omega) (by omega) hrest) hrest_ge _
    (fun s => insertedSet_eq_pkeyInsEmb s hrest) _).1

open Classical in
/-- Expected far-consistent candidate count ([LiLiangYuZhou2023], Section 4.3, Claim 4.2 and
Lemma 4.4, pp. 17–18 / PDF pp. 18–19): over uniform `s : HardKeyValSeed U V n`, the expected
number of size-`m` subsets `B ⊆ s.insertedSet t₀ r_rest` with `|A ∩ B| < m / 2` that satisfy
`IsSeedConsistent` is at most `(r_rest.choose m : ℝ) * (U : ℝ) ^ (-γ * m)`. -/
theorem expected_card_cappedConsistent_segmentRest_lt_half_le {r_rest : ℕ} (hm : 2 ≤ m)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
      ((((((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
        (s.insertedSet t₀ m (by omega) ∩ B).card < m / 2)).filter
          (IsSeedConsistent D_det t₀ m (by omega) γ t s)).card : ℝ)) ≤
      (r_rest.choose m : ℝ) * (U : ℝ) ^ (-γ * (m : ℝ)) :=
  (prob_and_expect_innerPool_lt_half_le hU hV hγ hm_lo hspace hbudget hcorr (by omega) (by omega)
    (segRestPoolPk_isEquivPoolPk (by omega) (by omega) hrest) hrest_ge _
    (fun s => insertedSet_eq_pkeyInsEmb s hrest)
    (fun s => by
      simpa only [segRestPoolPk, insertedSet_eq_pkeyInsEmb] using
        nonempty_pool_lt hm hrest_ge
          (segRestPoolPk_isEquivPoolPk (by omega) (by omega) hrest) s.permKeyEmb)).2

end PublicBounds

end Cslib.DataStructure.Dictionary.CellProbe
