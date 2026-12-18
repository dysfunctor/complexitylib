/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.Params
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeDelete
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRehash

/-!
# Pure Multi-Level Subconstant-Redundancy Dictionary Tree Model

This module is an **intermediate pure-model step toward `#5349`** serving as the top-level entry
point for the pure multi-level dictionary tree of Tianxiao Li, Jingxun Liang, Huacheng Yu, and
Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per Key*
([LiLiangYuZhou2024, Section 5, Sections 5.1–5.6];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 25–36 / printed pp. 24–35).

It publicly re-exports the parameter schedule and `infoBits + O(R)` bit budget (`Params.lean`),
pure node-level storage structures and Section 5.6 metadata separation (`StorageNode.lean`),
sentinel-padded routing (`TreeRouting.lean`), tree invariants and Section 5.6 DFS subtree metadata
(`TreeCore.lean`), canonical tree construction and good-seed existence (`TreeBuild.lean`),
root-to-leaf `query` and `rawOverwrite` (`TreeQuery.lean`), normal-path insertion
(`TreeInsert.lean`), `Algorithm 3` (`deleteAndGetQuotient`, PDF p. 31 / printed p. 30,
`TreeDelete.lean`), and this formalization's deterministic subtree-splicing construction based on
`Algorithm 4`, lines 6–10, under supplied validated seeds (`PreSpliceValid`, `SplicePost`,
`rehashSubtreeOfPre`, `rehashSubtreeInsert`, PDF pp. 31 and 34 / printed pp. 30 and 33,
`TreeRehash.lean`; `rehashSubtreeOfPre` draws spliced subtree components from a whole-domain
canonical build and can rebuild strict ancestors, which `Algorithm 4`'s pseudocode does not
specify, and locality is stated as equality of returned `TreeState` components).

In addition, this file provides:
1. Original post-deletion subtree-splicing construction (`rehashSubtreeDelete`), combining an
   `Algorithm 3` prefix step above `ℓ₀` with `rehashSubtreeOfPre` under replacement seeds validated
   solely on `(P.paddedDom d).erase z`.
2. Internal single-key padded updates `rawInsertFresh` and `rawDeleteMem` combining the normal
   root-to-leaf update path (`normalInsertFresh`, `normalDeleteMem`) with direct post-update
   localized subtree splicing (`rehashSubtreeInsert`, `rehashSubtreeDelete`) under their
   fresh-key / member-key raw contracts.
3. The external dictionary interface `TreeSchedule.initTree`, `TreeState.insert`, and
   `TreeState.delete` maintaining sentinel padding (`|S_padded| ∈ {cap - 1, cap}`, `Section 4,
   Footnote 5`, PDF p. 12 / printed p. 11; `Section 5`, PDF p. 26 / printed p. 25) and satisfying
   the exact `Dictionary.State` `Function.update` laws (`query_initTree`, `query_insert`,
   `query_delete`). On valid (`WellFormed`) states, absent external `delete` and capacity-rejected
   fresh external `insert` are guarded no-ops; arbitrary malformed states and raw-helper calls
   carry no blanket no-op guarantee.

## Formalization adaptations and explicit scope boundaries

* **Clamped redundancy (`effRedundancy`)**: clamps `R` internally to
  `min R (max 1 (n / max 256 (2 ^ log* n)))` (`Section 5`, PDF p. 26 / printed p. 25) so inverse
  redundancy `r ≥ max 256 (2 ^ log* n)` holds across all `n / log₂ ^ 0.1 n ≤ R ≤ n` without
  inflating `thresholdN`.
* **Small-node child-router regime switch (`NodeSeeds.lean`)**: nodes with
  `FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ` use
  `FeistelPerm.ChildRouterSeed` (`DoubleTabulation`), while deeper nodes with
  `P.nLow ℓ < FeistelPerm.childRouterThreshold P.epsInv P.alphaInv` switch to exact `(2 * m)`-wise
  `Cslib.Probability.trinomialPolyHash` (`m = FeistelPerm.childRouterHalfInd (P.nHigh ℓ) = O(1)`,
  adapting `[LiLiangYuZhou2024, Sections 5.1 & 5.4, Claim B.2]`, PDF pp. 27, 32–33, 41 /
  printed pp. 26, 31–32, 40).
* **Out of scope (tracked in `#5349`)**: uniform seed sampling, failed-seed rejection, recursive
  `Algorithm 4` resampling, randomized `OracleComp` operation histories, Claim 5.4 multi-step seed
  survival, Lemma 5.3 expected rehashing work bounds (`initTree`, `TreeState.insert`, and
  `TreeState.delete` here are pure mathematical `noncomputable` specifications selecting validated
  seeds via `Classical.choose`), Word-RAM `Memory.Prog` compilation and lookup-table realization,
  Section 4 small-parameter variable-length adapter trees (`R < n / log₂ ^ 0.1 n`), strong history
  independence, dynamic capacity resizing in `|S|`, and super-polynomial key universes
  (`U > n ^ (1 + α_max)`).

## Main definitions

* `TreeSchedule.TreeState.rehashSubtreeDelete`: post-deletion subtree-splicing construction
  (`Algorithm 3` prefix step + `rehashSubtreeOfPre`) under seeds validated solely on
  `(P.paddedDom d).erase z`.
* `TreeSchedule.TreeState.LocalizedSubtreeRepair`: localized repair postcondition witness (stating
  equality of returned `TreeState` components off `InSubtree ℓ₀ u₀` and off strict ancestors)
  shared by `wellFormedPadded_rawInsertFresh` and `wellFormedPadded_rawDeleteMem`.
* `TreeSchedule.TreeState.rawInsertFresh`, `TreeSchedule.TreeState.rawDeleteMem`: internal padded
  fresh insertion and member deletion with localized subtree seed repair.
* `TreeSchedule.initTree`, `TreeSchedule.TreeState.insert`, `TreeSchedule.TreeState.delete`:
  external dictionary initialization, insertion, and deletion.

## Main results

* `TreeSchedule.TreeState.rehashSubtreeDelete_spec`: bundled `SplicePost` preservation and
  returned-state-component equality for `rehashSubtreeDelete`.
* `TreeSchedule.TreeState.wellFormedPadded_rawInsertFresh`,
  `TreeSchedule.TreeState.wellFormedPadded_rawDeleteMem`: internal `WellFormedPadded` preservation
  and localized subtree seed- and node-preservation clauses.
* `TreeSchedule.wellFormed_initTree`, `TreeSchedule.query_initTree`: initialization correctness.
* `TreeSchedule.TreeState.wellFormed_insert`, `TreeSchedule.TreeState.query_insert`,
  `TreeSchedule.TreeState.wellFormed_delete`, `TreeSchedule.TreeState.query_delete`: invariant
  preservation and `Function.update` lookup specifications.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.Probability
open Finset
open scoped TreeSchedule TreeSchedule.SeedAssignment

namespace TreeSchedule

/-! ## Section 1: Localized post-deletion splice (`rehashSubtreeDelete`) -/

namespace TreeState

variable {P : TreeSchedule}

/-- Whether `seeds` has a failing node seed at level `ℓ` on `S'`. -/
@[expose] def hasBadSeedOn (seeds : P.SeedAssignment) (S' : Finset (Fin P.paddedUniv))
    (ℓ : ℕ) : Prop :=
  ∃ hℓ : ℓ ≤ P.depth, ∃ w : Fin (P.numNodes ℓ),
    ¬ P.IsGoodNodeSeed ℓ (seeds.seed ℓ hℓ w) (seeds.primSetAt S' ℓ hℓ w)

/-- If `seeds` was good on `S_cur`, `S'` differs from `S_cur` only at `z`, and some level-`ℓ₀` node
fails on `S'`, then `z`'s level-`ℓ₀` node fails on `S'`. -/
theorem not_isGoodNodeSeed_at_changed {seeds : P.SeedAssignment}
    {S_cur S' : Finset (Fin P.paddedUniv)} {z : Fin P.paddedUniv}
    (hgood : seeds.AllGoodSeeds S_cur)
    (hdiff_z : ∀ y, (y ∈ S' ↔ y ∈ S_cur) ∨ y = z)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {w_bad : Fin (P.numNodes ℓ₀)}
    (hw_bad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds.seed ℓ₀ hℓ₀ w_bad) (seeds.primSetAt S' ℓ₀ hℓ₀ w_bad)) :
    ¬ P.IsGoodNodeSeed ℓ₀ (seeds.seed ℓ₀ hℓ₀ (seeds.nodeAt ℓ₀ hℓ₀ z))
      (seeds.primSetAt S' ℓ₀ hℓ₀ (seeds.nodeAt ℓ₀ hℓ₀ z)) := by
  rcases eq_or_ne w_bad (seeds.nodeAt ℓ₀ hℓ₀ z) with rfl | hwz
  · exact hw_bad
  · have hact_eq := seeds.activeAt_eq_of_off_subtree_diff hℓ₀
      (fun y => (hdiff_z y).elim Or.inl fun hy => Or.inr (congrArg (seeds.nodeAt ℓ₀ hℓ₀) hy))
      hℓ₀ w_bad (fun ⟨_, hanc⟩ => hwz (P.ancestorAt_refl w_bad ▸ hanc)) (fun _ => by omega)
    exact absurd (by simpa only [SeedAssignment.primSetAt, hact_eq] using hgood.2 ℓ₀ hℓ₀ w_bad)
      hw_bad

/-- When `#S'` lies in `[nLow 0, nHigh 0]` and `seeds` fails `AllGoodSeeds S'`, there is a level
`ℓ` satisfying `hasBadSeedOn seeds S' ℓ`. -/
theorem exists_hasBadSeedOn_of_not_allGoodSeeds {seeds : P.SeedAssignment}
    {S' : Finset (Fin P.paddedUniv)} (hcard' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    (hnot_good : ¬ seeds.AllGoodSeeds S') :
    ∃ ℓ, hasBadSeedOn seeds S' ℓ := by
  by_contra hno
  exact hnot_good ⟨hcard', fun ℓ hℓ w => by by_contra hn; exact hno ⟨ℓ, hℓ, w, hn⟩⟩

section DeleteSplice

variable {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
  {st st_mid : P.TreeState} {d : P.PaddedDict} {storeLvl storeLvl_mid : Fin P.paddedUniv → ℕ}

private theorem deletePrefixPost_storeLvl_bounds (hwf : st.WellFormedPadded scheme d storeLvl)
    {m : ℕ} {hm : m ≤ P.depth} {y : Fin P.paddedUniv}
    (hpost : DeletePrefixPost scheme st st_mid d storeLvl storeLvl_mid m hm y)
    {w : Fin P.paddedUniv} (hw : w ∈ (P.paddedDom d).erase y) :
    1 ≤ storeLvl_mid w ∧ storeLvl_mid w ≤ P.depth := by
  by_cases hle : storeLvl w ≤ m
  · exact ⟨(hpost.storeLvl_le_bounds w hw hle).1, (hpost.storeLvl_le_bounds w hw hle).2.trans hm⟩
  · exact hpost.storeLvl_gt_eq w hw (not_le.mp hle) ▸ hwf.storeLvl_bounds w (mem_of_mem_erase hw)

private theorem preSpliceValid_deleteMem_le_one (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} {ℓ₀ : ℕ} (hnot2 : ¬ 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀) :
    PreSpliceValid scheme st (Function.update d z none) (Function.update storeLvl z 0)
      ℓ₀ hℓ₀ u₀ :=
  PreSpliceValid.of_singleKey_diff hwf hℓ₀ hu₀
    (fun _ hy => Function.update_of_ne hy none d)
    (fun _ hy => Function.update_of_ne hy 0 storeLvl)
    (fun hz => False.elim (notMem_erase z (P.paddedDom d) (P.paddedDom_update_none d z ▸ hz)))
    (fun _ => Function.update_self ..)
    (fun h2 => False.elim (hnot2 h2))
    (fun _ h2 hjlt => False.elim (hnot2 (by omega)))

private theorem ancestor_loads_gt_nLow_of_delete {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)}
    (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀) {seeds' : P.SeedAssignment}
    (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j w → seeds'.seed j hj w = st.seeds.seed j hj w)
    (hgood' : seeds'.AllGoodSeeds ((P.paddedDom d).erase z)) {j : ℕ} (hj : j ≤ ℓ₀) :
    P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans hℓ₀) (P.ancestorAt hj u₀)).card := by
  let u_j := P.ancestorAt hj u₀
  have hlo := (seeds'.load_bounds_of_allGoodSeeds hgood' (hj.trans hℓ₀) u_j).1
  have hact_eq := SeedAssignment.activeAt_congr_ancestors ((P.paddedDom d).erase z)
    (hj.trans hℓ₀) u_j fun i hi =>
      houtside i (hi.le.trans (hj.trans hℓ₀)) _ fun ⟨hg, _⟩ => by omega
  have hnz_j : st.seeds.nodeAt j (hj.trans hℓ₀) z = u_j := by
    dsimp only [u_j]; rw [← hu₀, st.seeds.ancestorAt_nodeAt hj hℓ₀ z]
  rw [hact_eq, SeedAssignment.activeAt, filter_erase] at hlo
  exact hlo.trans_lt (card_erase_lt_of_mem (SeedAssignment.mem_activeAt_iff.mpr ⟨hz, hnz_j⟩))

private theorem preSpliceValid_of_deletePrefix (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    {y_del : Fin P.paddedUniv} (hny0 : st.seeds.nodeAt ℓ₀ hℓ₀ y_del = u₀)
    (hpost : DeletePrefixPost scheme st st_mid d storeLvl storeLvl_mid (ℓ₀ - 1) (by omega) y_del)
    {storeLvl₁ : Fin P.paddedUniv → ℕ}
    (hbds₁ : ∀ w ∈ (P.paddedDom d).erase z, 1 ≤ storeLvl₁ w ∧ storeLvl₁ w ≤ P.depth)
    (hout₁ : ∀ w ∉ (P.paddedDom d).erase z, storeLvl₁ w = 0)
    (hsub₁ : ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
      fun w => ℓ₀ ≤ storeLvl₁ w).card = P.nLow ℓ₀)
    (hagree_off : ∀ w, w ≠ z → w ≠ y_del → storeLvl₁ w = storeLvl_mid w)
    (hbelow_zy : ∀ j, 2 ≤ j → j ≤ ℓ₀ - 1 → storeLvl_mid z ≠ j ∧ storeLvl₁ y_del ≠ j) :
    PreSpliceValid scheme st_mid (Function.update d z none) storeLvl₁ ℓ₀ hℓ₀ u₀ := by
  have hdom' := P.paddedDom_update_none d z
  have hact_off : ∀ {k}, st.seeds.nodeAt ℓ₀ hℓ₀ k = u₀ → ∀ {j} (hj : j ≤ P.depth) (w),
      ¬ P.InSubtree ℓ₀ u₀ j w → (∀ hlt : j < ℓ₀, w ≠ P.ancestorAt hlt.le u₀) →
      st.seeds.activeAt ((P.paddedDom d).erase k) j hj w =
        st.seeds.activeAt (P.paddedDom d) j hj w :=
    fun {k} hk {_} hj w hsub hanc => st.seeds.activeAt_eq_of_off_subtree_diff hℓ₀
      (fun x => by grind) hj w hsub hanc
  have hzy_off : ∀ {j} (hj : j ≤ P.depth) {w : Fin (P.numNodes j)},
      ¬ P.InSubtree ℓ₀ u₀ j w → (∀ hlt : j < ℓ₀, w ≠ P.ancestorAt hlt.le u₀) →
      ∀ {x}, st.seeds.nodeAt j hj x = w → x ≠ z ∧ x ≠ y_del :=
    fun {_} hj {_} hsub hanc {_} hnx =>
      ⟨fun h => st.seeds.nodeAt_ne_of_off_subtree hℓ₀ hu₀ hj hsub hanc (h ▸ hnx),
        fun h => st.seeds.nodeAt_ne_of_off_subtree hℓ₀ hny0 hj hsub hanc (h ▸ hnx)⟩
  have hfilt_off : ∀ {j} (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j w → (∀ hlt : j < ℓ₀, w ≠ P.ancestorAt hlt.le u₀) →
      ∀ {f : Fin P.paddedUniv → ℕ} (p : ℕ → Prop) [DecidablePred p],
        (∀ x, x ≠ z → x ≠ y_del → (p (f x) ↔ p (storeLvl₁ x))) →
        ((st.seeds.activeAt (P.paddedDom d) j hj w).filter fun x => p (f x)) =
          (st.seeds.activeAt ((P.paddedDom d).erase z) j hj w).filter fun x => p (storeLvl₁ x) :=
    fun {_} hj w hsub hanc {_} p _ hp => by
      rw [hact_off hu₀ hj w hsub hanc]
      exact filter_congr fun x hx =>
        let ⟨hxz, hxy⟩ := hzy_off hj hsub hanc (SeedAssignment.mem_activeAt_iff.mp hx).2
        hp x hxz hxy
  refine
    { storeLvl_bounds := fun w hw => hbds₁ w (hdom' ▸ hw)
      storeLvl_outside := fun w hw => hout₁ w (hdom' ▸ hw)
      subtree_card := fun _ => by simpa only [hpost.seeds_eq, hdom'] using hsub₁
      inner_card_ancestors := fun j h2 hjlt => by
        have hlt : j < P.depth := hjlt.trans_le hℓ₀
        have hj_le : j ≤ ℓ₀ - 1 := by omega
        obtain ⟨hz_m, hy1⟩ := hbelow_zy j h2 hj_le
        have hz1 : storeLvl₁ z = 0 := hout₁ z (notMem_erase _ _)
        have hy_m : storeLvl_mid y_del = 0 := hpost.storeLvl_zero_z
        have hfeq : ((st.seeds.activeAt ((P.paddedDom d).erase z) j hlt.le
              (P.ancestorAt hjlt.le u₀)).filter fun x => storeLvl₁ x = j) =
            (st.seeds.activeAt ((P.paddedDom d).erase y_del) j hlt.le
              (P.ancestorAt hjlt.le u₀)).filter fun x => storeLvl_mid x = j := by
          ext x
          have := hagree_off x; simp only [mem_filter, SeedAssignment.mem_activeAt_iff, mem_erase]
          grind
        rw [hpost.seeds_eq, hdom', hfeq, ← card_image_of_injOn
          ((st.seeds.injOn_idAt_activeAt hwf.goodSeeds (by omega) hlt.le _).mono fun _ hx =>
            let h := SeedAssignment.mem_activeAt_iff.mp (mem_filter.mp hx).1
            SeedAssignment.mem_activeAt_iff.mpr ⟨mem_of_mem_erase h.1, h.2⟩),
          ← hpost.le_dom_eq j (by omega) hj_le _, nodeDom_inner st_mid (by omega) h2 hlt hlt.le _]
        exact hpost.le_inner_full j h2 hlt hj_le _
      dom_eq_off := fun j hj1 hj w hsub hanc => by
        rw [hpost.seeds_eq, hdom']
        by_cases hj_le : j ≤ ℓ₀ - 1
        · rw [hpost.le_dom_eq j hj1 hj_le w, hact_off hny0 hj w hsub hanc,
            hfilt_off hj w hsub hanc (· = j) fun x hxz hxy => by rw [hagree_off x hxz hxy]]
        · rw [hpost.above_dom_eq j hj1 hj (by omega) w, hwf.dom_eq j hj1 hj w,
            hfilt_off hj w hsub hanc (· = j) fun x hxz hxy => by
              rw [hagree_off x hxz hxy, (hpost.storeLvl_iff hwf hxy (by omega)).1]]
      query_eq_off := fun j hj1 hj w hsub hanc x vx hdx hnx hslx => by
        rw [hpost.seeds_eq] at hnx ⊢
        obtain ⟨hxz, hxy⟩ := hzy_off hj hsub hanc hnx
        rw [Function.update_of_ne hxz] at hdx; rw [hagree_off x hxz hxy] at hslx
        by_cases hj_le : j ≤ ℓ₀ - 1
        · exact hpost.le_query_eq j hj1 hj_le w x vx (by rwa [Function.update_of_ne hxy]) hnx hslx
        · rw [hpost.above_query_eq j hj1 hj (by omega) w]
          exact hwf.query_eq_of_storeLvl j hj1 hj w x vx hdx hnx
            ((hpost.storeLvl_iff hwf hxy (by omega)).1.mp hslx)
      inner_full_off := fun j hj2 hlt w _ _ =>
        nodeDom_inner st_mid (by omega) hj2 hlt hlt.le w ▸ hpost.card_nodeDom hwf hj2 hlt w
      wait_dom_eq_off := fun j hj2 hj w hsub hanc => by
        rw [hpost.seeds_eq, hdom']
        by_cases hj_le : j ≤ ℓ₀ - 1
        · rw [hpost.le_wait_dom_eq j hj2 hj_le w, hact_off hny0 hj w hsub hanc,
            hfilt_off hj w hsub hanc (· < j) fun x hxz hxy => by rw [hagree_off x hxz hxy]]
        · rw [hpost.above_wait_eq j hj2 hj (by omega) w, hwf.wait_dom_eq j hj2 hj w,
            hfilt_off hj w hsub hanc (· < j) fun x hxz hxy => by
              rw [hagree_off x hxz hxy, (hpost.storeLvl_iff hwf hxy (by omega)).2]]
      wait_lookup_eq_off := fun j hj2 hj w hsub hanc x hx hslx => by
        rw [hpost.seeds_eq] at hx ⊢
        rw [hdom', hact_off hu₀ hj w hsub hanc] at hx
        obtain ⟨hxz, hxy⟩ := hzy_off hj hsub hanc (SeedAssignment.mem_activeAt_iff.mp hx).2
        rw [hagree_off x hxz hxy] at hslx
        by_cases hj_le : j ≤ ℓ₀ - 1
        · exact hpost.le_wait_lookup_eq j hj2 hj_le w x (by rwa [hact_off hny0 hj w hsub hanc]) hslx
        · rw [hpost.above_wait_eq j hj2 hj (by omega) w]
          exact hwf.wait_lookup_eq j hj2 hj w x hx
            ((hpost.storeLvl_iff hwf hxy (by omega)).2.mp hslx) }

private noncomputable def deletePreMidState
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (z : Fin P.paddedUniv) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) : P.TreeState :=
  let u_prev := P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀
  let w_list := st.nodeWait ℓ₀ h2₀ hℓ₀ u₀
  match w_list.lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) with
  | some z_id_prev =>
    (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega) u_prev z_id_prev).1
  | none =>
    if hne : w_list.dom.Nonempty then
      (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega) u_prev (w_list.pop hne).1.2).1
    else st

private structure DeletePreMidSpec
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st st_mid : P.TreeState) (d : P.PaddedDict) (sl_mid : Fin P.paddedUniv → ℕ)
    (z : Fin P.paddedUniv) (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀)) : Prop where
  pre : PreSpliceValid scheme st_mid (Function.update d z none) sl_mid ℓ₀ hℓ₀ u₀
  seeds_eq : st_mid.seeds = st.seeds
  sentCount_eq : st_mid.sentCount = st.sentCount
  untouched_roots : ∀ u₁ : Fin (P.numNodes 1),
    (∀ hlt₀ : 1 < ℓ₀, u₁ ≠ P.ancestorAt hlt₀.le u₀) → st_mid.roots u₁ = st.roots u₁
  untouched_inner : ∀ {j : ℕ} (h2 : 2 ≤ j) (hlt : j < P.depth) (w : Fin (P.numNodes j)),
    (∀ hlt₀ : j < ℓ₀, w ≠ P.ancestorAt hlt₀.le u₀) → st_mid.inner j h2 hlt w = st.inner j h2 hlt w
  leaves_eq : st_mid.leaves = st.leaves

private theorem deletePreMidSpec_of_post {sl sl_mid : Fin P.paddedUniv → ℕ}
    {z : Fin P.paddedUniv} {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} {y : Fin P.paddedUniv} (id_prev : Fin (2 ^ P.idBits (ℓ₀ - 1)))
    (hmid : st_mid = (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
      (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀) id_prev).1)
    (hpre : PreSpliceValid scheme st_mid (Function.update d z none) sl_mid ℓ₀ hℓ₀ u₀)
    (hpost : DeletePrefixPost scheme st st_mid d storeLvl sl (ℓ₀ - 1) (by omega) y) :
    DeletePreMidSpec scheme st st_mid d sl_mid z ℓ₀ hℓ₀ u₀ := by
  subst hmid
  have hm_lt0 : ℓ₀ - 1 < ℓ₀ := by omega
  have hm_lt_d : ℓ₀ - 1 < P.depth := hm_lt0.trans_le hℓ₀
  obtain ⟨hrt_u, hin_u, hlf_u⟩ :=
    st.deleteAndGetQuotient_untouched scheme (ℓ₀ - 1) (by omega) hm_lt_d.le
      (P.ancestorAt hm_lt0.le u₀) id_prev
  exact
    { pre := hpre, seeds_eq := hpost.seeds_eq, sentCount_eq := hpost.sentCount_eq
      untouched_roots := fun u₁ hu₁ =>
        hrt_u u₁ (by rw [P.ancestorAt_trans (by omega) hm_lt0.le u₀]; exact hu₁ (by omega))
      untouched_inner := fun {j} hj2 hjlt w hw =>
        hin_u hj2 hjlt w fun hjm => by
          rw [P.ancestorAt_trans hjm hm_lt0.le u₀]; exact hw (Nat.lt_of_le_of_lt hjm hm_lt0)
      leaves_eq := hlf_u hm_lt_d }

private theorem deletePreMid_spec_pop (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    (hloads_prev : ∀ (j : ℕ) (_hj2 : 2 ≤ j) (hj : j ≤ ℓ₀ - 1),
      P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans (by omega))
        (P.ancestorAt hj (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀))).card)
    (hslz_ge : ℓ₀ ≤ storeLvl z) (hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).dom.Nonempty) :
    ∃ sl₁ : Fin P.paddedUniv → ℕ,
      DeletePreMidSpec scheme st
        (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
          (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀) ((st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).pop hne).1.2).1
        d sl₁ z ℓ₀ hℓ₀ u₀ := by
  have hm_lt0 : ℓ₀ - 1 < ℓ₀ := by omega
  have hm_lt_d : ℓ₀ - 1 < P.depth := hm_lt0.trans_le hℓ₀
  obtain ⟨y₀, vy₀, hy₀_act, hdy₀, hsly₀_lt, _, hy₀_lk⟩ := hwf.nodeWait_pop_spec h2₀ hℓ₀ u₀ hne
  obtain ⟨hy₀_in, hny₀⟩ := SeedAssignment.mem_activeAt_iff.mp hy₀_act
  have hny₀_prev : st.seeds.nodeAt (ℓ₀ - 1) hm_lt_d.le y₀ = P.ancestorAt hm_lt0.le u₀ := by
    rw [← hny₀, st.seeds.ancestorAt_nodeAt hm_lt0.le hℓ₀ y₀]
  obtain ⟨_, _, sl_mid, hpost⟩ :=
    deleteAndGetQuotient_spec hwf (ℓ₀ - 1) (by omega) hm_lt_d.le _ y₀ vy₀ hdy₀ hny₀_prev
      (by omega) hloads_prev
  rw [hy₀_lk] at hpost
  have hyz : y₀ ≠ z := fun h => absurd (h ▸ hsly₀_lt) (not_lt.mpr hslz_ge)
  have hsl_mid_z : sl_mid z = storeLvl z :=
    hpost.storeLvl_gt_eq z (mem_erase.mpr ⟨hyz.symm, hz⟩) (by omega)
  let sl₁ := Function.update (Function.update sl_mid y₀ ℓ₀) z 0
  have hsub₁ : ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
      fun w => ℓ₀ ≤ sl₁ w).card = P.nLow ℓ₀ := by
    let F_old := (st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter fun w => ℓ₀ ≤ storeLvl w
    have hz_F : z ∈ F_old := mem_filter.mpr ⟨SeedAssignment.mem_activeAt_iff.mpr ⟨hz, hu₀⟩, hslz_ge⟩
    have hy_not_F : y₀ ∉ F_old.erase z := fun hm =>
      absurd (mem_filter.mp (mem_of_mem_erase hm)).2 (not_le.mpr hsly₀_lt)
    have hset_eq : ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
        fun w => ℓ₀ ≤ sl₁ w) = Insert.insert y₀ (F_old.erase z) := Finset.ext fun w => by
      have := fun hwy => (hpost.storeLvl_iff hwf (w := w) hwy hm_lt0).2
      dsimp only [F_old, sl₁]; grind
    rw [hset_eq, card_insert_of_notMem hy_not_F, card_erase_add_one hz_F,
      subtree_stored_card_eq_nLow hwf h2₀ hℓ₀ u₀]
  refine ⟨sl₁, deletePreMidSpec_of_post h2₀ hℓ₀ _ rfl
    (preSpliceValid_of_deletePrefix hwf h2₀ hℓ₀ hu₀ hny₀ hpost
      (fun w hw => by
        obtain ⟨hwz, hwS⟩ := mem_erase.mp hw
        rcases eq_or_ne w y₀ with rfl | hwy
        · simp [sl₁, hwz, hℓ₀, Nat.one_le_of_lt h2₀]
        · simp only [sl₁, Function.update_of_ne hwz, Function.update_of_ne hwy]
          exact deletePrefixPost_storeLvl_bounds hwf hpost (mem_erase.mpr ⟨hwy, hwS⟩))
      (fun w hw => by have := hpost.storeLvl_outside w; dsimp only [sl₁]; grind)
      hsub₁ (fun w hwz hwy => by dsimp only [sl₁]; grind)
      (fun j _ hjm => by dsimp only [sl₁]; grind))
    hpost⟩

private theorem deletePreMid_spec_inWait (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    (hloads_prev : ∀ (j : ℕ) (_hj2 : 2 ≤ j) (hj : j ≤ ℓ₀ - 1),
      P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans (by omega))
        (P.ancestorAt hj (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀))).card)
    {z_id_prev : Fin (2 ^ P.idBits (ℓ₀ - 1))}
    (hlk : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) =
      some z_id_prev) :
    ∃ sl₁ : Fin P.paddedUniv → ℕ,
      DeletePreMidSpec scheme st
        (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
          (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀) z_id_prev).1
        d sl₁ z ℓ₀ hℓ₀ u₀ := by
  have hm_lt0 : ℓ₀ - 1 < ℓ₀ := by omega
  have hm_lt_d : ℓ₀ - 1 < P.depth := hm_lt0.trans_le hℓ₀
  have hz_act : z ∈ st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀ :=
    SeedAssignment.mem_activeAt_iff.mpr ⟨hz, hu₀⟩
  obtain ⟨hslz_lt, hz_prev_eq⟩ := hwf.nodeWait_lookup_some h2₀ hℓ₀ hz_act hlk
  have hnz_prev : st.seeds.nodeAt (ℓ₀ - 1) hm_lt_d.le z = P.ancestorAt hm_lt0.le u₀ := by
    rw [← hu₀, st.seeds.ancestorAt_nodeAt hm_lt0.le hℓ₀ z]
  obtain ⟨vz, hdz⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d z).mp hz)
  obtain ⟨_, _, sl₁, hpost⟩ :=
    deleteAndGetQuotient_spec hwf (ℓ₀ - 1) (by omega) hm_lt_d.le _ z vz hdz hnz_prev
      (by omega) hloads_prev
  rw [hz_prev_eq] at hpost
  have hsub₁ : ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
      fun w => ℓ₀ ≤ sl₁ w).card = P.nLow ℓ₀ := by
    have hset_eq : ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
        fun w => ℓ₀ ≤ sl₁ w) =
        (st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter fun w => ℓ₀ ≤ storeLvl w :=
      Finset.ext fun w => by
        have := fun hwz => (hpost.storeLvl_iff hwf (w := w) hwz hm_lt0).2
        grind
    rw [hset_eq]; exact subtree_stored_card_eq_nLow hwf h2₀ hℓ₀ u₀
  exact ⟨sl₁, deletePreMidSpec_of_post h2₀ hℓ₀ z_id_prev rfl
    (preSpliceValid_of_deletePrefix (storeLvl₁ := sl₁) hwf h2₀ hℓ₀ hu₀ hu₀ hpost
      (fun _ hw => deletePrefixPost_storeLvl_bounds hwf hpost hw)
      hpost.storeLvl_outside hsub₁ (fun _ _ _ => rfl)
      (fun _ _ _ => by rw [hpost.storeLvl_zero_z]; omega))
    hpost⟩

private theorem deletePreMidState_spec (hwf : st.WellFormedPadded scheme d storeLvl)
    (z : Fin P.paddedUniv) (hz : z ∈ P.paddedDom d) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    (seeds' : P.SeedAssignment)
    (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j w → seeds'.seed j hj w = st.seeds.seed j hj w)
    (hgood' : seeds'.AllGoodSeeds ((P.paddedDom d).erase z)) :
    ∃ sl₁ : Fin P.paddedUniv → ℕ,
      DeletePreMidSpec scheme st (deletePreMidState scheme st z h2₀ hℓ₀ u₀) d sl₁ z ℓ₀ hℓ₀ u₀ := by
  have hloads_prev : ∀ (j : ℕ) (_hj2 : 2 ≤ j) (hj : j ≤ ℓ₀ - 1),
      P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans (by omega))
        (P.ancestorAt hj (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀))).card := fun j _ hj => by
    rw [P.ancestorAt_trans hj (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀]
    exact ancestor_loads_gt_nLow_of_delete hz hℓ₀ hu₀ houtside hgood' (hj.trans (by omega))
  dsimp only [deletePreMidState]
  rcases hlk : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) with
    _ | z_id_prev
  · have hslz_ge :=
      hwf.nodeWait_lookup_none h2₀ hℓ₀ (SeedAssignment.mem_activeAt_iff.mpr ⟨hz, hu₀⟩) hlk
    have hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).dom.Nonempty := by
      have hload0 := ancestor_loads_gt_nLow_of_delete hz hℓ₀ hu₀ houtside hgood' le_rfl
      rw [P.ancestorAt_refl] at hload0
      exact hwf.nodeWait_dom_nonempty h2₀ hℓ₀ hload0
    dsimp only; rw [dite_eq_left hne]
    exact deletePreMid_spec_pop hwf hz h2₀ hℓ₀ hu₀ hloads_prev hslz_ge hne
  · exact deletePreMid_spec_inWait hwf hz h2₀ hℓ₀ hu₀ hloads_prev hlk

end DeleteSplice

section RehashDelete

variable {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
  (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
  (hwf : st.WellFormedPadded scheme d storeLvl)
  (z : Fin P.paddedUniv) (hz : z ∈ P.paddedDom d)
  {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
  (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
  (seeds' : P.SeedAssignment)
  (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j w → seeds'.seed j hj w = st.seeds.seed j hj w)
  (hgood' : seeds'.AllGoodSeeds ((P.paddedDom d).erase z))

/-- Intermediate pure-model step toward `#5349`: this formalization's post-deletion
subtree-splicing construction combining an `Algorithm 3` prefix step (`deleteAndGetQuotient`) above
`ℓ₀` with `rehashSubtreeOfPre` (based on `Algorithm 4`, lines 6–10, under caller-supplied validated
seeds; [LiLiangYuZhou2024, Sections 5.3 & 5.5], PDF pp. 31 and 34 / printed pp. 30 and 33). Takes
`InSubtree ℓ₀ u₀` (`u₀ = st.seeds.nodeAt ℓ₀ hℓ₀ z`) components from a whole-domain canonical build
and rebuilds the `ℓ₀ - 1` strict ancestor nodes onto `Function.update d z none` under replacement
seeds `seeds'` validated solely on `(P.paddedDom d).erase z`, returning identical `TreeState`
components at all other nodes. Uniform seed sampling, failed-seed rejection, and recursive
resampling remain out of scope (`#5349`). -/
noncomputable def rehashSubtreeDelete : P.TreeState :=
  if h2₀ : 2 ≤ ℓ₀ then
    let st_mid := deletePreMidState scheme st z h2₀ hℓ₀ u₀
    have hspec := Classical.choose_spec
      (deletePreMidState_spec hwf z hz h2₀ hℓ₀ u₀ hu₀ seeds' houtside hgood')
    st_mid.rehashSubtreeOfPre hspec.pre seeds'
      (fun j hj w hnot => hspec.seeds_eq ▸ houtside j hj w hnot)
      ((P.paddedDom_update_none d z).symm ▸ hgood')
  else
    st.rehashSubtreeOfPre (preSpliceValid_deleteMem_le_one hwf h2₀ hℓ₀ hu₀) seeds' houtside
      ((P.paddedDom_update_none d z).symm ▸ hgood')

/-- Intermediate pure-model specification step toward `#5349`: `rehashSubtreeDelete` satisfies
`SplicePost` on `Function.update d z none` (preservation and equality of returned `TreeState`
components off `InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path). -/
theorem rehashSubtreeDelete_spec :
    SplicePost scheme st
      (st.rehashSubtreeDelete hwf z hz hℓ₀ u₀ hu₀ seeds' houtside hgood')
      (Function.update d z none) ℓ₀ u₀ seeds' := by
  dsimp only [rehashSubtreeDelete]
  by_cases h2₀ : 2 ≤ ℓ₀
  · rw [dite_eq_left h2₀]
    set st_mid := deletePreMidState scheme st z h2₀ hℓ₀ u₀
    have hspec := Classical.choose_spec
      (deletePreMidState_spec hwf z hz h2₀ hℓ₀ u₀ hu₀ seeds' houtside hgood')
    have hsp := st_mid.rehashSubtreeOfPre_spec hspec.pre seeds'
      (fun j hj w hnot => hspec.seeds_eq ▸ houtside j hj w hnot)
      ((P.paddedDom_update_none d z).symm ▸ hgood')
    exact
      { sentCount := hsp.sentCount.trans hspec.sentCount_eq
        seeds := hsp.seeds, wellFormedPadded := hsp.wellFormedPadded
        untouched_roots := fun u₁ hsub hanc =>
          (hsp.untouched_roots u₁ hsub hanc).trans (hspec.untouched_roots u₁ hanc)
        untouched_inner := fun {ℓ} h2 hlt w hsub hanc =>
          (hsp.untouched_inner h2 hlt w hsub hanc).trans (hspec.untouched_inner h2 hlt w hanc)
        untouched_leaves := fun w hsub =>
          (hsp.untouched_leaves w hsub).trans (congrFun hspec.leaves_eq w) }
  · rw [dite_eq_right h2₀]
    exact st.rehashSubtreeOfPre_spec _ seeds' houtside _

end RehashDelete

/-! ## Section 2: Internal padded updates with localized subtree seed repair -/

private structure LocalizedSeedRepair (seeds : P.SeedAssignment)
    (S' : Finset (Fin P.paddedUniv)) (z : Fin P.paddedUniv) where
  level : ℕ
  level_le : level ≤ P.depth
  bad_at_key : ¬ P.IsGoodNodeSeed level
    (seeds.seed level level_le (seeds.nodeAt level level_le z))
    (seeds.primSetAt S' level level_le (seeds.nodeAt level level_le z))
  seeds' : P.SeedAssignment
  outside_eq : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
    ¬ P.InSubtree level (seeds.nodeAt level level_le z) j w →
      seeds'.seed j hj w = seeds.seed j hj w
  good_new : seeds'.AllGoodSeeds S'

open scoped Classical in
private noncomputable def localizedSeedRepair (hcr : P.ConcentrationReady)
    {seeds : P.SeedAssignment} {S_cur S' : Finset (Fin P.paddedUniv)} {z : Fin P.paddedUniv}
    (hgood : seeds.AllGoodSeeds S_cur) (hcard' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    (hdiff_z : ∀ y, (y ∈ S' ↔ y ∈ S_cur) ∨ y = z)
    (hnot_good : ¬ seeds.AllGoodSeeds S') : LocalizedSeedRepair seeds S' z :=
  have h_bad := exists_hasBadSeedOn_of_not_allGoodSeeds hcard' hnot_good
  let ℓ₀ := Nat.find h_bad
  have hspec := Nat.find_spec h_bad
  have hℓ₀ : ℓ₀ ≤ P.depth := hspec.1
  let u₀ := seeds.nodeAt ℓ₀ hℓ₀ z
  have hdiff : ∀ y, (y ∈ S' ↔ y ∈ S_cur) ∨ seeds.nodeAt ℓ₀ hℓ₀ y = u₀ := fun y =>
    (hdiff_z y).elim Or.inl fun hy => Or.inr (congrArg (seeds.nodeAt ℓ₀ hℓ₀) hy)
  have hbelow : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (seeds.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))
        (seeds.primSetAt S' j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀)) := fun j hj => by
    by_contra hnot; exact Nat.find_min h_bad hj ⟨hj.le.trans hℓ₀, P.ancestorAt hj.le u₀, hnot⟩
  let hex := exists_allGoodSeeds_localized hcr seeds hgood hcard' hℓ₀ u₀ hdiff hbelow
  have hch := Classical.choose_spec hex
  { level := ℓ₀, level_le := hℓ₀
    bad_at_key := not_isGoodNodeSeed_at_changed hgood hdiff_z hℓ₀ hspec.2.choose_spec
    seeds' := Classical.choose hex, outside_eq := hch.1, good_new := hch.2 }

/-- Witness that `st'` localized a subtree repair of `st` to `(ℓ₀, st.seeds.nodeAt ℓ₀ hℓ₀ key)`
for updated padded domain `S'`, preserving all outside seeds and asserting equality of returned
`TreeState` components (`roots`, `inner`, `leaves`) off `InSubtree ℓ₀ (nodeAt ℓ₀ key)` and off
its strict ancestor path (strict ancestor roots/inner nodes at levels `< ℓ₀` are excluded because
rebuilding the subtree — and prefix deletion above `ℓ₀` — may rebuild those ancestors). -/
structure LocalizedSubtreeRepair
    (st st' : P.TreeState) (S' : Finset (Fin P.paddedUniv)) (key : Fin P.paddedUniv)
    (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth) : Prop where
  /-- The pre-update seed at the splice root `(ℓ₀, st.seeds.nodeAt ℓ₀ hℓ₀ key)` fails
  `IsGoodNodeSeed` on the post-update domain `S'`. -/
  bad_at_key : ¬ P.IsGoodNodeSeed ℓ₀
    (st.seeds.seed ℓ₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key))
    (st.seeds.primSetAt S' ℓ₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key))
  /-- Every node outside `InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key)` retains its seed in `st'`. -/
  outside_seeds : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) j w →
      st'.seeds.seed j hj w = st.seeds.seed j hj w
  /-- Equality of returned root components `st'.roots u₁ = st.roots u₁` outside the spliced
  subtree and off `key`'s strict ancestor path (`1 < ℓ₀` excludes `key`'s root ancestor, which may
  be rebuilt when `2 ≤ ℓ₀`). -/
  untouched_roots : ∀ (u₁ : Fin (P.numNodes 1)),
    ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) 1 u₁ →
    (∀ hlt₀ : 1 < ℓ₀, u₁ ≠ P.ancestorAt hlt₀.le (st.seeds.nodeAt ℓ₀ hℓ₀ key)) →
    st'.roots u₁ = st.roots u₁
  /-- Equality of returned inner-node components `st'.inner ℓ _ _ w = st.inner ℓ _ _ w` outside the
  spliced subtree and off `key`'s strict ancestor path (`ℓ < ℓ₀` excludes strict ancestors of the
  splice root, which may be rebuilt when `2 ≤ ℓ₀`). -/
  untouched_inner : ∀ {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (w : Fin (P.numNodes ℓ)),
    ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) ℓ w →
    (∀ hlt₀ : ℓ < ℓ₀, w ≠ P.ancestorAt hlt₀.le (st.seeds.nodeAt ℓ₀ hℓ₀ key)) →
    st'.inner ℓ h2 hlt w = st.inner ℓ h2 hlt w
  /-- Equality of returned leaf components `st'.leaves w = st.leaves w` outside the spliced
  subtree (leaves at `P.depth ≥ ℓ₀` are never strict ancestors of the splice root). -/
  untouched_leaves : ∀ (w : Fin (P.numNodes P.depth)),
    ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) P.depth w → st'.leaves w = st.leaves w

private theorem localizedUpdate_of_splice
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st st' : P.TreeState} {S' : Finset (Fin P.paddedUniv)} {d' : P.PaddedDict}
    {key : Fin P.paddedUniv} (rep : LocalizedSeedRepair st.seeds S' key)
    (hsp : SplicePost scheme st st' d' rep.level
      (st.seeds.nodeAt rep.level rep.level_le key) rep.seeds') :
    st'.sentCount = st.sentCount ∧
    (st'.seeds = st.seeds ∨
      ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth), LocalizedSubtreeRepair st st' S' key ℓ₀ hℓ₀) ∧
    ∃ storeLvl' : Fin P.paddedUniv → ℕ, st'.WellFormedPadded scheme d' storeLvl' :=
  ⟨hsp.sentCount,
    Or.inr ⟨rep.level, rep.level_le,
      { bad_at_key := rep.bad_at_key
        outside_seeds := fun j hj w hnot => hsp.seeds ▸ rep.outside_eq j hj w hnot
        untouched_roots := hsp.untouched_roots
        untouched_inner := hsp.untouched_inner
        untouched_leaves := hsp.untouched_leaves }⟩,
    hsp.wellFormedPadded⟩

open scoped Classical in
/-- Internal fresh-key insertion on `st` (contract: `WellFormedPadded`, `x ∉ paddedDom d`, and
`#S' ∈ [nLow 0, nHigh 0]`): runs `normalInsertFresh` when `st.seeds` stays good on
`Insert.insert x S`, and otherwise invokes `st.rehashSubtreeInsert` (this formalization's
post-insertion subtree-splicing construction based on `Algorithm 4`, lines 6–10) at the highest
failing node `(ℓ₀, nodeAt ℓ₀ x)` using `Classical.choose` to supply validated replacement seeds.
Carries no blanket no-op guarantee on arbitrary malformed states. -/
noncomputable def rawInsertFresh (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (x : Fin P.paddedUniv) (v : Fin P.valBound) : P.TreeState :=
  (fun d_cur : P.PaddedDict =>
    let S_cur := P.paddedDom d_cur
    let S' := Insert.insert x S_cur
    if h_wf : ∃ storeLvl, st.WellFormedPadded scheme d_cur storeLvl ∧
        x ∉ S_cur ∧ (P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) then
      have ⟨hwf, hx_fresh, hcard'⟩ := Classical.choose_spec h_wf
      if hgood' : st.seeds.AllGoodSeeds S' then
        st.normalInsertFresh hwf x v hx_fresh hgood'
      else
        let rep := localizedSeedRepair hcr hwf.goodSeeds hcard'
          (fun y => by grind) hgood'
        st.rehashSubtreeInsert hwf x hx_fresh v rep.level_le
          (st.seeds.nodeAt rep.level rep.level_le x) rfl rep.seeds' rep.outside_eq rep.good_new
    else st) (st.rawQuery scheme)

open scoped Classical in
/-- `rawInsertFresh` preserves `WellFormedPadded` and sentinel count, and either keeps all seeds
unchanged (normal path) or repairs only a failing subtree `(ℓ₀, nodeAt ℓ₀ x)` via
`LocalizedSubtreeRepair` (intermediate pure-model step toward `#5349`). -/
theorem wellFormedPadded_rawInsertFresh (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {x : Fin P.paddedUniv} (hx_fresh : x ∉ P.paddedDom d) (v : Fin P.valBound)
    (hcard' : P.nLow 0 ≤ #(Insert.insert x (P.paddedDom d)) ∧
      #(Insert.insert x (P.paddedDom d)) ≤ P.nHigh 0) :
    let st' := st.rawInsertFresh hcr scheme x v
    st'.sentCount = st.sentCount ∧
    (st'.seeds = st.seeds ∨
      ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth),
        LocalizedSubtreeRepair st st' (Insert.insert x (P.paddedDom d)) x ℓ₀ hℓ₀) ∧
    ∃ storeLvl' : Fin P.paddedUniv → ℕ,
      st'.WellFormedPadded scheme (Function.update d x (some v)) storeLvl' := by
  have hd_eq : st.rawQuery scheme = d := funext (st.rawQuery_eq hwf)
  let S' := Insert.insert x (P.paddedDom d)
  have h_wf : ∃ sl, st.WellFormedPadded scheme d sl ∧
      x ∉ P.paddedDom d ∧ (P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) := ⟨storeLvl, hwf, hx_fresh, hcard'⟩
  dsimp only [rawInsertFresh]; rw [hd_eq]
  rw [dite_eq_left h_wf]
  have ⟨hwf₀, hx₀, hcard₀⟩ := Classical.choose_spec h_wf
  by_cases hgood' : st.seeds.AllGoodSeeds S'
  · rw [dite_eq_left hgood']
    exact ⟨st.sentCount_normalInsertFresh hwf₀ x v hx₀ hgood',
      Or.inl (st.seeds_normalInsertFresh hwf₀ x v hx₀ hgood'),
      _, st.wellFormedPadded_normalInsertFresh hwf₀ x v hx₀ hgood'⟩
  · rw [dite_eq_right hgood']
    let rep := localizedSeedRepair (z := x) hcr hwf₀.goodSeeds hcard₀
      (fun y => by dsimp only [S']; grind) hgood'
    exact localizedUpdate_of_splice rep
      (st.rehashSubtreeInsert_spec hwf₀ x hx₀ v rep.level_le _ rfl
        rep.seeds' rep.outside_eq rep.good_new)

open scoped Classical in
/-- Internal **member-only** deletion on `st` (contract: `WellFormedPadded`, `z ∈ paddedDom d`,
and `#S' ∈ [nLow 0, nHigh 0]`): runs `normalDeleteMem` (`Algorithm 3`) when `st.seeds` stays good
on `S.erase z`, and otherwise invokes `st.rehashSubtreeDelete` (`Algorithm 3` prefix step +
`rehashSubtreeOfPre`, based on `Algorithm 4`, lines 6–10) at `(ℓ₀, nodeAt ℓ₀ z)` using
`Classical.choose` to supply validated replacement seeds. Because the `AllGoodSeeds S'` branch
runs `normalDeleteMem` by compressed ID without checking membership or `WellFormedPadded`, this raw
helper is not a no-op on absent keys or malformed states (external `TreeState.delete` guards exact
membership first). -/
noncomputable def rawDeleteMem (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (z : Fin P.paddedUniv) : P.TreeState :=
  (fun d_cur : P.PaddedDict =>
    let S_cur := P.paddedDom d_cur
    let S' := S_cur.erase z
    if hgood' : st.seeds.AllGoodSeeds S' then
      st.normalDeleteMem scheme z
    else if h_wf : ∃ storeLvl, st.WellFormedPadded scheme d_cur storeLvl ∧
        z ∈ S_cur ∧ (P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) then
      have ⟨hwf, hz, hcard'⟩ := Classical.choose_spec h_wf
      let rep := localizedSeedRepair hcr hwf.goodSeeds hcard' (fun y => by grind) hgood'
      st.rehashSubtreeDelete hwf z hz rep.level_le
        (st.seeds.nodeAt rep.level rep.level_le z) rfl rep.seeds' rep.outside_eq rep.good_new
    else st) (st.rawQuery scheme)

open scoped Classical in
/-- `rawDeleteMem` preserves `WellFormedPadded` and sentinel count, and either keeps all seeds
unchanged (normal path) or repairs only a failing subtree `(ℓ₀, nodeAt ℓ₀ z)` via
`LocalizedSubtreeRepair` (intermediate pure-model step toward `#5349`). -/
theorem wellFormedPadded_rawDeleteMem (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d)
    (hcard' : P.nLow 0 ≤ #((P.paddedDom d).erase z) ∧
      #((P.paddedDom d).erase z) ≤ P.nHigh 0) :
    let st' := st.rawDeleteMem hcr scheme z
    st'.sentCount = st.sentCount ∧
    (st'.seeds = st.seeds ∨
      ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth),
        LocalizedSubtreeRepair st st' ((P.paddedDom d).erase z) z ℓ₀ hℓ₀) ∧
    ∃ storeLvl' : Fin P.paddedUniv → ℕ,
      st'.WellFormedPadded scheme (Function.update d z none) storeLvl' := by
  have hd_eq : st.rawQuery scheme = d := funext (st.rawQuery_eq hwf)
  let S' := (P.paddedDom d).erase z
  dsimp only [rawDeleteMem]; rw [hd_eq]
  by_cases hgood' : st.seeds.AllGoodSeeds S'
  · rw [dite_eq_left hgood']
    obtain ⟨hsc, hsd, sl', hwf'⟩ := wellFormedPadded_normalDeleteMem hwf hz hgood'
    exact ⟨hsc, Or.inl hsd, sl', hwf'⟩
  · rw [dite_eq_right hgood']
    have h_wf : ∃ sl, st.WellFormedPadded scheme d sl ∧
        z ∈ P.paddedDom d ∧ (P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) := ⟨storeLvl, hwf, hz, hcard'⟩
    rw [dite_eq_left h_wf]
    have ⟨hwf₀, hz₀, hcard₀⟩ := Classical.choose_spec h_wf
    let rep := localizedSeedRepair (z := z) hcr hwf₀.goodSeeds hcard₀
      (fun y => by dsimp only [S']; grind) hgood'
    exact localizedUpdate_of_splice rep
      (st.rehashSubtreeDelete_spec hwf₀ z hz₀ rep.level_le _ rfl
        rep.seeds' rep.outside_eq rep.good_new)

theorem WellFormedPadded.withSentCount
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (sc : ℕ) :
    ({ st with sentCount := sc } : P.TreeState).WellFormedPadded scheme d storeLvl :=
  { goodSeeds := by simpa using hwf.goodSeeds
    storeLvl_bounds := hwf.storeLvl_bounds
    storeLvl_outside := hwf.storeLvl_outside
    dom_eq := fun ℓ h1 hℓ u => by simpa using hwf.dom_eq ℓ h1 hℓ u
    query_eq_of_storeLvl := fun ℓ h1 hℓ u x vx hdx hnx hsl => by
      simpa using hwf.query_eq_of_storeLvl ℓ h1 hℓ u x vx hdx (by simpa using hnx) hsl
    inner_full := hwf.inner_full
    wait_dom_eq := fun ℓ h2 hℓ u => by simpa using hwf.wait_dom_eq ℓ h2 hℓ u
    wait_lookup_eq := fun ℓ h2 hℓ u x hx hsl => by
      simpa using hwf.wait_lookup_eq ℓ h2 hℓ u x (by simpa using hx) hsl }

end TreeState

/-! ## Section 3: External Dictionary Interface (`initTree`, `insert`, `delete`) -/

theorem nLow_zero_eq (P : TreeSchedule) : P.nLow 0 = P.cap - 1 := by rfl

theorem nHigh_zero_eq (P : TreeSchedule) : P.nHigh 0 = P.cap := by rfl

/-- Initialize an empty external dictionary (`Dictionary.empty P.univ`) padded with `P.cap`
sentinel keys (`Section 4, Footnote 5` & `Section 5`). -/
noncomputable def initTree (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) : P.TreeState :=
  have hm := P.matchesExternal_initPaddedDict
  have hcard0 : P.nLow 0 ≤ #(P.paddedDom P.initPaddedDict) ∧
      #(P.paddedDom P.initPaddedDict) ≤ P.nHigh 0 := by
    rw [P.nLow_zero_eq, P.nHigh_zero_eq]
    exact ⟨hm.card_lo, hm.card_hi⟩
  let hex := exists_allGoodSeeds hcr hcard0
  P.buildTreeFromSeeds scheme P.initPaddedDict P.cap (Classical.choose hex)
    (Classical.choose_spec hex)

/-- **`initTree` satisfies `WellFormed` for `Dictionary.empty P.univ`**. -/
theorem wellFormed_initTree (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) :
    (P.initTree hcr scheme).WellFormed scheme (Dictionary.empty P.univ) := by
  exact ⟨P.initPaddedDict, _, P.sentCount_buildTreeFromSeeds .. ▸ P.matchesExternal_initPaddedDict,
    P.wellFormedPadded_buildTreeFromSeeds scheme P.initPaddedDict P.cap _ _⟩

@[simp]
theorem query_initTree (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (u : Fin P.univ) :
    (P.initTree hcr scheme).query scheme u = none :=
  TreeState.query_eq_apply (P.wellFormed_initTree hcr scheme) u

private theorem MatchesExternal.update_real {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    (u : Fin P.univ) (o : Option (Fin P.valBound))
    (hlo : P.cap - 1 ≤ #(P.paddedDom (Function.update d (P.embedReal u) o)))
    (hhi : #(P.paddedDom (Function.update d (P.embedReal u) o)) ≤ P.cap) :
    P.MatchesExternal (Function.update d (P.embedReal u) o) sc
      (Function.update dict u (o.map Fin.val)) :=
  { sentCount_le := hm.sentCount_le, card_lo := hlo, card_hi := hhi
    real_eq := fun u' => by
      rcases eq_or_ne u' u with rfl | hu
      · simp
      · simp [hu, P.embedReal_injective.ne hu, hm.real_eq u']
    sentinel_eq := fun y hy => by
      rw [Function.update_of_ne (by intro h; subst h; have := u.isLt; grind), hm.sentinel_eq y hy] }

theorem MatchesExternal.overwrite {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hmem : (d (P.embedReal u)).isSome) (v : Fin P.valBound) :
    P.MatchesExternal (Function.update d (P.embedReal u) (some v)) sc
      (Function.update dict u (some v.val)) := by
  have hdom_eq : P.paddedDom (Function.update d (P.embedReal u) (some v)) = P.paddedDom d := by
    rw [P.paddedDom_update_some, insert_eq_of_mem ((P.mem_paddedDom_iff d _).mpr hmem)]
  exact hm.update_real u (some v) (hdom_eq ▸ hm.card_lo) (hdom_eq ▸ hm.card_hi)

theorem MatchesExternal.insert_fresh_lt {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hx_fresh : P.embedReal u ∉ P.paddedDom d)
    (hlt_pad : #(P.paddedDom d) < P.cap) (v : Fin P.valBound) :
    P.MatchesExternal (Function.update d (P.embedReal u) (some v)) sc
      (Function.update dict u (some v.val)) := by
  have hdom' : #(P.paddedDom (Function.update d (P.embedReal u) (some v))) = P.cap := by
    rw [P.paddedDom_update_some, card_insert_of_notMem hx_fresh]; have := hm.card_lo; omega
  exact hm.update_real u (some v) (by omega) (by omega)

/-- Under `MatchesExternal d sc dict`, sentinel key `i` lies in `paddedDom d` iff `i.val < sc`. -/
theorem MatchesExternal.sentinelKey_mem_paddedDom_iff {P : TreeSchedule}
    {d : P.PaddedDict} {sc : ℕ} {dict : Dictionary.State P.univ}
    (hm : P.MatchesExternal d sc dict) (i : Fin P.cap) :
    P.sentinelKey i ∈ P.paddedDom d ↔ i.val < sc := by
  rw [P.mem_paddedDom_iff, hm.sentinel_eq _ (by grind)]
  by_cases hlt : i.val < sc <;> simp [hlt]

/-- Erasing a member from a size-`P.cap` padded domain keeps cardinality in `[nLow 0, nHigh 0]`. -/
theorem card_erase_bounds_of_eq_cap {P : TreeSchedule} {S : Finset (Fin P.paddedUniv)}
    {z : Fin P.paddedUniv} (hz : z ∈ S) (hcard : #S = P.cap) :
    P.nLow 0 ≤ #(S.erase z) ∧ #(S.erase z) ≤ P.nHigh 0 := by
  rw [card_erase_of_mem hz]
  grind

/-- Inserting a fresh key into a padded domain of size `P.cap - 1` keeps cardinality in
`[nLow 0, nHigh 0]`. -/
theorem card_insert_bounds_of_eq_pred_cap {P : TreeSchedule}
    {S : Finset (Fin P.paddedUniv)} {x : Fin P.paddedUniv}
    (hx_fresh : x ∉ S) (hcard : #S = P.cap - 1) :
    P.nLow 0 ≤ #(Insert.insert x S) ∧ #(Insert.insert x S) ≤ P.nHigh 0 := by
  rw [card_insert_of_notMem hx_fresh]
  grind

private theorem MatchesExternal.pop_sentinel {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    (hnot_lt : ¬ #(P.paddedDom d) < P.cap) (hsc : 0 < sc ∧ sc ≤ P.cap) :
    let s_last := P.sentinelKey ⟨sc - 1, by omega⟩
    P.MatchesExternal (Function.update d s_last none) (sc - 1) dict ∧
      #(P.paddedDom (Function.update d s_last none)) = P.cap - 1 := by
  intro s_last
  have hcard_d : #(P.paddedDom d) = P.cap := by have := hm.card_hi; omega
  have hs_mem : s_last ∈ P.paddedDom d :=
    (hm.sentinelKey_mem_paddedDom_iff ⟨sc - 1, by omega⟩).mpr (by dsimp; omega)
  have hdom₁ : #(P.paddedDom (Function.update d s_last none)) = P.cap - 1 := by
    rw [P.paddedDom_update_none, card_erase_of_mem hs_mem, hcard_d]
  refine ⟨
    { sentCount_le := by omega, card_lo := by omega, card_hi := by omega
      real_eq := fun u' => by
        rw [Function.update_of_ne (P.embedReal_ne_sentinelKey u' _), hm.real_eq u']
      sentinel_eq := fun y hy => by
        rcases eq_or_ne y s_last with rfl | hys
        · rw [Function.update_self, ite_eq_right (by dsimp only [s_last]; grind)]
        · rw [Function.update_of_ne hys, hm.sentinel_eq y hy]
          have : y.val ≠ P.univ + (sc - 1) := fun hv =>
            hys (Fin.ext (by dsimp only [s_last]; grind))
          split_ifs <;> first | rfl | omega }, hdom₁⟩

theorem MatchesExternal.insert_fresh_full {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hx_fresh : P.embedReal u ∉ P.paddedDom d)
    (hnot_lt : ¬ #(P.paddedDom d) < P.cap) (hsc : 0 < sc ∧ sc ≤ P.cap) (v : Fin P.valBound) :
    let s_last := P.sentinelKey ⟨sc - 1, by omega⟩
    P.MatchesExternal (Function.update (Function.update d s_last none) (P.embedReal u) (some v))
      (sc - 1) (Function.update dict u (some v.val)) := by
  intro s_last
  obtain ⟨hm₁, hdom₁⟩ := hm.pop_sentinel hnot_lt hsc
  exact hm₁.insert_fresh_lt (by grind) (by grind) v

theorem MatchesExternal.delete_ge {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hx_dom : P.embedReal u ∈ P.paddedDom d)
    (hge_cap : P.cap ≤ #(P.paddedDom d)) :
    P.MatchesExternal (Function.update d (P.embedReal u) none) sc
      (Function.update dict u none) := by
  have hdom' : #(P.paddedDom (Function.update d (P.embedReal u) none)) = P.cap - 1 := by
    rw [P.paddedDom_update_none, card_erase_of_mem hx_dom]; have := hm.card_hi; omega
  exact hm.update_real u none (by omega) (by omega)

private theorem MatchesExternal.push_sentinel {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    (hnot_ge : ¬ P.cap ≤ #(P.paddedDom d)) (hsc_lt : sc < P.cap) :
    let s_new := P.sentinelKey ⟨sc, hsc_lt⟩
    P.MatchesExternal (Function.update d s_new (some ⟨0, P.val_pos⟩)) (sc + 1) dict ∧
      #(P.paddedDom (Function.update d s_new (some ⟨0, P.val_pos⟩))) = P.cap := by
  intro s_new
  have hcard_d : #(P.paddedDom d) = P.cap - 1 := by have := hm.card_lo; omega
  have hs_fresh : s_new ∉ P.paddedDom d :=
    mt (hm.sentinelKey_mem_paddedDom_iff ⟨sc, hsc_lt⟩).mp (by dsimp; omega)
  have hdom₁ : #(P.paddedDom (Function.update d s_new (some ⟨0, P.val_pos⟩))) = P.cap := by
    rw [P.paddedDom_update_some, card_insert_of_notMem hs_fresh]; grind
  refine ⟨
    { sentCount_le := by omega, card_lo := by omega, card_hi := by omega
      real_eq := fun u' => by
        rw [Function.update_of_ne (P.embedReal_ne_sentinelKey u' _), hm.real_eq u']
      sentinel_eq := fun y hy => by
        rcases eq_or_ne y s_new with rfl | hys
        · rw [Function.update_self, ite_eq_left (by dsimp only [s_new]; grind)]
        · rw [Function.update_of_ne hys, hm.sentinel_eq y hy]
          have : y.val ≠ P.univ + sc := fun hv => hys (Fin.ext (by dsimp only [s_new]; grind))
          split_ifs <;> first | rfl | omega }, hdom₁⟩

theorem MatchesExternal.delete_lt {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hx_dom : P.embedReal u ∈ P.paddedDom d)
    (hnot_ge : ¬ P.cap ≤ #(P.paddedDom d)) (hsc_lt : sc < P.cap) :
    let s_new := P.sentinelKey ⟨sc, hsc_lt⟩
    P.MatchesExternal
      (Function.update (Function.update d s_new (some ⟨0, P.val_pos⟩)) (P.embedReal u) none)
      (sc + 1) (Function.update dict u none) := by
  intro s_new
  obtain ⟨hm₁, hdom₁⟩ := hm.push_sentinel hnot_ge hsc_lt
  exact hm₁.delete_ge (by grind) (by omega)

namespace TreeState

variable {P : TreeSchedule}

/-- Insert or overwrite external key `u : Fin P.univ` with bounded value `v : Fin P.valBound`,
maintaining sentinel padding in `{cap - 1, cap}` (`Section 5.3`). On valid (`WellFormed`) states,
fresh insertion at full capacity (`(dom dict).card = P.cap`, where `sentCount = 0` and
`#(paddedDom d) = P.cap`) is a guarded no-op via the final `else` branch; arbitrary malformed
states have no blanket no-op guarantee. Uses `Classical.choose` inside `rawInsertFresh` /
`rawDeleteMem` to select validated replacement seeds on subtree-reconstruction branches. -/
noncomputable def insert (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin P.univ) (v : Fin P.valBound) : P.TreeState :=
  let x := P.embedReal u
  if (st.rawQuery scheme x).isSome then
    st.rawOverwrite scheme x v
  else if #(P.paddedDom (st.rawQuery scheme)) < P.cap then
    st.rawInsertFresh hcr scheme x v
  else if hsc : 0 < st.sentCount ∧ st.sentCount ≤ P.cap then
    let s_last := P.sentinelKey ⟨st.sentCount - 1, by omega⟩
    let st₁ : P.TreeState :=
      { st.rawDeleteMem hcr scheme s_last with sentCount := st.sentCount - 1 }
    st₁.rawInsertFresh hcr scheme x v
  else
    st

/-- **External `insert` preserves `WellFormed`** (either overwriting an existing key `u ∈ dom dict`
or inserting a fresh key when `(dom dict).card < P.cap`). -/
theorem wellFormed_insert (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    (u : Fin P.univ) (v : Fin P.valBound)
    (hcap : u ∈ Dictionary.dom dict ∨ (Dictionary.dom dict).card < P.cap) :
    (st.insert hcr scheme u v).WellFormed scheme (Function.update dict u (some v.val)) := by
  obtain ⟨d, storeLvl, hm, hwfp⟩ := hwf
  have hd_eq : st.rawQuery scheme = d := funext (st.rawQuery_eq hwfp)
  let x := P.embedReal u
  have hreal_iff : (d x).isSome ↔ u ∈ Dictionary.dom dict := by
    simp only [Dictionary.dom, mem_filter, Finset.mem_univ, true_and, ← hm.real_eq u,
      Option.isSome_map, x]
  simp only [insert, hd_eq]
  by_cases hmem : (d x).isSome
  · rw [ite_eq_left hmem]
    have hx_dom : x ∈ P.paddedDom d := (P.mem_paddedDom_iff d x).mpr hmem
    exact ⟨Function.update d x (some v), storeLvl,
      st.sentCount_rawOverwrite _ _ _ ▸ hm.overwrite hmem v,
      st.wellFormedPadded_rawOverwrite hwfp hx_dom v⟩
  · rw [ite_eq_right hmem]
    have hu_not_dom : u ∉ Dictionary.dom dict := mt hreal_iff.mpr hmem
    have hlt_cap : (Dictionary.dom dict).card < P.cap := hcap.resolve_left hu_not_dom
    have hx_fresh : x ∉ P.paddedDom d := mt (P.mem_paddedDom_iff d x).mp hmem
    by_cases hlt_pad : #(P.paddedDom d) < P.cap
    · rw [ite_eq_left hlt_pad]
      have hcard_d : #(P.paddedDom d) = P.cap - 1 := by have := hm.card_lo; omega
      obtain ⟨hsc, _, sl', hwfp'⟩ :=
        st.wellFormedPadded_rawInsertFresh hcr hwfp hx_fresh v
          (card_insert_bounds_of_eq_pred_cap hx_fresh hcard_d)
      exact ⟨Function.update d x (some v), sl', hsc ▸ hm.insert_fresh_lt hx_fresh hlt_pad v, hwfp'⟩
    · rw [ite_eq_right hlt_pad]
      have hcard_d : #(P.paddedDom d) = P.cap := by have := hm.card_hi; omega
      have hsum_d := P.card_paddedDom_eq hm
      have hsc_ok : 0 < st.sentCount ∧ st.sentCount ≤ P.cap := ⟨by omega, hm.sentCount_le⟩
      rw [dite_eq_left hsc_ok]
      let s_last := P.sentinelKey ⟨st.sentCount - 1, by omega⟩
      have hs_mem : s_last ∈ P.paddedDom d :=
        (hm.sentinelKey_mem_paddedDom_iff ⟨st.sentCount - 1, by omega⟩).mpr (by dsimp; omega)
      obtain ⟨_, _, sl₁, hwfp₁⟩ :=
        st.wellFormedPadded_rawDeleteMem hcr hwfp hs_mem
          (card_erase_bounds_of_eq_cap hs_mem hcard_d)
      have hx_fresh₁ :=
        P.paddedDom_update_none d s_last ▸ Finset.notMem_mono (erase_subset _ _) hx_fresh
      obtain ⟨hsc₂, _, sl₂, hwfp₂⟩ :=
        wellFormedPadded_rawInsertFresh hcr (hwfp₁.withSentCount (st.sentCount - 1)) hx_fresh₁ v
          (card_insert_bounds_of_eq_pred_cap hx_fresh₁ (hm.pop_sentinel hlt_pad hsc_ok).2)
      exact ⟨_, sl₂, hsc₂ ▸ hm.insert_fresh_full hx_fresh hlt_pad hsc_ok v, hwfp₂⟩

/-- **Lookup after `insert` satisfies `Function.update`**. -/
theorem query_insert (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    (u : Fin P.univ) (v : Fin P.valBound)
    (hcap : u ∈ Dictionary.dom dict ∨ (Dictionary.dom dict).card < P.cap)
    (u' : Fin P.univ) :
    (st.insert hcr scheme u v).query scheme u' =
      Function.update (st.query scheme) u (some v.val) u' := by
  rw [query_eq_apply (st.wellFormed_insert hcr hwf u v hcap) u', funext (query_eq_apply hwf)]

/-- Delete external key `u : Fin P.univ`, maintaining sentinel padding in `{cap - 1, cap}`
(`Section 5.3` & `Algorithm 3`). On valid (`WellFormed`) states, deleting an absent key is a
guarded no-op via the exact `rawQuery` membership check before invoking member-only
`rawDeleteMem`; arbitrary malformed states have no blanket no-op guarantee. Uses
`Classical.choose` inside `rawInsertFresh` / `rawDeleteMem` to select validated replacement seeds
on subtree-reconstruction branches. -/
noncomputable def delete (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin P.univ) : P.TreeState :=
  let x := P.embedReal u
  if !(st.rawQuery scheme x).isSome then
    st
  else if P.cap ≤ #(P.paddedDom (st.rawQuery scheme)) then
    st.rawDeleteMem hcr scheme x
  else if hsc : st.sentCount < P.cap then
    let s_new := P.sentinelKey ⟨st.sentCount, hsc⟩
    let st₁ : P.TreeState :=
      { st.rawInsertFresh hcr scheme s_new ⟨0, P.val_pos⟩ with sentCount := st.sentCount + 1 }
    st₁.rawDeleteMem hcr scheme x
  else
    st

/-- **External `delete` preserves `WellFormed`**. -/
theorem wellFormed_delete (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    (u : Fin P.univ) :
    (st.delete hcr scheme u).WellFormed scheme (Function.update dict u none) := by
  obtain ⟨d, storeLvl, hm, hwfp⟩ := hwf
  have hd_eq : st.rawQuery scheme = d := funext (st.rawQuery_eq hwfp)
  let x := P.embedReal u
  simp only [delete, hd_eq]
  by_cases hmem : (d x).isSome
  · rw [ite_eq_right (by simp [x, hmem])]
    have hx_dom : x ∈ P.paddedDom d := (P.mem_paddedDom_iff d x).mpr hmem
    have hdom_pos : 1 ≤ (Dictionary.dom dict).card := Finset.card_pos.mpr ⟨u, by
      simpa [Dictionary.dom, ← hm.real_eq u] using hmem⟩
    by_cases hge_cap : P.cap ≤ #(P.paddedDom d)
    · rw [ite_eq_left hge_cap]
      have hcard_d : #(P.paddedDom d) = P.cap := by have := hm.card_hi; omega
      obtain ⟨hsc, _, sl', hwfp'⟩ :=
        st.wellFormedPadded_rawDeleteMem hcr hwfp hx_dom
          (card_erase_bounds_of_eq_cap hx_dom hcard_d)
      exact ⟨Function.update d x none, sl', hsc ▸ hm.delete_ge hx_dom hge_cap, hwfp'⟩
    · rw [ite_eq_right hge_cap]
      have hcard_d : #(P.paddedDom d) = P.cap - 1 := by have := hm.card_lo; omega
      have hsum_d := P.card_paddedDom_eq hm
      have hsc_lt : st.sentCount < P.cap := by omega
      rw [dite_eq_left hsc_lt]
      let s_new := P.sentinelKey ⟨st.sentCount, hsc_lt⟩
      have hs_fresh : s_new ∉ P.paddedDom d :=
        mt (hm.sentinelKey_mem_paddedDom_iff ⟨st.sentCount, hsc_lt⟩).mp (by dsimp; omega)
      obtain ⟨_, _, sl₁, hwfp₁⟩ :=
        st.wellFormedPadded_rawInsertFresh hcr hwfp hs_fresh ⟨0, P.val_pos⟩
          (card_insert_bounds_of_eq_pred_cap hs_fresh hcard_d)
      have hx_dom₁ : x ∈ P.paddedDom (Function.update d s_new (some ⟨0, P.val_pos⟩)) :=
        P.paddedDom_update_some d s_new _ ▸ mem_insert_of_mem hx_dom
      obtain ⟨hsc₂, _, sl₂, hwfp₂⟩ :=
        wellFormedPadded_rawDeleteMem hcr (hwfp₁.withSentCount (st.sentCount + 1)) hx_dom₁
          (card_erase_bounds_of_eq_cap hx_dom₁ (hm.push_sentinel hge_cap hsc_lt).2)
      exact ⟨_, sl₂, hsc₂ ▸ hm.delete_lt hx_dom hge_cap hsc_lt, hwfp₂⟩
  · rw [ite_eq_left (by simp [x, hmem]), Function.update_eq_self_iff.mpr
      (by rw [← hm.real_eq u, Option.not_isSome_iff_eq_none.mp hmem, Option.map_none])]
    exact ⟨d, storeLvl, hm, hwfp⟩

/-- **Lookup after `delete` satisfies `Function.update`**. -/
theorem query_delete (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    (u u' : Fin P.univ) :
    (st.delete hcr scheme u).query scheme u' =
      Function.update (st.query scheme) u none u' := by
  rw [query_eq_apply (st.wellFormed_delete hcr hwf u) u', funext (query_eq_apply hwf)]

end TreeState

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
