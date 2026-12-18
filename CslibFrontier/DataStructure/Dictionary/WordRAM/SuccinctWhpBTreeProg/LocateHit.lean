/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Pre
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Descend
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Layout-Parameterized Leaf-Locate Prefix (`btreeLocateHitLayoutProg`)

Shared leaf-descent and SWAR rank hit-detection subroutine for `btreeLookupLayoutProg`,
`btreeDeleteLayoutProg`, and `btreeUpdateLayoutProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Shared leaf-locate prefix for `btreeLookupLayoutProg`, `btreeDeleteLayoutProg`, and
`btreeUpdateLayoutProg`: descends to the leaf for `q`, ranks `q` in `keysWord`, and returns
`(1, ((leafIdx, r), nd))` on an exact key hit (`k_r = q`) or `(0, ((0, 0), ⟨0, 0, 0⟩))` on
miss. -/
@[irreducible] def btreeLocateHitLayoutProg :
    BTreeSliceRef × ℕ → Memory.Prog (ℕ × ((ℕ × ℕ) × BTreeNode))
  | (r, q) => do
    let hdr ← readSliceHeaderLayoutProg r
    let z0 ← pure 0
    if hdr.1 = z0 then
      pure (z0, ((z0, z0), ⟨z0, z0, z0⟩))
    else do
      let leafIdx ← descendLoopLayoutProg (((r, q), hdr.2), hMaxBTree)
      let nd ← readBTreeNodeLayoutProg (r, leafIdx)
      let cnt ← pure (nd.metaWord / 2)
      let rank ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
      let wKey ← pure (r.fpBits + 2)
      let hit ← checkLeafHitGenProg (((wKey, nd.keysWord), (rank, cnt)), q)
      let z1 ← pure 1
      if hit = z1 then
        pure (z1, ((leafIdx, rank), nd))
      else
        pure (z0, ((z0, z0), ⟨z0, z0, z0⟩))

private theorem btreeLocateHitLayout_nonempty_bounds
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hrt : T.rootIdx = sl.root) (hht : T.height < hMaxBTree) (hq : q < 2 ^ r.fpBits)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0
      (2 ^ r.fpBits - 1) mf T) :
    let leafIdx := descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q
    let nd := sl.nodes leafIdx
    let cnt := metaCount nd.metaWord
    (Memory.spec 0).clientState s (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) = s ∧
    (Memory.spec 0).clientResult s (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) =
      leafIdx ∧
    memoryCost (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) s = 6 * hMaxBTree ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s
      (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) ∧
    DescendLoopLayoutPre w (((r, q), sl.root), hMaxBTree) s ∧
    leafIdx < sl.alloc ∧
    cnt ≤ 2 * r.tMin - 1 ∧
    nd.metaWord < 2 ^ r.wMeta ∧
    nd.keysWord < 2 ^ r.wKeys ∧
    nd.keysWord < 2 ^ (cnt * (r.fpBits + 2)) ∧
    nd.valsWord < 2 ^ (cnt * r.wValLane) ∧
    (∀ j < cnt, laneGet (r.fpBits + 2) nd.keysWord j < 2 ^ r.fpBits) := by
  have hhi : 2 ^ r.fpBits - 1 < 2 ^ r.fpBits := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  obtain ⟨hdl_st, hdl_res, hdl_mc, hdl_rw, hdl_pre⟩ :=
    descendLoopLayoutProg_spec hv hrep hrt (Nat.zero_le q) (by omega) hhi hT (fuel := hMaxBTree)
  obtain ⟨cntL, loL, hiL, hhiL, hv_leaf⟩ :=
    descendToLeaf_leaf hv.two_le_tMin hv.hkeyCap hT hhi (Nat.zero_le q) (by omega) hht.le
  rw [hrt] at hv_leaf
  obtain ⟨hleaf_lt, hcnt_le, hm_lt, hkw_cnt, hk_lt, _, hlanes⟩ :=
    validSubtree_root_bounds_gen (Nat.le_of_succ_le hv.two_le_tMin) hv.hmetaCap
      (hhiL.trans_lt hhi) hv_leaf
  have hcnt_eq : metaCount (sl.nodes (descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes
      hMaxBTree sl.root q)).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  exact ⟨hdl_st, hdl_res, hdl_mc, hdl_rw, hdl_pre, hleaf_lt, hcnt_le, hm_lt,
    hv.hwKeys ▸ hk_lt, hkw_cnt, hcnt_eq.symm ▸ hv_leaf.2.2.2.2.1, hlanes⟩

private theorem btreeLocateHitLayout_rwConfined_rest {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q leafIdx : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc)
    (hrw_dl : Memory.RWConfined (r.nodeOwnedSet B) ∅ s
      (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)))
    (hdl_st : (Memory.spec 0).clientState s
      (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) = s)
    (hdl_res : (Memory.spec 0).clientResult s
      (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) = leafIdx) :
    Memory.RWConfined (r.ownedSet B) ∅ s (do
      let leafIdx' ← descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)
      let nd ← readBTreeNodeLayoutProg (r, leafIdx')
      let cnt ← pure (nd.metaWord / 2)
      let rank ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
      let wKey ← pure (r.fpBits + 2)
      let hit ← checkLeafHitGenProg (((wKey, nd.keysWord), (rank, cnt)), q)
      let z1 ← pure 1
      if hit = z1 then pure (1, ((leafIdx', rank), nd))
      else pure (0, ((0, 0), ⟨0, 0, 0⟩))) := by
  refine Memory.RWConfined.bind_same (hrw_dl.mono Set.subset_union_right Set.Subset.rfl) ?_
  rw [hdl_st, hdl_res]
  refine Memory.RWConfined.bind_same ((rwConfined_readBTreeNodeLayout hv.w_pos
    (hleaf_lt.trans_le hrep.1) hv.hnodeRange).mono Set.subset_union_right Set.Subset.rfl) ?_
  rw [clientState_readBTreeNodeLayout]
  simp only [pure_bind]
  refine Memory.RWConfined.bind_same (rwConfined_swarRankScalarProg _ _ _ _) ?_
  refine Memory.RWConfined.bind_same (rwConfined_checkLeafHitGenProg _ _ _ _) ?_
  rw [clientState_checkLeafHitGenProg, clientResult_checkLeafHitGenProg]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
    (fun _ => Memory.RWConfined.pure _)

private theorem memoryCost_btreeLocateHitLayout_le (r : BTreeSliceRef) (q : ℕ)
    (s : Memory.State) :
    memoryCost (btreeLocateHitLayoutProg (r, q)) s ≤ 262 := by
  unfold btreeLocateHitLayoutProg
  rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readSliceHeaderLayout]
  simp only [pure_bind]
  split_ifs
  · simp
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_descendLoopLayout,
      memoryCost_readBTreeNodeLayout, memoryCost_swarRankScalarProg,
      memoryCost_checkLeafHitGenProg, hMaxBTree_eq]
    split_ifs <;> simp

private theorem btreeLocateHitLayout_empty {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha0 : sl.alloc = 0) (hmf0 : mf = fun _ => none) :
    let prog := btreeLocateHitLayoutProg (r, q)
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 262 ∧
    Memory.RWConfined (r.ownedSet B) ∅ s prog ∧
    (Memory.spec 0).clientResult s prog = (0, ((0, 0), ⟨0, 0, 0⟩)) ∧
    mf q = none ∧
    btreeDelete r.fpBits r.wValLane r.tMin sl q = sl ∧
    ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal = sl := by
  have hst_h := clientState_readSliceHeaderLayout r s
  have hres_h := clientResult_readSliceHeaderLayout hrep
  have hrw : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLocateHitLayoutProg (r, q)) := by
    unfold btreeLocateHitLayoutProg
    refine Memory.RWConfined.bind_same ((rwConfined_readSliceHeaderLayout (B := B) hv.w_pos
      hv.hhdrIdx).mono Set.subset_union_left Set.Subset.rfl) ?_
    rw [hst_h, hres_h]
    simp [ha0, Memory.RWConfined.pure]
  refine ⟨hrw.clientState_eq_of_empty, memoryCost_btreeLocateHitLayout_le r q s,
    hrw, ?_, congrFun hmf0 q, by simp [btreeDelete, ha0], fun _ => by simp [btreeUpdate, ha0]⟩
  simp [btreeLocateHitLayoutProg, clientResult_bind, hst_h, hres_h, ha0,
    StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]

private theorem btreeLocateHitLayout_nonempty_cost_res {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q : ℕ} {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 1 ≤ sl.alloc) (hrt : T.rootIdx = sl.root) (hht_lt : T.height < hMaxBTree)
    (hq : q < 2 ^ r.fpBits)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes
      0 (2 ^ r.fpBits - 1) mf T) :
    let leafIdx := descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q
    let cnt := metaCount (sl.nodes leafIdx).metaWord
    let rk := swarRank r.fpBits (2 * r.tMin) cnt q (sl.nodes leafIdx).keysWord
    memoryCost (btreeLocateHitLayoutProg (r, q)) s ≤ 262 ∧
    (Memory.spec 0).clientResult s (btreeLocateHitLayoutProg (r, q)) =
      if rk < cnt ∧ laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord rk = q then
        (1, ((leafIdx, rk), sl.nodes leafIdx))
      else (0, ((0, 0), ⟨0, 0, 0⟩)) := by
  have ha_ne := Nat.ne_of_gt ha_pos
  have hst_h := clientState_readSliceHeaderLayout r s
  have hres_h := clientResult_readSliceHeaderLayout hrep
  obtain ⟨hdl_st, hdl_res, _, _, _, hleaf_lt, _, _, _, _, _, _⟩ :=
    btreeLocateHitLayout_nonempty_bounds hv hrep hrt hht_lt hq hT
  have hnd_st := clientState_readBTreeNodeLayout
    (r, descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q) s
  have hnd_res := clientResult_readBTreeNodeLayout hleaf_lt hrep
  have hcnt_div : (sl.nodes (descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes
      hMaxBTree sl.root q)).metaWord / 2 =
      metaCount (sl.nodes (descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes
        hMaxBTree sl.root q)).metaWord := rfl
  refine ⟨memoryCost_btreeLocateHitLayout_le r q s, ?_⟩
  unfold btreeLocateHitLayoutProg
  rw [clientResult_bind, hst_h, hres_h]
  simp only [pure_bind]
  rw [ite_eq_right ha_ne, clientResult_bind, hdl_st, hdl_res, clientResult_bind, hnd_st,
    hnd_res]
  simp [hcnt_div, swarRankScalarProg_eq_pure, checkLeafHitGenProg_eq_pure, pure_bind,
    StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]

private def locateHitLayoutPost (r : BTreeSliceRef) (B : BTreePoolBounds) (q : ℕ)
    (sl : BTreeSlice) (mf : ℕ → Option ℕ) (s : Memory.State) : Prop :=
  let prog := btreeLocateHitLayoutProg (r, q)
  (Memory.spec 0).clientState s prog = s ∧
  memoryCost prog s ≤ 262 ∧
  Memory.RWConfined (r.ownedSet B) ∅ s prog ∧
  (((Memory.spec 0).clientResult s prog = (0, ((0, 0), ⟨0, 0, 0⟩)) ∧
      mf q = none ∧
      btreeDelete r.fpBits r.wValLane r.tMin sl q = sl ∧
      ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal = sl) ∨
    ∃ leafIdx rk,
      let nd := sl.nodes leafIdx
      let cnt := metaCount nd.metaWord
      (Memory.spec 0).clientResult s prog = (1, ((leafIdx, rk), nd)) ∧
      leafIdx < sl.alloc ∧
      rk < cnt ∧
      cnt ≤ 2 * r.tMin - 1 ∧
      nd.metaWord < 2 ^ r.wMeta ∧
      nd.keysWord < 2 ^ r.wKeys ∧
      nd.keysWord < 2 ^ (cnt * (r.fpBits + 2)) ∧
      nd.valsWord < 2 ^ (cnt * r.wValLane) ∧
      mf q = some (laneGet r.wValLane nd.valsWord rk) ∧
      btreeDelete r.fpBits r.wValLane r.tMin sl q =
        { sl with nodes := (Function.update sl.nodes leafIdx
            ⟨mkNodeMeta true (cnt - 1),
              wordDeleteAt (r.fpBits + 2) rk nd.keysWord,
              wordDeleteAt r.wValLane rk nd.valsWord⟩) } ∧
      ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal =
        { sl with nodes := (Function.update sl.nodes leafIdx
            ⟨nd.metaWord, nd.keysWord,
              wordUpdateAt r.wValLane rk newVal nd.valsWord⟩) })

private theorem btreeLocateHitLayout_nonempty {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 0 < sl.alloc) (hrt : T.rootIdx = sl.root) (hht_lt : T.height < hMaxBTree)
    (hq : q < 2 ^ r.fpBits)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes
      0 (2 ^ r.fpBits - 1) mf T) :
    locateHitLayoutPost r B q sl mf s := by
  have hst_h := clientState_readSliceHeaderLayout r s
  have hres_h := clientResult_readSliceHeaderLayout hrep
  have hrw_h : Memory.RWConfined (r.ownedSet B) ∅ s (readSliceHeaderLayoutProg r) :=
    (rwConfined_readSliceHeaderLayout (B := B) hv.w_pos hv.hhdrIdx).mono
      Set.subset_union_left Set.Subset.rfl
  have ha_ne := Nat.ne_of_gt ha_pos
  have hlk_eq := btreeLookup_eq_of_subtree hv.two_le_tMin hv.hkeyCap ha_pos
    hrt hT hht_lt.le hq
  obtain ⟨hdl_st, hdl_res, _, hdl_rw, _, hleaf_lt, hcnt_le, hm_lt, hk_lt, hkw_cnt,
    hvw_cnt, _⟩ := btreeLocateHitLayout_nonempty_bounds hv hrep hrt hht_lt hq hT
  have hcost_res := btreeLocateHitLayout_nonempty_cost_res hv hrep ha_pos hrt hht_lt hq hT
  set leafIdx := descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q
  set cnt := metaCount (sl.nodes leafIdx).metaWord
  set rk := swarRank r.fpBits (2 * r.tMin) cnt q (sl.nodes leafIdx).keysWord
  have hrw_all : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLocateHitLayoutProg (r, q)) := by
    unfold btreeLocateHitLayoutProg
    refine Memory.RWConfined.bind_same hrw_h ?_
    rw [hst_h, hres_h]
    simp only [pure_bind, ha_ne, ↓reduceIte]
    exact btreeLocateHitLayout_rwConfined_rest hv hrep hleaf_lt hdl_rw hdl_st hdl_res
  refine ⟨hrw_all.clientState_eq_of_empty, hcost_res.1, hrw_all, ?_⟩
  have hres_base := hcost_res.2
  by_cases hhit : rk < cnt ∧ laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord rk = q
  · obtain ⟨hrc, hkeq⟩ := hhit
    right
    refine ⟨leafIdx, rk, ?_, hleaf_lt, hrc, hcnt_le, hm_lt, hk_lt, hkw_cnt, hvw_cnt, ?_,
      by simp [btreeDelete, ha_ne, leafIdx, cnt, rk, hrc, hkeq],
      fun _ => by simp [btreeUpdate, ha_ne, leafIdx, cnt, rk, hrc, hkeq]⟩
    · simp [hres_base, hrc, hkeq, cnt, rk]
    · simp [← hlk_eq, btreeLookup, ha_ne, leafIdx, cnt, rk, hrc, hkeq]
  · left
    have hne : rk < cnt → laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord rk ≠ q :=
      fun hrc heq => hhit ⟨hrc, heq⟩
    refine ⟨?_, by simp +contextual [← hlk_eq, btreeLookup, ha_ne, leafIdx, cnt, rk, hne],
      by simp +contextual [btreeDelete, ha_ne, leafIdx, cnt, rk, hne],
      fun _ => by simp +contextual [btreeUpdate, ha_ne, leafIdx, cnt, rk, hne]⟩
    rw [hres_base, ite_eq_right hhit]

theorem btreeLocateHitLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let prog := btreeLocateHitLayoutProg (r, q)
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 262 ∧
    Memory.RWConfined (r.ownedSet B) ∅ s prog ∧
    (((Memory.spec 0).clientResult s prog = (0, ((0, 0), ⟨0, 0, 0⟩)) ∧
        mf q = none ∧
        btreeDelete r.fpBits r.wValLane r.tMin sl q = sl ∧
        ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal = sl) ∨
      ∃ leafIdx rk,
        let nd := sl.nodes leafIdx
        let cnt := metaCount nd.metaWord
        (Memory.spec 0).clientResult s prog = (1, ((leafIdx, rk), nd)) ∧
        leafIdx < sl.alloc ∧
        rk < cnt ∧
        cnt ≤ 2 * r.tMin - 1 ∧
        nd.metaWord < 2 ^ r.wMeta ∧
        nd.keysWord < 2 ^ r.wKeys ∧
        nd.keysWord < 2 ^ (cnt * (r.fpBits + 2)) ∧
        nd.valsWord < 2 ^ (cnt * r.wValLane) ∧
        mf q = some (laneGet r.wValLane nd.valsWord rk) ∧
        btreeDelete r.fpBits r.wValLane r.tMin sl q =
          { sl with nodes := (Function.update sl.nodes leafIdx
              ⟨mkNodeMeta true (cnt - 1),
                wordDeleteAt (r.fpBits + 2) rk nd.keysWord,
                wordDeleteAt r.wValLane rk nd.valsWord⟩) } ∧
        ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal =
          { sl with nodes := (Function.update sl.nodes leafIdx
              ⟨nd.metaWord, nd.keysWord,
                wordUpdateAt r.wValLane rk newVal nd.valsWord⟩) }) := by
  rcases hvalid with ⟨ha0, hmf0⟩ | ⟨ha_pos, T, hrt, hht_lt, hT⟩
  · obtain ⟨h1, h2, h3, h4⟩ := btreeLocateHitLayout_empty hv hrep ha0 hmf0
    exact ⟨h1, h2, h3, Or.inl h4⟩
  · exact btreeLocateHitLayout_nonempty hv hrep ha_pos hrt hht_lt hq hT

/-- Shared miss-branch postcondition for unit-returning operations (`btreeUpdateLayoutProg`,
`btreeDeleteLayoutProg`) that bind `btreeLocateHitLayoutProg (r, q)` and return `pure ()` on
miss (`hitFlag = 0`). -/
theorem btreeLocateHitLayout_miss_unit {r : BTreeSliceRef} {B : BTreePoolBounds} {q : ℕ}
    {sl sl' : BTreeSlice} {s : Memory.State}
    {k : ℕ × ((ℕ × ℕ) × BTreeNode) → Memory.Prog Unit}
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hrw : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLocateHitLayoutProg (r, q)))
    (hres0 : (Memory.spec 0).clientResult s (btreeLocateHitLayoutProg (r, q)) =
      (0, ((0, 0), ⟨0, 0, 0⟩)))
    (hk0 : k (0, ((0, 0), ⟨0, 0, 0⟩)) = pure ())
    (hsl : sl' = sl) :
    let prog := btreeLocateHitLayoutProg (r, q) >>= k
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 274 ∧
    Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  have hst := hrw.clientState_eq_of_empty (w := 0)
  have hs' : (Memory.spec 0).clientState s (btreeLocateHitLayoutProg (r, q) >>= k) = s := by
    rw [clientState_bind, hst, hres0, hk0]
    rfl
  refine ⟨by rw [hs'], ?_, ?_, hs'.symm ▸ hsl.symm ▸ hrep, by simp [hs'],
    fun _ _ => by rw [hs']⟩
  · have := memoryCost_btreeLocateHitLayout_le r q s
    prog_cost [hst, hres0, hk0]
  · refine Memory.RWConfined.bind_same (hrw.mono Set.Subset.rfl (Set.empty_subset _)) ?_
    rw [hst, hres0, hk0]
    exact Memory.RWConfined.pure _

theorem framedTriple_btreeLocateHitLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    Memory.FramedTriple w s (btreeLocateHitLayoutProg (r, q)) 262 ∅
      fun res t => t = s ∧
        ((res = (0, ((0, 0), ⟨0, 0, 0⟩)) ∧ mf q = none) ∨
          ∃ leafIdx rk,
            res = (1, ((leafIdx, rk), sl.nodes leafIdx)) ∧
            leafIdx < sl.alloc ∧ rk < metaCount (sl.nodes leafIdx).metaWord ∧
            mf q = some (laneGet r.wValLane (sl.nodes leafIdx).valsWord rk)) := by
  obtain ⟨hst, hmc, hrw, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq
  refine framedTriple_iff_realization.mpr ⟨Memory.rwConfined_readOnly_validHistory hrw
    (hv.ownedSet_lt_frontier hfr), hmc, hst.symm ▸ Memory.Modifies.refl ∅ s, hst, ?_⟩
  rcases hres with ⟨h0, hm0, _⟩ | ⟨leafIdx, rk, h1, hlt, hrc, _, _, _, _, _, hm1, _⟩
  · exact Or.inl ⟨h0, hm0⟩
  · exact Or.inr ⟨leafIdx, rk, h1, hlt, hrc, hm1⟩

theorem realizesBounded_btreeLocateHitLayout :
    RealizesBounded .exact btreeLocateHitLayoutProg
      (encode (α := BTreeSliceRef × ℕ))
      (encode (α := ℕ × ((ℕ × ℕ) × BTreeNode)))
      BTreeLayoutQueryPre (fun _ _ => 0) := by
  unfold btreeLocateHitLayoutProg
  realize [realizesBounded_readSliceHeaderLayout, realizesBounded_descendLoopLayout,
    realizesBounded_readBTreeNodeLayout, realizesBounded_swarRankScalar,
    realizesBounded_checkLeafHitGen] cases ⟨r, q⟩
  all_goals
    obtain ⟨B, sl, mf, hval, hrep, hvalid, hq⟩ := h
    rcases hval.hwEq with rfl
    try simp only [clientState_readSliceHeaderLayout r s,
      clientResult_readSliceHeaderLayout hrep] at *
    try first
      | exact hval.one_lt_pow_w
      | exact hval.two_lt_pow_w
      | exact ⟨B, hval⟩
      | exact hval.fits_hMaxBTree
      | exact hval.fits_fpBits_add_two
  all_goals
    rcases hvalid with ⟨ha0, _⟩ | ⟨_, T, hrt, hht_lt, hT⟩
    · simp_all
    obtain ⟨hdl_st, hdl_res, _, _, hdl_pre, hleaf_lt, hcnt_le, _, _, hkw_cnt, _, hlanes⟩ :=
      btreeLocateHitLayout_nonempty_bounds hval hrep hrt hht_lt hq hT
    simp only [hdl_st, hdl_res,
      clientState_readBTreeNodeLayout (r, _) s,
      clientResult_readBTreeNodeLayout hleaf_lt hrep] at *
    first
    | exact hdl_pre
    | exact ⟨B, hval, hleaf_lt.trans_le hrep.1⟩
    | exact hval.two_le_tMin
    | exact hval.h4key
    | exact hcnt_le.trans_lt (by have := hval.htMin; omega)
    | exact hq
    | exact hkw_cnt
    | exact hlanes
    | (rw [clientResult_swarRankScalarProg]
       exact fun _ => ⟨hval.fpBits_add_two_lt, hval.fits_rank_mul_key⟩)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
