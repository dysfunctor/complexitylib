/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.SplitOps
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Non-Full Leaf Update or Sorted Lane Insertion (`finishLeafInsertLayoutProg`)

Implements and certifies phase 3 of `btreeInsertLayoutProg`: ranking `q` in a guaranteed non-full
leaf and either updating the value lane in place on a key hit or inserting `(q, val)` into the
packed key/value words, framed on `r.nodeOwnedSet B`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp

private def finishLeafPrefixProg :
    (BTreeSliceRef × ℕ) × ℕ → Memory.Prog (BTreeNode × ℕ × ℕ)
  | ((r, leafIdx), q) => do
    let nd ← readBTreeNodeLayoutProg (r, leafIdx)
    let cnt ← pure (nd.metaWord / 2)
    let rk ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
    let wKey ← pure (r.fpBits + 2)
    let hit ← checkLeafHitGenProg (((wKey, nd.keysWord), (rk, cnt)), q)
    pure (nd, rk, hit)

private theorem finishLeafPrefix_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w leafIdx q : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc) :
    let prog := finishLeafPrefixProg ((r, leafIdx), q)
    let nd := sl.nodes leafIdx
    let cnt := metaCount nd.metaWord
    let rk := swarRank r.fpBits (2 * r.tMin) cnt q nd.keysWord
    let hit := if rk < cnt ∧ laneGet (r.fpBits + 2) nd.keysWord rk = q then 1 else 0
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s prog ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (nd, rk, hit) ∧
    memoryCost prog s = 6 := by
  have hrwN := rwConfined_readBTreeNodeLayout (s := s) hv.w_pos (hleaf_lt.trans_le hrep.1)
    hv.hnodeRange
  have hcsN := clientState_readBTreeNodeLayout (r, leafIdx) s
  have hresN := clientResult_readBTreeNodeLayout hleaf_lt hrep
  have hrw : Memory.RWConfined (r.nodeOwnedSet B) ∅ s (finishLeafPrefixProg ((r, leafIdx), q)) := by
    unfold finishLeafPrefixProg
    refine Memory.RWConfined.bind_same hrwN ?_
    rw [hcsN, hresN]
    simp only [pure_bind]
    refine Memory.RWConfined.bind_same (rwConfined_swarRankScalarProg _ _ _ _) ?_
    exact Memory.RWConfined.bind_same (rwConfined_checkLeafHitGenProg _ _ _ _)
      (Memory.RWConfined.pure _)
  refine ⟨hrw, hrw.clientState_eq_of_empty, ?_, ?_⟩
  · unfold finishLeafPrefixProg
    rw [clientResult_bind, hcsN, hresN]
    simp only [pure_bind, clientResult_bind, clientResult_swarRankScalarProg,
      clientResult_checkLeafHitGenProg, StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    rfl
  · unfold finishLeafPrefixProg
    prog_cost [memoryCost_readBTreeNodeLayout, hcsN, hresN, memoryCost_swarRankScalarProg,
      clientResult_swarRankScalarProg, memoryCost_checkLeafHitGenProg]

private theorem framedTriple_finishLeafPrefix {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w leafIdx q : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc) :
    let nd := sl.nodes leafIdx
    let cnt := metaCount nd.metaWord
    let rk := swarRank r.fpBits (2 * r.tMin) cnt q nd.keysWord
    let hit := if rk < cnt ∧ laneGet (r.fpBits + 2) nd.keysWord rk = q then 1 else 0
    Memory.FramedTriple w s (finishLeafPrefixProg ((r, leafIdx), q)) 6 (r.nodeOwnedSet B)
      fun res t => res = (nd, rk, hit) ∧ t = s := by
  obtain ⟨hrw, hst, hres, hmc⟩ := finishLeafPrefix_eval hv hrep hleaf_lt
  exact framedTriple_iff_realization.mpr ⟨Memory.rwConfined_readOnly_validHistory
    (hrw.mono Set.subset_union_right Set.Subset.rfl) (hv.ownedSet_lt_frontier hfr),
    le_of_eq hmc, hst.symm ▸ Memory.Modifies.refl _ _, hres, hst⟩

/-- Precondition for `finishLeafInsertLayoutProg` (`d = (((r, leafIdx), q), val)`). -/
@[expose] def FinishLeafLayoutPre (w : ℕ) :
    ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((r, leafIdx), q), val), s =>
    ∃ B sl isR cntL loL hiL mf,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      cntL < 2 * r.tMin - 1 ∧
      q < 2 ^ r.fpBits ∧ hiL < 2 ^ r.fpBits ∧
      val < 2 ^ r.wValLane ∧
      ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf (.leaf leafIdx cntL)

/-- Parameter-free `finishLeafInsert` on `BTreeSliceRef` (`d = (((r, leafIdx), q), val)`). -/
@[irreducible] def finishLeafInsertLayoutProg : ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((r, leafIdx), q), val) => do
    let p ← finishLeafPrefixProg ((r, leafIdx), q)
    let (nd, rk, hit) := p
    let z1 ← pure 1
    if hit = z1 then do
      let v' ← wordUpdateAtGenProg (((r.wValLane, rk), val), nd.valsWord)
      writeNodeLayoutOpProg ((r, leafIdx), ⟨nd.metaWord, nd.keysWord, v'⟩)
    else do
      let m' ← pure (1 + 2 * (nd.metaWord / 2 + 1))
      let k' ← wordInsertOpProg (((r.fpBits + 2, rk), q), nd.keysWord)
      let v' ← wordInsertOpProg (((r.wValLane, rk), val), nd.valsWord)
      writeNodeLayoutOpProg ((r, leafIdx), ⟨m', k', v'⟩)

private abbrev leafHitCond (r : BTreeSliceRef) (nd : BTreeNode) (q : ℕ) : Prop :=
  swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord <
      metaCount nd.metaWord ∧
    laneGet (r.fpBits + 2) nd.keysWord
        (swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord) = q

private theorem finishLeaf_hit_bits_lt {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} (hv : r.Valid B w) (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL))
    (hhit : leafHitCond r (sl.nodes leafIdx) q) :
    let nd := sl.nodes leafIdx
    let rk := swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord
    leafIdx < sl.alloc ∧
    nd.metaWord < 2 ^ r.wMeta ∧
    nd.keysWord < 2 ^ r.wKeys ∧
    wordUpdateAt r.wValLane rk val nd.valsWord < 2 ^ r.wVals := by
  have ht3 := hv.htMin
  obtain ⟨hm_lt, hk_lt, _⟩ :=
    hv_leaf.node_bits_lt (by omega) hv.hmetaCap leafIdx (mem_singleton_self _)
  have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  refine ⟨hv_leaf.1, hm_lt, by simpa [hv.hwKeys] using hk_lt,
    btreeUpdate_nd_vals_lt hv (hcnt_eq ▸ hhit.1) hv_leaf.2.2.1 hval hv_leaf.2.2.2.2.1⟩

private theorem finishLeaf_miss_bits_lt {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} (hv : r.Valid B w)
    (hcntL : cntL < 2 * r.tMin - 1) (hq : q < 2 ^ (r.fpBits + 2))
    (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    let nd := sl.nodes leafIdx
    leafIdx < sl.alloc ∧
    mkNodeMeta true (metaCount nd.metaWord + 1) < 2 ^ r.wMeta ∧
    wordInsertAt (r.fpBits + 2)
        (swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord)
        q nd.keysWord < 2 ^ r.wKeys ∧
    wordInsertAt r.wValLane
        (swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord)
        val nd.valsWord < 2 ^ r.wVals := by
  have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  have hrk : swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
      (sl.nodes leafIdx).keysWord ≤ cntL :=
    hcnt_eq.symm ▸ swarRank_le_cnt _ _ _ _ _
  refine ⟨hv_leaf.1, by grind [mkNodeMeta], ?_, ?_⟩
  · rw [hv.hwKeys]
    exact (wordInsertAt_lt hrk hq (hcnt_eq ▸ hv_leaf.2.2.2.1)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  · rw [hv.hwVals]
    exact (wordInsertAt_lt hrk hval hv_leaf.2.2.2.2.1).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))

private theorem finishLeafInsertLayoutProg_hit_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w leafIdx q val : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc)
    (hhit : leafHitCond r (sl.nodes leafIdx) q) :
    let prog := finishLeafInsertLayoutProg (((r, leafIdx), q), val)
    let rk := swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
      (sl.nodes leafIdx).keysWord
    let nd' : BTreeNode := ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
      wordUpdateAt r.wValLane rk val (sl.nodes leafIdx).valsWord⟩
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s prog ∧
    (Memory.spec 0).clientState s prog =
      (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, leafIdx), nd')) ∧
    memoryCost prog s = 18 := by
  obtain ⟨hrw_pfx, hst_pfx, hres_pfx, hmc_pfx⟩ := finishLeafPrefix_eval (q := q) hv hrep hleaf_lt
  unfold finishLeafInsertLayoutProg
  dsimp only
  simp only [pure_bind]
  refine ⟨?_, ?_, ?_⟩
  · refine Memory.RWConfined.bind_same (hrw_pfx.mono Set.Subset.rfl (Set.empty_subset _)) ?_
    rw [hst_pfx, hres_pfx]
    simp only [hhit.1, hhit.2, and_self, ↓reduceIte]
    refine Memory.RWConfined.bind_same (rwConfined_wordUpdateAtGenProg _ _ _ _) ?_
    rw [clientState_wordUpdateAtGenProg]
    exact rwConfined_writeNodeLayoutOpProg hv.w_pos (hleaf_lt.trans_le hrep.1) hv.hnodeRange
  · rw [clientState_bind, hst_pfx, hres_pfx]
    simp only [hhit.1, hhit.2, and_self, ↓reduceIte]
    rw [clientState_bind, clientState_wordUpdateAtGenProg, clientResult_wordUpdateAtGenProg,
      writeNodeLayoutOpProg_eq]
  · prog_cost [hmc_pfx, hst_pfx, hres_pfx, hhit.1, hhit.2, and_self, ↓reduceIte,
      memoryCost_wordUpdateAtGenProg, clientState_wordUpdateAtGenProg,
      clientResult_wordUpdateAtGenProg, writeNodeLayoutOpProg_eq, memoryCost_writeBTreeNodeLayout]

private theorem finishLeafInsertLayoutProg_miss_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w leafIdx q val : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc)
    (hhit : ¬ leafHitCond r (sl.nodes leafIdx) q) :
    let prog := finishLeafInsertLayoutProg (((r, leafIdx), q), val)
    let rk := swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
      (sl.nodes leafIdx).keysWord
    let nd' : BTreeNode := ⟨mkNodeMeta true (metaCount (sl.nodes leafIdx).metaWord + 1),
      wordInsertAt (r.fpBits + 2) rk q (sl.nodes leafIdx).keysWord,
      wordInsertAt r.wValLane rk val (sl.nodes leafIdx).valsWord⟩
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s prog ∧
    (Memory.spec 0).clientState s prog =
      (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, leafIdx), nd')) ∧
    memoryCost prog s = 18 := by
  obtain ⟨hrw_pfx, hst_pfx, hres_pfx, hmc_pfx⟩ := finishLeafPrefix_eval (q := q) hv hrep hleaf_lt
  unfold finishLeafInsertLayoutProg
  dsimp only
  simp only [pure_bind]
  refine ⟨?_, ?_, ?_⟩
  · refine Memory.RWConfined.bind_same (hrw_pfx.mono Set.Subset.rfl (Set.empty_subset _)) ?_
    rw [hst_pfx, hres_pfx, ite_eq_right hhit]
    simp only [zero_ne_one, ↓reduceIte]
    refine Memory.RWConfined.bind_same rwConfined_wordInsertOpProg ?_
    rw [clientState_wordInsertOpProg]
    refine Memory.RWConfined.bind_same rwConfined_wordInsertOpProg ?_
    rw [clientState_wordInsertOpProg]
    exact rwConfined_writeNodeLayoutOpProg hv.w_pos (hleaf_lt.trans_le hrep.1) hv.hnodeRange
  · rw [clientState_bind, hst_pfx, hres_pfx, ite_eq_right hhit]
    simp only [zero_ne_one, ↓reduceIte, wordInsertOpProg, wordInsertAtGenProg_eq_pure,
      writeNodeLayoutOpProg_eq]
    rfl
  · prog_cost [hmc_pfx, hst_pfx, hres_pfx, ite_eq_right hhit, zero_ne_one, ↓reduceIte,
      wordInsertOpProg, wordInsertAtGenProg_eq_pure, writeNodeLayoutOpProg_eq,
      memoryCost_writeBTreeNodeLayout]

theorem finishLeafInsertLayoutProg_spec {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hcntL : cntL < 2 * r.tMin - 1) (hq : q < 2 ^ (r.fpBits + 2))
    (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    let prog := finishLeafInsertLayoutProg (((r, leafIdx), q), val)
    let sl' := finishLeafInsert r.fpBits r.wValLane r.tMin sl leafIdx q val
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 18 ∧
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  by_cases hhit : leafHitCond r (sl.nodes leafIdx) q
  · obtain ⟨hleaf_lt, hm_lt, hk_lt, hv'_lt⟩ := finishLeaf_hit_bits_lt hv hval hv_leaf hhit
    obtain ⟨hrw, h_cs, h_mc⟩ := finishLeafInsertLayoutProg_hit_eval hv hrep hleaf_lt hhit
    obtain ⟨hfr, hrep', hnf, hout⟩ :=
      writeBTreeNodeLayout_inPlace_memRep (nd := ⟨(sl.nodes leafIdx).metaWord,
        (sl.nodes leafIdx).keysWord, wordUpdateAt r.wValLane _ val (sl.nodes leafIdx).valsWord⟩)
        hv hrep hleaf_lt hm_lt hk_lt hv'_lt (s := s)
    have hmeta_eq : mkNodeMeta true (metaCount (sl.nodes leafIdx).metaWord) =
        (sl.nodes leafIdx).metaWord := by
      rw [hv_leaf.2.1, metaCount_mkNodeMeta]
    dsimp only
    rw [h_cs]
    simpa [finishLeafInsert, hhit.1, hhit.2, hmeta_eq] using ⟨hfr, h_mc, hrw, hrep', hnf, hout⟩
  · obtain ⟨hleaf_lt, hm'_lt, hk'_lt, hv'_lt⟩ :=
      finishLeaf_miss_bits_lt hv hcntL hq hval hv_leaf
    obtain ⟨hrw, h_cs, h_mc⟩ := finishLeafInsertLayoutProg_miss_eval hv hrep hleaf_lt hhit
    obtain ⟨hfr, hrep', hnf, hout⟩ :=
      writeBTreeNodeLayout_inPlace_memRep (nd := ⟨mkNodeMeta true
        (metaCount (sl.nodes leafIdx).metaWord + 1),
        wordInsertAt (r.fpBits + 2) _ q (sl.nodes leafIdx).keysWord,
        wordInsertAt r.wValLane _ val (sl.nodes leafIdx).valsWord⟩)
        hv hrep hleaf_lt hm'_lt hk'_lt hv'_lt (s := s)
    dsimp only
    rw [h_cs]
    simpa [finishLeafInsert, hhit] using ⟨hfr, h_mc, hrw, hrep', hnf, hout⟩

theorem finishLeafInsertLayout_validHistory {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem) (hcntL : cntL < 2 * r.tMin - 1)
    (hq : q < 2 ^ (r.fpBits + 2)) (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    let prog := finishLeafInsertLayoutProg (((r, leafIdx), q), val)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  have ftAll : Memory.FramedTriple w s (finishLeafInsertLayoutProg (((r, leafIdx), q), val))
      18 (r.nodeOwnedSet B) fun _ t => Memory.WellFormed w t := by
    unfold finishLeafInsertLayoutProg
    dsimp only
    rw [show (18 : ℕ) = 6 + 12 from rfl]
    refine Memory.FramedTriple.call_eq (framedTriple_finishLeafPrefix hv hfr hrep hv_leaf.1)
      le_rfl ?_
    dsimp only
    rw [pure_bind]
    by_cases hhit : leafHitCond r (sl.nodes leafIdx) q
    · obtain ⟨hleaf_lt, hm_lt, hk_lt, hv'_lt⟩ := finishLeaf_hit_bits_lt hv hval hv_leaf hhit
      simp only [leafHitCond] at hhit
      simp only [hhit.1, hhit.2, and_self, ↓reduceIte]
      rw [wordUpdateAtGenProg_eq_pure, pure_bind, writeNodeLayoutOpProg_eq]
      exact (framedTriple_writeBTreeNodeLayout (nd := ⟨(sl.nodes leafIdx).metaWord,
          (sl.nodes leafIdx).keysWord, wordUpdateAt r.wValLane _ val (sl.nodes leafIdx).valsWord⟩)
        hv hwf hfr (hleaf_lt.trans_le hrep.1) hm_lt hk_lt hv'_lt).mono le_rfl fun _ _ h => h.2.2
    · obtain ⟨hleaf_lt, hm'_lt, hk'_lt, hv'_lt⟩ :=
        finishLeaf_miss_bits_lt hv hcntL hq hval hv_leaf
      simp only [leafHitCond] at hhit
      simp only [hhit, ↓reduceIte, zero_ne_one, pure_bind, wordInsertOpProg,
        wordInsertAtGenProg_eq_pure, writeNodeLayoutOpProg_eq]
      exact (framedTriple_writeBTreeNodeLayout (nd := ⟨mkNodeMeta true
            (metaCount (sl.nodes leafIdx).metaWord + 1),
          wordInsertAt (r.fpBits + 2) _ q (sl.nodes leafIdx).keysWord,
          wordInsertAt r.wValLane _ val (sl.nodes leafIdx).valsWord⟩)
        hv hwf hfr (hleaf_lt.trans_le hrep.1) hm'_lt hk'_lt hv'_lt).mono le_rfl fun _ _ h => h.2.2
  exact ⟨ftAll.validHistory, clientState_width w _ s ▸ ftAll.post⟩

private theorem realizesBounded_finishLeafPrefix :
    RealizesBounded .exact finishLeafPrefixProg
      (encode (α := (BTreeSliceRef × ℕ) × ℕ)) (encode (α := BTreeNode × ℕ × ℕ))
      (fun w ((r, leafIdx), q) s =>
        ∃ B sl isR cntL loL hiL mf,
          r.Valid B w ∧ r.MemRep B.nSlice sl s.mem ∧
          cntL < 2 * r.tMin - 1 ∧ q < 2 ^ r.fpBits ∧ hiL < 2 ^ r.fpBits ∧
          ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
            (.leaf leafIdx cntL))
      (fun _ _ => 0) := by
  unfold finishLeafPrefixProg
  realize [realizesBounded_readBTreeNodeLayout, realizesBounded_swarRankScalar,
    realizesBounded_checkLeafHitGen] cases ⟨⟨r, leafIdx⟩, q⟩
  all_goals
    obtain ⟨B, sl, isR, cntL, loL, hiL, mf, hv, hrep, hcntL, hq, hhi, hv_leaf⟩ := h
    rcases hv.hwEq with rfl
    obtain ⟨hleaf_lt, _, _, hkw_cnt, _, _, hlanes⟩ :=
      validSubtree_root_bounds_gen (Nat.le_of_succ_le hv.two_le_tMin) hv.hmetaCap hhi hv_leaf
    dsimp only [BTreeTree.rootIdx] at hleaf_lt hkw_cnt hlanes
    have hcnt_eq_L : metaCount (sl.nodes leafIdx).metaWord = cntL := by
      rw [hv_leaf.2.1, metaCount_mkNodeMeta]
    have hdiv_L : (sl.nodes leafIdx).metaWord / 2 = cntL := hcnt_eq_L
    simp only [clientState_readBTreeNodeLayout (r, leafIdx) s,
      clientResult_readBTreeNodeLayout hleaf_lt hrep, hdiv_L] at *
    first
    | exact ⟨B, hv, hleaf_lt.trans_le hrep.1⟩
    | exact hv.two_lt_pow_w
    | exact hv.two_le_tMin
    | exact hv.h4key
    | exact hv.fits_fpBits_add_two
    | exact (by omega : cntL < 2 * r.tMin)
    | exact hq
    | exact hcnt_eq_L ▸ hkw_cnt
    | exact hcnt_eq_L ▸ hlanes
    | (rw [clientResult_swarRankScalarProg]
       exact fun _ => ⟨hv.fpBits_add_two_lt, hv.fits_rank_mul_key⟩)

theorem realizesBounded_finishLeafInsertLayout :
    RealizesBounded .exact finishLeafInsertLayoutProg
      (encode (α := ((BTreeSliceRef × ℕ) × ℕ) × ℕ)) (encode (α := Unit))
      FinishLeafLayoutPre (fun _ _ => 0) := by
  unfold finishLeafInsertLayoutProg
  realize [realizesBounded_finishLeafPrefix, realizesBounded_wordUpdateAtGen,
    realizesBounded_wordInsertOp, realizesBounded_writeNodeLayoutOp] cases ⟨⟨⟨r, leafIdx⟩, q⟩, val⟩
  all_goals
    obtain ⟨B, sl, isR, cntL, loL, hiL, mf, hv, hrep, hcntL, hq, hhi, hval, hv_leaf⟩ := h
    rcases hv.hwEq with rfl
    have hleaf_lt : leafIdx < sl.alloc := hv_leaf.1
    try first
      | exact ⟨B, sl, isR, cntL, loL, hiL, mf, hv, hrep, hcntL, hq, hhi, hv_leaf⟩
      | exact hv.one_lt_pow_w
      | exact hv.two_lt_pow_w
      | exact hv.fits_fpBits_add_two
  all_goals
    obtain ⟨_, _, hres_pfx, _⟩ := finishLeafPrefix_eval (q := q) hv hrep hleaf_lt
    have hcnt_eq_L : metaCount (sl.nodes leafIdx).metaWord = cntL := by
      rw [hv_leaf.2.1, metaCount_mkNodeMeta]
    have hdiv_L : (sl.nodes leafIdx).metaWord / 2 = cntL := hcnt_eq_L
    simp only [hres_pfx, hdiv_L, hcnt_eq_L] at *
    have hr_le := swarRank_le_cnt r.fpBits (2 * r.tMin) cntL q (sl.nodes leafIdx).keysWord
    first
    | exact ⟨B, hv, hleaf_lt.trans_le hrep.1⟩
    | exact hv.fits_of_lt_four_tMin (by omega)
    | exact ⟨cntL, hr_le, hv.mul_key_lt (by omega),
        hq.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)), hv_leaf.2.2.2.1⟩
    | exact ⟨cntL, hr_le, hv.mul_val_lt (by omega), hval, hv_leaf.2.2.2.2.1⟩
    | (split at hc
       · exact ⟨cntL, hv.wValLane_pos_of_nSlice_pos (by grind), ‹_ ∧ _›.1,
           hv.mul_val_lt (by omega), hval, hv_leaf.2.2.2.2.1⟩
       · contradiction)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
