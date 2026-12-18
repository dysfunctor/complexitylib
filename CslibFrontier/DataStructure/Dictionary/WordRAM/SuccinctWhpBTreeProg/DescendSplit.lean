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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.SplitOps
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Top-Down Proactive-Splitting Descent (`descendSplitLoopLayoutProg`)

Implements and certifies top-down proactive-splitting B+-tree descent (`descendSplitToLeaf`):
descending from a non-full internal node to a guaranteed non-full leaf via
`RealizesBounded.iterate₀`, proactively splitting any full child along the search path, framed
on a `BTreeSliceRef`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp

private def SplitFullChildLayoutPre (w : ℕ) :
    ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × BTreeNode)) →
    Memory.State → Prop
  | (((r, _), (al, cur)), (((c0, rk), (pKW, pVW)), (childIdx, _))), _ =>
    ∃ B, r.Valid B w ∧ al + 1 ≤ B.nSlice ∧ cur < al ∧ childIdx < al ∧
      c0 < 2 * r.tMin - 1 ∧ rk ≤ c0 ∧
      pKW < 2 ^ (c0 * (r.fpBits + 2)) ∧ pVW < 2 ^ ((c0 + 1) * r.wValLane)

private def splitFullChildLayoutBody :
    ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × BTreeNode)) →
    Memory.Prog (ℕ × ℕ)
  | (((r, q), (al, cur)), (((c0, rk), (pKW, pVW)), (childIdx, childNd))) => do
    let wK ← pure (r.fpBits + 2)
    let sp ← splitNodeLayoutOpProg (((wK, r.wValLane), r.tMin), childNd)
    let rightIdx ← pure al
    let newAlloc ← pure (al + 1)
    let pMeta ← pure (2 * (c0 + 1))
    let sepRight ← pure sp.2
    let sep ← pure sepRight.1
    let pKeys ← wordInsertOpProg (((wK, rk), sep), pKW)
    let r1 ← pure (rk + 1)
    let pVals ← wordInsertOpProg (((r.wValLane, r1), rightIdx), pVW)
    writeSplitFourLayoutProg (r, (((childIdx, sp.1), (rightIdx, sepRight.2)),
      ((cur, ⟨pMeta, pKeys, pVals⟩), newAlloc)))
    if sep < q then
      pure (newAlloc, rightIdx)
    else
      pure (newAlloc, childIdx)

private theorem realizesBounded_splitFullChildLayoutBody :
    RealizesBounded .exact splitFullChildLayoutBody
      (encode (α := ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × BTreeNode))))
      (encode (α := ℕ × ℕ)) SplitFullChildLayoutPre (fun _ _ => 0) := by
  unfold splitFullChildLayoutBody
  realize [realizesBounded_splitNodeLayoutOp, realizesBounded_wordInsertOp,
    realizesBounded_writeSplitFourLayout]
    cases ⟨⟨⟨r, q⟩, ⟨alloc, cur⟩⟩, ⟨⟨⟨c0, rk⟩, ⟨pKW, pVW⟩⟩, ⟨childIdx, childNd⟩⟩⟩
  all_goals
    obtain ⟨B, hv, halloc1, hcur, hchild, hc0, hr_le, hkw_cnt, hvw_cnt⟩ := h
    rcases hv.hwEq with rfl
    first
    | exact hv.fits_fpBits_add_two
    | exact hv.fits_of_lt_four_tMin (by omega)
    | exact hv.fits_of_le_nSlice halloc1
    | exact hv.mul_key_lt le_rfl
    | (refine ⟨c0, hr_le, hv.mul_key_lt (by omega), ?_, hkw_cnt⟩
       rw [clientResult_splitNodeLayoutOpProg]
       unfold splitFullNode
       cases metaIsLeaf childNd.metaWord <;>
         simp [laneGet_eq_div_mod, Nat.mod_lt _ (Nat.two_pow_pos _)])
    | exact ⟨c0 + 1, Nat.succ_le_succ hr_le, hv.mul_val_lt (by omega), by grind, hvw_cnt⟩
    | exact ⟨B, hv, by omega, by omega, by omega⟩
    | grind

/-- Opaque full-child split-and-link subroutine for `descendSplitStepLayoutProg`. -/
@[irreducible] private def splitFullChildLayoutOpProg
    (x : ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × BTreeNode))) :
    Memory.Prog (ℕ × ℕ) :=
  splitFullChildLayoutBody x

private theorem realizesBounded_splitFullChildLayoutOp :
    RealizesBounded .exact splitFullChildLayoutOpProg
      (encode (α := ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × BTreeNode))))
      (encode (α := ℕ × ℕ)) SplitFullChildLayoutPre (fun _ _ => 0) := by
  unfold splitFullChildLayoutOpProg
  exact realizesBounded_splitFullChildLayoutBody

private theorem splitFullChildLayoutOpProg_eq (r : BTreeSliceRef)
    (q alloc cur c0 rk pKW pVW childIdx : ℕ) (childNd : BTreeNode) :
    splitFullChildLayoutOpProg
        (((r, q), (alloc, cur)), (((c0, rk), (pKW, pVW)), (childIdx, childNd))) =
      (splitNodeLayoutOpProg (((r.fpBits + 2, r.wValLane), r.tMin), childNd) >>= fun sp =>
       wordInsertOpProg (((r.fpBits + 2, rk), sp.2.1), pKW) >>= fun pKeys =>
       wordInsertOpProg (((r.wValLane, rk + 1), alloc), pVW) >>= fun pVals =>
       writeSplitFourLayoutProg (r, (((childIdx, sp.1), (alloc, sp.2.2)),
         ((cur, ⟨2 * (c0 + 1), pKeys, pVals⟩), alloc + 1))) >>= fun _ =>
       if sp.2.1 < q then pure (alloc + 1, alloc) else pure (alloc + 1, childIdx)) := by
  unfold splitFullChildLayoutOpProg splitFullChildLayoutBody
  simp only [pure_bind]

private theorem rwConfined_splitFullChildLayoutOp {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q alloc cur c0 rk pKW pVW childIdx : ℕ} {childNd : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (halloc1 : alloc + 1 ≤ B.nSlice) (hcur : cur < alloc)
    (hchild : childIdx < alloc) :
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s
      (splitFullChildLayoutOpProg
        (((r, q), (alloc, cur)), (((c0, rk), (pKW, pVW)), (childIdx, childNd)))) := by
  rw [splitFullChildLayoutOpProg_eq]
  refine Memory.RWConfined.bind_same rwConfined_splitNodeLayoutOpProg ?_
  refine Memory.RWConfined.bind_same rwConfined_wordInsertOpProg ?_
  refine Memory.RWConfined.bind_same rwConfined_wordInsertOpProg ?_
  refine Memory.RWConfined.bind_same
    (rwConfined_writeSplitFourLayoutProg hv (by omega) (by omega) (by omega)) ?_
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
    (fun _ => Memory.RWConfined.pure _)

/-- Precondition for one proactive-splitting descent step `d = ((r, q), (alloc, cur))`. -/
private def DescendSplitStepLayoutPre (w : ℕ) :
    (BTreeSliceRef × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((r, q), (al, cur)), s =>
    ∃ B sl isRoot lo hi mf T,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      sl.alloc = al ∧
      (0 < T.height → sl.alloc + 1 ≤ B.nSlice) ∧
      T.rootIdx = cur ∧
      metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1 ∧
      q < 2 ^ r.fpBits ∧ hi < 2 ^ r.fpBits ∧
      ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T

/-- Single step of `descendSplitToLeaf` (`d = ((r, q), (alloc, cur))`). -/
private def descendSplitStepLayoutProg :
    (BTreeSliceRef × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((r, q), (al, cur)) => do
    let nd ← readBTreeNodeLayoutProg (r, cur)
    let isLf ← pure (nd.metaWord % 2)
    let z1 ← pure 1
    if isLf = z1 then
      pure (al, cur)
    else do
      let cnt ← pure (nd.metaWord / 2)
      let rk ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
      let childIdx ← laneGetGenProg ((r.wValLane, nd.valsWord), rk)
      let childNd ← readBTreeNodeLayoutProg (r, childIdx)
      let childCnt ← pure (childNd.metaWord / 2)
      let fullCnt ← pure (2 * r.tMin - 1)
      if childCnt = fullCnt then
        splitFullChildLayoutOpProg (((r, q), (al, cur)),
          (((cnt, rk), (nd.keysWord, nd.valsWord)), (childIdx, childNd)))
      else
        pure (al, childIdx)

private theorem memoryCost_descendSplitStepLayout_pos (d : (BTreeSliceRef × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : 1 ≤ memoryCost (descendSplitStepLayoutProg d) s := by
  rcases d with ⟨⟨r, q⟩, ⟨al, cur⟩⟩
  unfold descendSplitStepLayoutProg
  rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readBTreeNodeLayout]
  omega

private theorem descendSplitStep_branch_child {isRoot : Bool} {r : BTreeSliceRef}
    {B : BTreePoolBounds} {w q cur lo hi c0 : ℕ} {sl : BTreeSlice}
    {mf : ℕ → Option ℕ} {cs : Fin (c0 + 1) → BTreeTree}
    (hv : r.Valid B w) (hnf : metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf
      (.branch cur c0 cs)) :
    let hr_le := swarRank_le_cnt r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord
    let r_fin : Fin (c0 + 1) :=
      ⟨swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord, Nat.lt_succ_of_le hr_le⟩
    let childIdx := (cs r_fin).rootIdx
    cur < sl.alloc ∧ c0 < 2 * r.tMin - 1 ∧ (sl.nodes cur).metaWord % 2 ≠ 1 ∧
    (sl.nodes cur).metaWord / 2 = c0 ∧
    laneGet r.wValLane (sl.nodes cur).valsWord r_fin.val = childIdx ∧
    childIdx < sl.alloc ∧
    metaCount (sl.nodes childIdx).metaWord ≤ 2 * r.tMin - 1 ∧
    (cs r_fin).height ≤ (BTreeTree.branch cur c0 cs).height - 1 ∧
    (sl.nodes childIdx).keysWord < 2 ^ r.wKeys ∧ (sl.nodes childIdx).valsWord < 2 ^ r.wVals := by
  have hr_le := swarRank_le_cnt r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord
  obtain ⟨hcur_lt, hmeta, _, _, _, _, _, _, _, _, _, _, hcs_sub⟩ := hT
  have hc0_lt : c0 < 2 * r.tMin - 1 := by rwa [hmeta, metaCount_mkNodeMeta] at hnf
  let r_fin : Fin (c0 + 1) :=
    ⟨swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord, Nat.lt_succ_of_le hr_le⟩
  have hchild_ht : (cs r_fin).height ≤ (BTreeTree.branch cur c0 cs).height - 1 := by
    have := Finset.le_sup (f := fun i => (cs i).height) (mem_univ r_fin)
    simp only [BTreeTree.height]
    omega
  have ⟨_, hk_c, hv_c⟩ := (hcs_sub r_fin).2.node_bits_lt (Nat.le_of_succ_le hv.two_le_tMin)
    hv.hmetaCap _ (cs r_fin).rootIdx_mem_nodeSet
  exact ⟨hcur_lt, hc0_lt, by simp [hmeta, mkNodeMeta], hmeta ▸ metaCount_mkNodeMeta false c0,
    (hcs_sub r_fin).1, (hcs_sub r_fin).2.rootIdx_lt_alloc, (hcs_sub r_fin).2.root_metaCount_le,
    hchild_ht, hv.hwKeys ▸ hk_c, hv.hwVals ▸ hv_c⟩

private theorem realizesBounded_descendSplitStepLayout :
    RealizesBounded .exact descendSplitStepLayoutProg
      (encode (α := (BTreeSliceRef × ℕ) × ℕ × ℕ)) (encode (α := ℕ × ℕ))
      DescendSplitStepLayoutPre (fun _ _ => 0) := by
  unfold descendSplitStepLayoutProg
  realize [realizesBounded_readBTreeNodeLayout, realizesBounded_swarRankScalar,
    realizesBounded_laneGetGen, realizesBounded_splitFullChildLayoutOp] cases ⟨⟨r, q⟩, ⟨alloc, cur⟩⟩
  all_goals
    obtain ⟨B, sl, isRoot, lo, hi, mf, T, hv, hrep, rfl, halloc1_pos, hrt, hnf,
      hq_lt, hhi, hT⟩ := h
    rcases hv.hwEq with rfl
    try first
      | exact hv.one_lt_pow_w | exact hv.two_lt_pow_w | exact hv.fits_two_tMin
      | exact hv.two_le_tMin | exact hv.h4key | exact hq_lt | exact hv.wValLane_lt
  all_goals
    obtain ⟨hcur_lt, hcnt_cur_le, _, hkw_cnt, _, _, hlanes⟩ :=
      validSubtree_root_bounds_gen (Nat.le_of_succ_le hv.two_le_tMin) hv.hmetaCap hhi hT
    rw [hrt] at hcur_lt hcnt_cur_le hkw_cnt hlanes
    try simp only [clientState_readBTreeNodeLayout (r, cur) s,
      clientResult_readBTreeNodeLayout hcur_lt hrep] at *
    try first
      | exact ⟨B, hv, hcur_lt.trans_le hrep.1⟩ | exact hkw_cnt | exact hlanes
  all_goals
    cases T with
    | leaf idx c0 =>
      dsimp only [BTreeTree.rootIdx] at hrt
      obtain rfl := hrt
      have hm1 : (sl.nodes idx).metaWord % 2 = 1 := by
        simp [hT.2.1, mkNodeMeta, Nat.add_mul_mod_self_left]
      exact False.elim (by omega)
    | branch idx c0 cs =>
      dsimp only [BTreeTree.rootIdx] at hrt
      obtain rfl := hrt
      have halloc1 : sl.alloc + 1 ≤ B.nSlice := halloc1_pos (by simp [BTreeTree.height])
      have hr_le := swarRank_le_cnt r.fpBits (2 * r.tMin) c0 q (sl.nodes idx).keysWord
      obtain ⟨_, hc0_lt, _, hdiv_eq, hval_r, hchild_lt, _, _, _, _⟩ :=
        descendSplitStep_branch_child (q := q) hv hnf hT
      have ⟨_, _, _, _, hkw_c, hvw_c, _⟩ := hT
      simp only [clientResult_swarRankScalarProg, clientResult_laneGetGenProg, hdiv_eq, hval_r] at *
      first
      | exact hv.fits_rank_mul_val
      | exact ⟨B, hv, hchild_lt.trans_le hrep.1⟩
      | exact ⟨B, hv, halloc1, hcur_lt, hchild_lt, hc0_lt, hr_le, hkw_c, hvw_c⟩
      | exact (by omega : 1 ≤ 2 * r.tMin) | exact (by omega : c0 < 2 * r.tMin)

/-- Bounded `iterate` loop refining `descendSplitToLeaf` (`d = (((r, q), (alloc, cur)), fuel)`). -/
@[irreducible] def descendSplitLoopLayoutProg :
    ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((d0, ac), fuel) => iterate descendSplitStepLayoutProg d0 fuel ac

/-- Precondition for `descendSplitLoopLayoutProg` (`d = (((r, q), (alloc, cur)), fuel)`). -/
def DescendSplitLoopLayoutPre (w : ℕ) :
    ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((d0, ac), fuel), s =>
    iterationSafe descendSplitStepLayoutProg DescendSplitStepLayoutPre w d0 fuel ac s

theorem realizesBounded_descendSplitLoopLayout :
    RealizesBounded .exact descendSplitLoopLayoutProg
      (encode (α := ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × ℕ)) (encode (α := ℕ × ℕ))
      DescendSplitLoopLayoutPre (fun _ _ => 0) := by
  unfold descendSplitLoopLayoutProg DescendSplitLoopLayoutPre
  exact RealizesBounded.iterate₀ (encode (α := BTreeSliceRef × ℕ)) (encode (α := ℕ × ℕ))
    realizesBounded_descendSplitStepLayout memoryCost_descendSplitStepLayout_pos

private theorem descendSplitStep_leaf {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur c0 lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf
      (.leaf cur c0)) :
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (sl.alloc, cur) ∧
    memoryCost prog s ≤ 52 ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s prog := by
  have hcur_lt : cur < sl.alloc := hT.1
  have hmod1 : (sl.nodes cur).metaWord % 2 = 1 := by
    simp [hT.2.1, mkNodeMeta, Nat.add_mul_mod_self_left]
  have hcs := clientState_readBTreeNodeLayout (r, cur) s
  have hres := clientResult_readBTreeNodeLayout hcur_lt hrep
  have hrw : Memory.RWConfined (r.nodeOwnedSet B) ∅ s
      (descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))) := by
    unfold descendSplitStepLayoutProg
    refine Memory.RWConfined.bind_same (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos
      (hcur_lt.trans_le hrep.1) hv.hnodeRange) ?_
    simp [hcs, hres, hmod1, Memory.RWConfined.pure]
  exact ⟨hrw.clientState_eq_of_empty,
    by simp [descendSplitStepLayoutProg, clientResult_bind, hcs, hres, hmod1,
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0)],
    by prog_cost [descendSplitStepLayoutProg, hcs, hres, hmod1, memoryCost_readBTreeNodeLayout],
    hrw⟩

private theorem descendSplitStep_nonfull {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q cur c0 rk childIdx : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hcur_lt : cur < sl.alloc) (hchild_lt : childIdx < sl.alloc)
    (hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1) (hcnt : (sl.nodes cur).metaWord / 2 = c0)
    (hrk : swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord = rk)
    (hval : laneGet r.wValLane (sl.nodes cur).valsWord rk = childIdx)
    (hnf : (sl.nodes childIdx).metaWord / 2 ≠ 2 * r.tMin - 1) :
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (sl.alloc, childIdx) ∧
    memoryCost prog s ≤ 52 ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s prog := by
  have hcsN := clientState_readBTreeNodeLayout (r, cur) s
  have hresN := clientResult_readBTreeNodeLayout hcur_lt hrep
  have hcsC := clientState_readBTreeNodeLayout (r, childIdx) s
  have hresC := clientResult_readBTreeNodeLayout hchild_lt hrep
  dsimp only
  unfold descendSplitStepLayoutProg
  simp only [swarRankScalarProg_eq_pure, laneGetGenProg_eq_pure, pure_bind]
  refine (fun hrw => ⟨hrw.clientState_eq_of_empty, ?_, ?_, hrw⟩) ?_
  · refine Memory.RWConfined.bind_same (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos
      (hcur_lt.trans_le hrep.1) hv.hnodeRange) ?_
    rw [hcsN, hresN, ite_eq_right hmod0, hcnt, hrk, hval]
    refine Memory.RWConfined.bind_same (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos
      (hchild_lt.trans_le hrep.1) hv.hnodeRange) ?_
    rw [hcsC, hresC, ite_eq_right hnf]
    exact Memory.RWConfined.pure _
  · rw [clientResult_bind, hcsN, hresN, ite_eq_right hmod0, hcnt, hrk, hval,
      clientResult_bind, hcsC, hresC, ite_eq_right hnf]
    rfl
  · prog_cost [hcsN, hresN, ite_eq_right hmod0, hcnt, hrk, hval, hcsC, hresC, ite_eq_right hnf,
      memoryCost_readBTreeNodeLayout]

private theorem descendSplitStep_full_tree {isRoot : Bool} {r : BTreeSliceRef}
    {B : BTreePoolBounds} {w q cur c0 lo hi : ℕ} {cs : Fin (c0 + 1) → BTreeTree}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    (hv : r.Valid B w) (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin
      sl.alloc sl.nodes lo hi mf (.branch cur c0 cs))
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits)
    (hfull : metaCount (sl.nodes (cs ⟨swarRank r.fpBits (2 * r.tMin) c0 q
      (sl.nodes cur).keysWord, Nat.lt_succ_of_le (branch_child_routing
      hv.two_le_tMin hv.hkeyCap hT hhi hqlo hqhi).1⟩).rootIdx).metaWord =
      2 * r.tMin - 1) :
    let rk := swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord
    let r_fin : Fin (c0 + 1) := ⟨rk, Nat.lt_succ_of_le (branch_child_routing
      hv.two_le_tMin hv.hkeyCap hT hhi hqlo hqhi).1⟩
    let childIdx := (cs r_fin).rootIdx
    let sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes childIdx)
    let parentNd' : BTreeNode :=
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (r.fpBits + 2) rk sp.sep (sl.nodes cur).keysWord,
        wordInsertAt r.wValLane (rk + 1) sl.alloc (sl.nodes cur).valsWord⟩
    let nodes3 := Function.update
      (Function.update (Function.update sl.nodes childIdx sp.left) sl.alloc sp.right)
      cur parentNd'
    let nextCur := if sp.sep < q then sl.alloc else childIdx
    ∃ isR Tn lon hin,
      Tn.rootIdx = nextCur ∧
      metaCount (nodes3 nextCur).metaWord < 2 * r.tMin - 1 ∧
      Tn.height ≤ (cs r_fin).height ∧
      lon ≤ q ∧ q ≤ hin ∧ hin < 2 ^ r.fpBits ∧
      ValidSubtree isR r.fpBits r.wValLane r.tMin
        (sl.alloc + 1) nodes3 lon hin mf Tn := by
  have ht3 := hv.htMin
  obtain ⟨hr_le, hclo_q, hq_chi, _⟩ :=
    branch_child_routing (by omega) hv.hkeyCap hT hhi hqlo hqhi
  have hchi_le : childHi (r.fpBits + 2) hi c0 (sl.nodes cur).keysWord
      (swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord) ≤ hi :=
    childHi_le hT.2.2.2.2.2.2.2.1.le hT.2.2.2.2.2.2.2.2.1
  obtain ⟨_, leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR, hsep_chi, hvL, hvR⟩ :=
    splitFullChild_next_valid
      (r_fin := ⟨swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord,
        Nat.lt_succ_of_le hr_le⟩)
      (by omega) hT hfull
  dsimp only
  split_ifs with hsq
  · refine ⟨_, rightT, _, _, hrtR, hcntR, hhtR.le, ?_, hq_chi, hchi_le.trans_lt hhi, hvR⟩
    omega
  · refine ⟨_, leftT, _, _, hrtL, hcntL, hhtL.le, hclo_q, ?_,
      hsep_chi.trans_le (hchi_le.trans hhi.le), hvL⟩
    omega

private theorem descendSplitStep_full_parent_lt {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w c0 rk sep alloc kW vW : ℕ} (hv : r.Valid B w) (hc0 : c0 < 2 * r.tMin - 1)
    (hrk : rk ≤ c0) (halloc : alloc < B.nSlice) (hsep : sep < 2 ^ (r.fpBits + 2))
    (hkW : kW < 2 ^ (c0 * (r.fpBits + 2))) (hvW : vW < 2 ^ ((c0 + 1) * r.wValLane)) :
    let parentNd : BTreeNode := ⟨mkNodeMeta false (c0 + 1),
      wordInsertAt (r.fpBits + 2) rk sep kW, wordInsertAt r.wValLane (rk + 1) alloc vW⟩
    parentNd.metaWord < 2 ^ r.wMeta ∧ parentNd.keysWord < 2 ^ r.wKeys ∧
      parentNd.valsWord < 2 ^ r.wVals := by
  refine ⟨by grind [mkNodeMeta], ?_, ?_⟩
  · rw [hv.hwKeys]
    exact (wordInsertAt_lt hrk hsep hkW).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  · rw [hv.hwVals]
    exact (wordInsertAt_lt (Nat.succ_le_succ hrk) (halloc.trans hv.hnSliceVal) hvW).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))

private theorem descendSplitStep_full_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q cur c0 rk childIdx : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hcur_lt : cur < sl.alloc) (hchild_lt : childIdx < sl.alloc)
    (halloc1 : sl.alloc + 1 ≤ B.nSlice)
    (hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1) (hcnt : (sl.nodes cur).metaWord / 2 = c0)
    (hrk : swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord = rk)
    (hval : laneGet r.wValLane (sl.nodes cur).valsWord rk = childIdx)
    (hfull : (sl.nodes childIdx).metaWord / 2 = 2 * r.tMin - 1) :
    let sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes childIdx)
    let parentNd' : BTreeNode :=
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (r.fpBits + 2) rk sp.sep (sl.nodes cur).keysWord,
        wordInsertAt r.wValLane (rk + 1) sl.alloc (sl.nodes cur).valsWord⟩
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    let w4 := writeSplitFourLayoutProg (r,
      (((childIdx, sp.left), (sl.alloc, sp.right)), ((cur, parentNd'), sl.alloc + 1)))
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s w4 ∧
    (Memory.spec 0).clientResult s prog =
      (sl.alloc + 1, if sp.sep < q then sl.alloc else childIdx) ∧
    memoryCost prog s ≤ 12 + memoryCost w4 s := by
  have subN : r.nodeOwnedSet B ⊆ r.ownedSet B := Set.subset_union_right
  have hrwN := (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos (hcur_lt.trans_le hrep.1)
    hv.hnodeRange).mono subN (Set.empty_subset (r.ownedSet B))
  have hrwC := (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos (hchild_lt.trans_le hrep.1)
    hv.hnodeRange).mono subN (Set.empty_subset (r.ownedSet B))
  have hcsN := clientState_readBTreeNodeLayout (r, cur) s
  have hresN := clientResult_readBTreeNodeLayout hcur_lt hrep
  have hcsC := clientState_readBTreeNodeLayout (r, childIdx) s
  have hresC := clientResult_readBTreeNodeLayout hchild_lt hrep
  set sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes childIdx)
  let parentNd' : BTreeNode :=
    ⟨mkNodeMeta false (c0 + 1),
      wordInsertAt (r.fpBits + 2) rk sp.sep (sl.nodes cur).keysWord,
      wordInsertAt r.wValLane (rk + 1) sl.alloc (sl.nodes cur).valsWord⟩
  have hmk : 2 * (c0 + 1) = mkNodeMeta false (c0 + 1) := by simp [mkNodeMeta]
  have hrw : Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s
      (descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))) := by
    unfold descendSplitStepLayoutProg
    dsimp only
    simp only [swarRankScalarProg_eq_pure, laneGetGenProg_eq_pure, pure_bind]
    refine Memory.RWConfined.bind_same hrwN ?_
    rw [hcsN, hresN, ite_eq_right hmod0, hcnt, hrk, hval]
    refine Memory.RWConfined.bind_same hrwC ?_
    rw [hcsC, hresC, ite_eq_left hfull]
    exact rwConfined_splitFullChildLayoutOp hv halloc1 hcur_lt hchild_lt
  refine ⟨hrw, ?_, ?_, ?_⟩
  all_goals
    unfold descendSplitStepLayoutProg
    dsimp only
    simp only [swarRankScalarProg_eq_pure, laneGetGenProg_eq_pure,
      splitFullChildLayoutOpProg_eq, splitNodeLayoutOpProg, splitFullNodeScalarProg_eq_pure,
      wordInsertOpProg, wordInsertAtGenProg_eq_pure, pure_bind]
  · rw [clientState_bind, hcsN, hresN, ite_eq_right hmod0, hcnt, hrk, hval,
      clientState_bind, hcsC, hresC, ite_eq_left hfull, clientState_bind,
      prog_clientState_ite, hmk]
    simp only [StateTransitionSpec.clientState_pure (D := Memory.spec 0), ite_self]
    rfl
  · rw [clientResult_bind, hcsN, hresN, ite_eq_right hmod0, hcnt, hrk, hval,
      clientResult_bind, hcsC, hresC, ite_eq_left hfull, clientResult_bind,
      prog_clientResult_ite]
    simp only [StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    split_ifs <;> rfl
  · dsimp only [sp, parentNd']
    prog_cost [hcsN, hresN, ite_eq_right hmod0, hcnt, hrk, hval,
      hcsC, hresC, ite_eq_left hfull, memoryCost_readBTreeNodeLayout, hmk]

private theorem descendSplitStep_full_spec {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q cur c0 rk childIdx : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hcur_lt : cur < sl.alloc) (hchild_lt : childIdx < sl.alloc)
    (halloc1 : sl.alloc + 1 ≤ B.nSlice) (hc0 : c0 < 2 * r.tMin - 1)
    (hrk_le : rk ≤ c0) (hkw_cur : (sl.nodes cur).keysWord < 2 ^ (c0 * (r.fpBits + 2)))
    (hvw_cur : (sl.nodes cur).valsWord < 2 ^ ((c0 + 1) * r.wValLane))
    (hk_c : (sl.nodes childIdx).keysWord < 2 ^ r.wKeys)
    (hv_c : (sl.nodes childIdx).valsWord < 2 ^ r.wVals)
    (hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1) (hcnt : (sl.nodes cur).metaWord / 2 = c0)
    (hrk : swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord = rk)
    (hval : laneGet r.wValLane (sl.nodes cur).valsWord rk = childIdx)
    (hfull : (sl.nodes childIdx).metaWord / 2 = 2 * r.tMin - 1) :
    let sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes childIdx)
    let parentNd' : BTreeNode :=
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (r.fpBits + 2) rk sp.sep (sl.nodes cur).keysWord,
        wordInsertAt r.wValLane (rk + 1) sl.alloc (sl.nodes cur).valsWord⟩
    let nodes3 := Function.update
      (Function.update (Function.update sl.nodes childIdx sp.left) sl.alloc sp.right)
      cur parentNd'
    let sl_mid : BTreeSlice := ⟨sl.alloc + 1, sl.root, nodes3⟩
    let nextCur := if sp.sep < q then sl.alloc else childIdx
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (sl_mid.alloc, nextCur) ∧
    memoryCost prog s ≤ 52 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl_mid s'.mem ∧
    r.NodeEntryFrame B sl_mid.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B false s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  obtain ⟨hlM, hlK, hlV, hsep_lt, hrM, hrK, hrV⟩ := splitFullNode_bits_lt_gen hv hk_c hv_c
  let sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes childIdx)
  let parentNd' : BTreeNode :=
    ⟨mkNodeMeta false (c0 + 1),
      wordInsertAt (r.fpBits + 2) rk sp.sep (sl.nodes cur).keysWord,
      wordInsertAt r.wValLane (rk + 1) sl.alloc (sl.nodes cur).valsWord⟩
  obtain ⟨hmP, hkP, hvP⟩ :=
    descendSplitStep_full_parent_lt hv hc0 hrk_le (alloc := sl.alloc) (by omega)
      hsep_lt hkw_cur hvw_cur
  obtain ⟨hfr4, hmc4, _, hrep4, hnf4, hhef4, hout4⟩ := threeNodeWrites_and_alloc_layout
    (newA := sl.alloc + 1) (idx1 := childIdx) (idx2 := sl.alloc) (idx3 := cur)
    (nd1 := sp.left) (nd2 := sp.right) (nd3 := parentNd') hv hrep halloc1
    (hchild_lt.trans (Nat.lt_succ_self _))
    (Nat.lt_succ_self _) (hcur_lt.trans (Nat.lt_succ_self _)) (fun v hv_lt => by omega)
    hlM hlK hlV hrM hrK hrV hmP hkP hvP (s := s)
  obtain ⟨hrw, h_cs, h_res, h_mc⟩ := descendSplitStep_full_eval hv hrep hcur_lt hchild_lt halloc1
    hmod0 hcnt hrk hval hfull (s := s)
  rw [writeSplitFourLayoutProg_eq] at h_cs h_mc
  rw [hmc4] at h_mc
  dsimp only
  rw [h_cs]
  exact ⟨hfr4, h_res, by omega, hrw, hrep4, hnf4, hhef4, hout4⟩

private theorem descendSplitStep_one {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (halloc_ht : sl.alloc + T.height ≤ B.nSlice)
    (hrt : T.rootIdx = cur) (hnf : metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1)
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    let s1 := (Memory.spec 0).clientState s prog
    ∃ isR' sl' cur' lo' hi' T',
      s1.frontier = s.frontier ∧
      (Memory.spec 0).clientResult s prog = (sl'.alloc, cur') ∧
      memoryCost prog s ≤ 52 ∧
      Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
      r.MemRep B.nSlice sl' s1.mem ∧
      sl'.alloc + T'.height ≤ B.nSlice ∧
      T'.rootIdx = cur' ∧ metaCount (sl'.nodes cur').metaWord < 2 * r.tMin - 1 ∧
      T'.height ≤ T.height - 1 ∧ lo' ≤ q ∧ q ≤ hi' ∧ hi' < 2 ^ r.fpBits ∧
      ValidSubtree isR' r.fpBits r.wValLane r.tMin sl'.alloc sl'.nodes lo' hi' mf T' ∧
      descendSplitToLeaf r.fpBits r.wValLane r.tMin (fuel + 1) sl cur q =
        descendSplitToLeaf r.fpBits r.wValLane r.tMin fuel sl' cur' q ∧
      r.NodeEntryFrame B sl'.alloc s.mem s1.mem ∧
      r.HdrEntryFrame B false s.mem s1.mem ∧
      ∀ a, a ∉ r.ownedSet B → s1.mem a = s.mem a := by
  cases T with
  | leaf idx c0 =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨hst, hres, hmc, hrw⟩ := descendSplitStep_leaf (q := q) hv hrep hT
    exact ⟨isRoot, sl, cur, lo, hi, .leaf cur c0, by rw [hst], hres, hmc,
      hrw.mono Set.subset_union_right (Set.empty_subset _), by rwa [hst],
      (by simpa [BTreeTree.height] using halloc_ht), rfl, hnf,
      by simp [BTreeTree.height], hqlo, hqhi, hhi, hT,
      by cases fuel <;> simp [descendSplitToLeaf, hT.2.1],
      fun _ _ _ => by rw [hst], fun _ _ _ _ => by rw [hst], fun _ _ => by rw [hst]⟩
  | branch idx c0 cs =>
    obtain rfl : cur = idx := hrt.symm
    have hbr_pos : 1 ≤ (BTreeTree.branch cur c0 cs).height := by simp [BTreeTree.height]
    have halloc1 : sl.alloc + 1 ≤ B.nSlice := by omega
    obtain ⟨_, hclo_q, hq_chi, _⟩ :=
      branch_child_routing hv.two_le_tMin hv.hkeyCap hT hhi hqlo hqhi
    obtain ⟨hcur_lt, hc0_lt, hmod0, hcnt_div, hval_r, hchild_lt, hcnt_c_le, hchild_ht,
        hk_c', hv_c'⟩ := descendSplitStep_branch_child (q := q) hv hnf hT
    have hr_le := swarRank_le_cnt r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord
    have ⟨_, hmeta, _, _, hkw_cur, hvw_cur, _, hhi_last, hmono, _, _, _, hcs_sub⟩ := hT
    let r_fin : Fin (c0 + 1) := ⟨swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord,
      Nat.lt_succ_of_le hr_le⟩
    have hcr_ht : (cs r_fin).height ≤ (BTreeTree.branch cur c0 cs).height - 1 := hchild_ht
    have hchi_le : childHi (r.fpBits + 2) hi c0 (sl.nodes cur).keysWord r_fin.val ≤ hi :=
      childHi_le hhi_last.le hmono
    set childIdx := (cs r_fin).rootIdx
    by_cases hfull_c : metaCount (sl.nodes childIdx).metaWord = 2 * r.tMin - 1
    · obtain ⟨hfr4, hres4, hmc4, hrw4, hrep4, hnf4, hhef4, hout4⟩ := descendSplitStep_full_spec
        hv hrep hcur_lt hchild_lt halloc1 hc0_lt hr_le hkw_cur hvw_cur hk_c' hv_c'
        hmod0 hcnt_div rfl hval_r hfull_c (s := s)
      obtain ⟨isR, Tn, lon, hin, hrtn, hnfn, hhtn, hlon, hhin, hhin_lt, hvn⟩ :=
        descendSplitStep_full_tree hv hT hqlo hqhi hhi hfull_c
      have halloc_next : sl.alloc + 1 + Tn.height ≤ B.nSlice := by omega
      refine ⟨isR, ⟨sl.alloc + 1, sl.root, _⟩, _, lon, hin, Tn, hfr4, hres4, hmc4, hrw4, hrep4,
        halloc_next, hrtn, hnfn, hhtn.trans hcr_ht, hlon, hhin, hhin_lt, hvn, ?_,
        hnf4, hhef4, hout4⟩
      simp only [descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta, metaCount_mkNodeMeta,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hval_r, ite_eq_left hfull_c]
    · obtain ⟨hst, hres, hmc, hrw⟩ := descendSplitStep_nonfull (q := q) (rk := r_fin.val)
        hv hrep hcur_lt hchild_lt hmod0 hcnt_div rfl hval_r hfull_c
      have halloc_next : sl.alloc + (cs r_fin).height ≤ B.nSlice := by omega
      refine ⟨false, sl, childIdx, _, _, cs r_fin, by rw [hst], hres, hmc,
        hrw.mono Set.subset_union_right (Set.empty_subset _), by rwa [hst],
        halloc_next, rfl, lt_of_le_of_ne hcnt_c_le hfull_c, hcr_ht, hclo_q, hq_chi,
        hchi_le.trans_lt hhi, (hcs_sub r_fin).2, ?_,
        fun _ _ _ => by rw [hst], fun _ _ _ _ => by rw [hst], fun _ _ => by rw [hst]⟩
      simp only [descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta, metaCount_mkNodeMeta,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hval_r, ite_eq_right hfull_c]

theorem descendSplitLoopLayoutProg_spec {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (halloc_ht : sl.alloc + T.height ≤ B.nSlice)
    (hrt : T.rootIdx = cur) (hnf : metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1)
    (hht_le : T.height ≤ fuel) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    let prog := descendSplitLoopLayoutProg (((r, q), (sl.alloc, cur)), fuel)
    let p := descendSplitToLeaf r.fpBits r.wValLane r.tMin fuel sl cur q
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (p.1.alloc, p.2) ∧
    memoryCost prog s ≤ 52 * fuel ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    DescendSplitLoopLayoutPre w (((r, q), (sl.alloc, cur)), fuel) s ∧
    r.MemRep B.nSlice p.1 s'.mem ∧
    (∃ isR cntL loL hiL,
      cntL < 2 * r.tMin - 1 ∧
      loL ≤ q ∧ q ≤ hiL ∧ hiL < 2 ^ r.fpBits ∧
      ValidSubtree isR r.fpBits r.wValLane r.tMin
        p.1.alloc p.1.nodes loL hiL mf (.leaf p.2 cntL)) ∧
    r.NodeEntryFrame B p.1.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B false s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  unfold DescendSplitLoopLayoutPre
  induction fuel generalizing isRoot cur lo hi sl T s with
  | zero =>
    cases T with
    | branch idx c0 cs => simp [BTreeTree.height] at hht_le
    | leaf idx c0 =>
      dsimp only [BTreeTree.rootIdx] at hrt hnf
      obtain rfl := hrt
      have hc0 : c0 < 2 * r.tMin - 1 := by rwa [hT.2.1, metaCount_mkNodeMeta] at hnf
      unfold descendSplitLoopLayoutProg
      dsimp only [iterate]
      exact ⟨rfl, rfl, le_rfl, Memory.RWConfined.pure _, trivial, hrep,
        ⟨isRoot, c0, lo, hi, hc0, hqlo, hqhi, hhi, hT⟩,
        fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  | succ f ih =>
    have hsafe1 : DescendSplitStepLayoutPre w ((r, q), (sl.alloc, cur)) s :=
      ⟨B, sl, isRoot, lo, hi, mf, T, hv, hrep, rfl,
        fun hpos => (Nat.add_le_add_left hpos sl.alloc).trans halloc_ht,
        hrt, hnf, hqhi.trans_lt hhi, hhi, hT⟩
    obtain ⟨isR', sl', cur', lo', hi', T', hfr1, hres1, hmc1, hrw1, hrep1, ha_ht',
      hrt', hnf', hht', hlo', hhi', hhi_lt', hT', hdesc, hnf_step, hhef_step, hout_step⟩ :=
      descendSplitStep_one hv hrep halloc_ht hrt hnf hqlo hqhi hhi hT (s := s)
    obtain ⟨ih_fr, ih_res, ih_mc, ih_rw, ih_safe, ih_rep, ih_lf, ih_nf, ih_hef, ih_out⟩ :=
      ih hrep1 ha_ht' hrt' hnf' (by omega) hlo' hhi' hhi_lt' hT'
    have hloop : iterate descendSplitStepLayoutProg (r, q) f (sl'.alloc, cur') =
        descendSplitLoopLayoutProg (((r, q), (sl'.alloc, cur')), f) := by
      unfold descendSplitLoopLayoutProg
      rfl
    unfold descendSplitLoopLayoutProg
    dsimp only [iterate] at *
    rw [clientState_bind, clientResult_bind, hres1, hdesc, hloop]
    refine ⟨ih_fr.trans hfr1, ih_res, ?_, Memory.RWConfined.bind_same hrw1 ?_, ⟨hsafe1, ?_⟩,
      ih_rep, ih_lf,
      hnf_step.trans (descendSplitToLeaf_alloc_le r.fpBits r.wValLane r.tMin sl' f cur' q) ih_nf,
      hhef_step.trans ih_hef, fun a ha => (ih_out a ha).trans (hout_step a ha)⟩
    · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hres1, hloop]
      exact (Nat.add_le_add hmc1 ih_mc).trans (by omega)
    · simpa only [hres1, hloop] using ih_rw
    · simpa only [hres1] using ih_safe

private theorem descendSplitStep_full_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q cur c0 rk childIdx : ℕ} (sl : BTreeSlice) {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hcur_lt : cur < sl.alloc) (hchild_lt : childIdx < sl.alloc)
    (halloc1 : sl.alloc + 1 ≤ B.nSlice)
    (hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1) (hcnt : (sl.nodes cur).metaWord / 2 = c0)
    (hrk : swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord = rk)
    (hval : laneGet r.wValLane (sl.nodes cur).valsWord rk = childIdx)
    (hfull : (sl.nodes childIdx).metaWord / 2 = 2 * r.tMin - 1) :
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  set sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes childIdx)
  obtain ⟨hvhN, _, _, hresN, hcsN⟩ :=
    framedTriple_iff_realization.mp (framedTriple_readBTreeNodeLayout hv hfr hcur_lt hrep)
  obtain ⟨hvhC, _, _, hresC, hcsC⟩ :=
    framedTriple_iff_realization.mp (framedTriple_readBTreeNodeLayout hv hfr hchild_lt hrep)
  obtain ⟨hvh4, hwf4⟩ := threeNodeWrites_and_alloc_layout_validHistory hv hwf hfr
    (newA := sl.alloc + 1) (idx1 := childIdx) (idx2 := sl.alloc) (idx3 := cur)
    (nd1 := sp.left) (nd2 := sp.right)
    (nd3 := ⟨2 * (c0 + 1), wordInsertAt (r.fpBits + 2) rk sp.sep (sl.nodes cur).keysWord,
      wordInsertAt r.wValLane (rk + 1) sl.alloc (sl.nodes cur).valsWord⟩)
    (by omega) (by omega) (by omega)
  unfold descendSplitStepLayoutProg
  dsimp only
  simp only [swarRankScalarProg_eq_pure, laneGetGenProg_eq_pure, splitFullChildLayoutOpProg_eq,
    splitNodeLayoutOpProg, splitFullNodeScalarProg_eq_pure, wordInsertOpProg,
    wordInsertAtGenProg_eq_pure, writeSplitFourLayoutProg_eq, pure_bind]
  refine ⟨?_, ?_⟩
  · rw [validHistory_bind', hcsN, hresN, ite_eq_right hmod0, hcnt, hrk, hval,
      validHistory_bind', hcsC, hresC, ite_eq_left hfull, validHistory_bind']
    exact ⟨hvhN, hvhC, hvh4, by split_ifs <;> exact trivial⟩
  · rw [clientState_bind, hcsN, hresN, ite_eq_right hmod0, hcnt, hrk, hval,
      clientState_bind, hcsC, hresC, ite_eq_left hfull, clientState_bind, prog_clientState_ite,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0)]
    split_ifs <;> exact hwf4

private theorem descendSplitStep_framedTriple {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur rem lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (halloc : sl.alloc + min (rem + 1) T.height ≤ B.nSlice)
    (hrt : T.rootIdx = cur) (hnf : metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    Memory.FramedTriple w s (descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))) 52
      (r.ownedSet B) fun a t =>
        ∃ isR' sl' lo' hi' T',
          r.MemRep B.nSlice sl' t.mem ∧
          sl'.alloc = a.1 ∧
          sl'.alloc + min rem T'.height ≤ B.nSlice ∧
          T'.rootIdx = a.2 ∧
          metaCount (sl'.nodes a.2).metaWord < 2 * r.tMin - 1 ∧
          ValidSubtree isR' r.fpBits r.wValLane r.tMin sl'.alloc sl'.nodes lo' hi' mf T' ∧
          Memory.WellFormed w t := by
  cases T with
  | leaf idx c0 =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨hst, hres, hmc, hrw⟩ := descendSplitStep_leaf (q := q) hv hrep hT
    refine framedTriple_iff_realization.mpr ⟨Memory.rwConfined_readOnly_validHistory
      (hrw.mono Set.subset_union_right Set.Subset.rfl) (hv.ownedSet_lt_frontier hfr),
      hmc, (hrw.mono Set.Subset.rfl (Set.empty_subset (r.ownedSet B))).modifies, ?_⟩
    rw [hres]
    exact ⟨isRoot, sl, lo, hi, .leaf cur c0, by rwa [hst], rfl,
      (by simpa [BTreeTree.height] using halloc), rfl, hnf, hT, hst.symm ▸ hwf⟩
  | branch idx c0 cs =>
    dsimp only [BTreeTree.rootIdx] at hrt hnf ⊢
    obtain rfl : cur = idx := hrt.symm
    have halloc_rem : ∀ a, a ≤ (BTreeTree.branch cur c0 cs).height - 1 →
        sl.alloc + 1 + min rem a ≤ B.nSlice := fun a ha => by
      have : 1 + min rem a ≤ min (rem + 1) (BTreeTree.branch cur c0 cs).height := by
        simp only [BTreeTree.height] at ha ⊢
        omega
      omega
    have halloc1 : sl.alloc + 1 ≤ B.nSlice := by simpa using halloc_rem 0 (Nat.zero_le _)
    obtain ⟨hcur_lt, hc0_lt, hmod0, hcnt_div, hval_r, hchild_lt, hcnt_c_le, hchild_ht,
        hk_c', hv_c'⟩ := descendSplitStep_branch_child (q := q) hv hnf hT
    have hr_le := swarRank_le_cnt r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord
    have ⟨_, _, _, _, hkw_cur, hvw_cur, _, _, _, _, _, _, hcs_sub⟩ := hT
    let r_fin : Fin (c0 + 1) := ⟨swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord,
      Nat.lt_succ_of_le hr_le⟩
    have hcr_ht : (cs r_fin).height ≤ (BTreeTree.branch cur c0 cs).height - 1 := hchild_ht
    set childIdx := (cs r_fin).rootIdx
    by_cases hfull_c : metaCount (sl.nodes childIdx).metaWord = 2 * r.tMin - 1
    · obtain ⟨hvh, hwf'⟩ := descendSplitStep_full_validHistory (q := q) sl hv hwf hfr hrep
        hcur_lt hchild_lt halloc1 hmod0 hcnt_div rfl hval_r hfull_c
      obtain ⟨_, hres, hmc, hrw, hrep4, _, _, _⟩ := descendSplitStep_full_spec hv hrep hcur_lt
        hchild_lt halloc1 hc0_lt hr_le hkw_cur hvw_cur hk_c' hv_c' hmod0 hcnt_div rfl hval_r
        hfull_c (s := s)
      obtain ⟨_, leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR, _, hvL, hvR⟩ :=
        splitFullChild_next_valid (r_fin := r_fin) hv.two_le_tMin hT hfull_c
      refine framedTriple_iff_realization.mpr ⟨hvh, hmc, hrw.modifies, ?_⟩
      rw [hres]
      split_ifs with hsq
      · exact ⟨false, _, _, _, rightT, hrep4, rfl,
          halloc_rem rightT.height (hhtR.le.trans hchild_ht), hrtR, hcntR, hvR, hwf'⟩
      · exact ⟨false, _, _, _, leftT, hrep4, rfl,
          halloc_rem leftT.height (hhtL.le.trans hchild_ht), hrtL, hcntL, hvL, hwf'⟩
    · obtain ⟨hst, hres, hmc, hrw⟩ := descendSplitStep_nonfull (q := q) (rk := r_fin.val)
        hv hrep hcur_lt hchild_lt hmod0 hcnt_div rfl hval_r hfull_c
      refine framedTriple_iff_realization.mpr ⟨Memory.rwConfined_readOnly_validHistory
        (hrw.mono Set.subset_union_right Set.Subset.rfl) (hv.ownedSet_lt_frontier hfr),
        hmc, (hrw.mono Set.Subset.rfl (Set.empty_subset (r.ownedSet B))).modifies, ?_⟩
      rw [hres]
      exact ⟨false, sl, _, _, cs r_fin, by rwa [hst], rfl,
        (Nat.add_le_add_right (Nat.le_succ _) _).trans (halloc_rem _ hchild_ht), rfl,
        lt_of_le_of_ne hcnt_c_le hfull_c, (hcs_sub r_fin).2, hst.symm ▸ hwf⟩

theorem descendSplitLoopLayout_validHistory {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem) (halloc : sl.alloc + min fuel T.height ≤ B.nSlice)
    (hrt : T.rootIdx = cur) (hnf : metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    let prog := descendSplitLoopLayoutProg (((r, q), (sl.alloc, cur)), fuel)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  let inv (k : ℕ) (a : ℕ × ℕ) (t : Memory.State) : Prop :=
    ∃ isR' sl' lo' hi' T',
      r.MemRep B.nSlice sl' t.mem ∧
      sl'.alloc = a.1 ∧
      sl'.alloc + min (fuel - k) T'.height ≤ B.nSlice ∧
      T'.rootIdx = a.2 ∧
      metaCount (sl'.nodes a.2).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree isR' r.fpBits r.wValLane r.tMin sl'.alloc sl'.nodes lo' hi' mf T' ∧
      Memory.WellFormed w t
  have h₀ : inv 0 (sl.alloc, cur) s :=
    ⟨isRoot, sl, lo, hi, T, hrep, rfl, halloc, hrt, hnf, hT, hwf⟩
  have hstep : ∀ k < fuel, ∀ a t, inv k a t → Memory.Modifies (r.ownedSet B) s t →
      True ∧ Memory.FramedTriple w t (descendSplitStepLayoutProg ((r, q), a)) 52
        (r.ownedSet B) (inv (k + 1)) := by
    intro k hk ⟨al, c⟩ t ⟨isR', sl', lo', hi', T', hrep', hal', ha_min', hrt', hnf', hT', hwf'⟩ hm
    dsimp only at hal' hrt' hnf'
    subst hal'
    have hrem : fuel - k = (fuel - (k + 1)) + 1 := by omega
    rw [hrem] at ha_min'
    exact ⟨trivial, descendSplitStep_framedTriple (q := q)
      hv hwf' (hfr.trans hm.1) hrep' ha_min' hrt' hnf' hT'⟩
  obtain ⟨_, hft⟩ := Memory.FramedTriple.iterate (safe := fun _ _ _ => True) inv h₀ hstep
    fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, hwf'⟩ _ => hwf'
  obtain ⟨hvh, _, _, hwf'⟩ := framedTriple_iff_realization.mp hft
  unfold descendSplitLoopLayoutProg
  exact ⟨hvh, hwf'⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
