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
# Root Initialization and Proactive Root Split (`ensureAndSplitRootLayoutProg`)

Implements and certifies initializing an empty slice (`alloc = 0`) to a single empty leaf or
proactively splitting a full `(2t - 1)`-key root, framed on a `BTreeSliceRef` slice.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp

private def initEmptyRootLayoutBody (r : BTreeSliceRef) : Memory.Prog (ℕ × ℕ) := do
  let z0 ← pure 0
  let z1 ← pure 1
  writeNodeLayoutOpProg ((r, z0), ⟨z1, z0, z0⟩)
  writeSliceHeaderLayoutProg (r, (z1, z0))
  pure (z1, z0)

private theorem realizesBounded_initEmptyRootLayoutBody :
    RealizesBounded .exact initEmptyRootLayoutBody
      (encode (α := BTreeSliceRef)) (encode (α := ℕ × ℕ))
      (fun w r _ => ∃ B, r.Valid B w ∧ 1 ≤ B.nSlice)
      (fun _ _ => 0) := by
  realize [realizesBounded_writeNodeLayoutOp, realizesBounded_writeSliceHeaderLayout]
  all_goals
    obtain ⟨B, hv, hn⟩ := h
    rcases hv.hwEq with rfl
    first | exact hv.one_lt_pow_w | exact ⟨B, hv, hn⟩ | exact ⟨B, hv⟩

/-- Opaque empty-root initialization subroutine for `ensureAndSplitRootLayoutProg`. -/
@[irreducible] private def initEmptyRootLayoutOpProg (r : BTreeSliceRef) :
    Memory.Prog (ℕ × ℕ) :=
  initEmptyRootLayoutBody r

private theorem realizesBounded_initEmptyRootLayoutOp :
    RealizesBounded .exact initEmptyRootLayoutOpProg
      (encode (α := BTreeSliceRef)) (encode (α := ℕ × ℕ))
      (fun w r _ => ∃ B, r.Valid B w ∧ 1 ≤ B.nSlice)
      (fun _ _ => 0) := by
  unfold initEmptyRootLayoutOpProg
  exact realizesBounded_initEmptyRootLayoutBody

private theorem initEmptyRootLayoutOpProg_eq (r : BTreeSliceRef) :
    initEmptyRootLayoutOpProg r =
      (writeBTreeNodeLayoutProg ((r, 0), ⟨1, 0, 0⟩) >>= fun _ =>
       writeSliceHeaderLayoutProg (r, (1, 0)) >>= fun _ =>
       pure (1, 0)) := by
  unfold initEmptyRootLayoutOpProg initEmptyRootLayoutBody
  simp only [pure_bind, writeNodeLayoutOpProg_eq]

private theorem rwConfined_initEmptyRootLayoutOp {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w : ℕ} {s : Memory.State} (hv : r.Valid B w) (hn : 1 ≤ B.nSlice) :
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s (initEmptyRootLayoutOpProg r) := by
  rw [initEmptyRootLayoutOpProg_eq]
  have hw := hv.w_pos
  have subN : r.nodeOwnedSet B ⊆ r.ownedSet B := Set.subset_union_right
  have subH : r.hdrOwnedSet B ⊆ r.ownedSet B := Set.subset_union_left
  refine Memory.RWConfined.bind_same
    ((rwConfined_writeBTreeNodeLayout hw hn hv.hnodeRange).mono subN subN) ?_
  exact Memory.RWConfined.bind_same
    ((rwConfined_writeSliceHeaderLayout hw hv.hhdrIdx).mono subH subH)
    (Memory.RWConfined.pure _)

private def SplitFullRootLayoutPre (w : ℕ) :
    BTreeSliceRef × ((ℕ × ℕ) × BTreeNode) → Memory.State → Prop
  | (r, ((al, root), _)), _ =>
    ∃ B, r.Valid B w ∧ al + 2 ≤ B.nSlice ∧ root < al

private def splitFullRootLayoutBody :
    BTreeSliceRef × ((ℕ × ℕ) × BTreeNode) → Memory.Prog (ℕ × ℕ)
  | (r, ((al, root), rootNd)) => do
    let wK ← pure (r.fpBits + 2)
    let sp ← splitNodeLayoutOpProg (((wK, r.wValLane), r.tMin), rootNd)
    let leftIdx ← pure al
    let rightIdx ← pure (al + 1)
    let newAlloc ← pure (al + 2)
    let rShift ← pure (rightIdx <<< r.wValLane)
    let newVals ← pure (leftIdx + rShift)
    let mRoot ← pure 2
    let sepRight ← pure sp.2
    writeSplitFourLayoutProg (r, (((leftIdx, sp.1), (rightIdx, sepRight.2)),
      ((root, ⟨mRoot, sepRight.1, newVals⟩), newAlloc)))
    pure (newAlloc, root)

private theorem realizesBounded_splitFullRootLayoutBody :
    RealizesBounded .exact splitFullRootLayoutBody
      (encode (α := BTreeSliceRef × ((ℕ × ℕ) × BTreeNode))) (encode (α := ℕ × ℕ))
      SplitFullRootLayoutPre (fun _ _ => 0) := by
  realize [realizesBounded_splitNodeLayoutOp, realizesBounded_writeSplitFourLayout]
    cases ⟨r, ⟨⟨alloc, root⟩, rootNd⟩⟩
  all_goals
    obtain ⟨B, hv, halloc2, hrt_lt⟩ := h
    rcases hv.hwEq with rfl
    first
    | exact hv.two_lt_pow_w
    | exact hv.fits_fpBits_add_two
    | exact hv.fits_of_le_nSlice (by omega)
    | (have hfit2 : alloc + ((alloc + 1) <<< r.wValLane) < 2 ^ r.w :=
         (rootValsWord_lt (by have := hv.hnSliceVal; omega)).trans
           (Nat.pow_lt_pow_right (by decide) (hv.mul_val_lt (by have := hv.htMin; omega)))
       first | exact (Nat.le_add_left _ _).trans_lt hfit2 | exact hfit2)
    | grind

/-- Opaque full-root split subroutine for `ensureAndSplitRootLayoutProg`. -/
@[irreducible] private def splitFullRootLayoutOpProg
    (x : BTreeSliceRef × ((ℕ × ℕ) × BTreeNode)) : Memory.Prog (ℕ × ℕ) :=
  splitFullRootLayoutBody x

private theorem realizesBounded_splitFullRootLayoutOp :
    RealizesBounded .exact splitFullRootLayoutOpProg
      (encode (α := BTreeSliceRef × ((ℕ × ℕ) × BTreeNode))) (encode (α := ℕ × ℕ))
      SplitFullRootLayoutPre (fun _ _ => 0) := by
  unfold splitFullRootLayoutOpProg
  exact realizesBounded_splitFullRootLayoutBody

private theorem splitFullRootLayoutOpProg_eq (r : BTreeSliceRef)
    (alloc root : ℕ) (rootNd : BTreeNode) :
    splitFullRootLayoutOpProg (r, ((alloc, root), rootNd)) =
      (splitNodeLayoutOpProg (((r.fpBits + 2, r.wValLane), r.tMin), rootNd) >>= fun sp =>
       writeSplitFourLayoutProg (r, (((alloc, sp.1), (alloc + 1, sp.2.2)),
         ((root, ⟨2, sp.2.1, alloc + ((alloc + 1) <<< r.wValLane)⟩), alloc + 2))) >>= fun _ =>
       pure (alloc + 2, root)) := by
  unfold splitFullRootLayoutOpProg splitFullRootLayoutBody
  simp only [pure_bind]

private theorem rwConfined_splitFullRootLayoutOp {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w alloc root : ℕ} {rootNd : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (halloc2 : alloc + 2 ≤ B.nSlice) (hrt : root < alloc) :
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s
      (splitFullRootLayoutOpProg (r, ((alloc, root), rootNd))) := by
  rw [splitFullRootLayoutOpProg_eq]
  refine Memory.RWConfined.bind_same rwConfined_splitNodeLayoutOpProg ?_
  refine Memory.RWConfined.bind_same ?_ (Memory.RWConfined.pure _)
  exact rwConfined_writeSplitFourLayoutProg hv (by omega) (by omega) (by omega)

/-- Precondition for `ensureAndSplitRootLayoutProg` (`d = r`). -/
@[expose] def EnsureRootLayoutPre (w : ℕ) (r : BTreeSliceRef) (s : Memory.State) : Prop :=
  ∃ B sl mf,
    r.Valid B w ∧
    r.MemRep B.nSlice sl s.mem ∧
    BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf ∧
    sl.alloc + 2 ≤ B.nSlice

/-- Parameter-free `splitRootIfFull ∘ ensureRootSlice` on `BTreeSliceRef`, returning
`(alloc1, root1)`. -/
@[irreducible] def ensureAndSplitRootLayoutProg (r : BTreeSliceRef) : Memory.Prog (ℕ × ℕ) := do
  let hdr ← readSliceHeaderLayoutProg r
  let z0 ← pure 0
  if hdr.1 = z0 then
    initEmptyRootLayoutOpProg r
  else do
    let rootNd ← readBTreeNodeLayoutProg (r, hdr.2)
    let cnt ← pure (rootNd.metaWord / 2)
    let fullCnt ← pure (2 * r.tMin - 1)
    if cnt = fullCnt then
      splitFullRootLayoutOpProg (r, (hdr, rootNd))
    else
      pure hdr

private theorem ensureRoot_empty_tree {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    (sl : BTreeSlice) (hv : r.Valid B w) :
    let sl1 : BTreeSlice := ⟨1, 0, Function.update sl.nodes 0 ⟨1, 0, 0⟩⟩
    ∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧ T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) (fun _ => none) T1 := by
  have ht3 := hv.htMin
  refine ⟨.leaf 0 0, rfl, by simp [BTreeTree.height], ?_, ?_⟩
  · simp [metaCount]
    omega
  · dsimp only [ValidSubtree]
    rw [Function.update_self]
    exact ⟨by omega, rfl, by omega, by positivity, by positivity,
      fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ => Or.inr ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), rfl⟩⟩

private theorem ensureRoot_empty_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {s : Memory.State} (hv : r.Valid B w)
    (hrep : r.MemRep B.nSlice sl s.mem) (ha0 : sl.alloc = 0) (hns : 1 ≤ B.nSlice) :
    let prog := ensureAndSplitRootLayoutProg r
    let sl1 : BTreeSlice := ⟨1, 0, Function.update sl.nodes 0 ⟨1, 0, 0⟩⟩
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 50 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl1 s'.mem ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧
      T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) (fun _ => none) T1) ∧
    r.NodeEntryFrame B 1 s.mem s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  set wN := writeBTreeNodeLayoutProg ((r, 0), ⟨1, 0, 0⟩)
  set wH := writeSliceHeaderLayoutProg (r, (1, 0))
  set s1 := (Memory.spec 0).clientState s wN
  obtain ⟨_, hselfN, hothN, houtN⟩ := writeBTreeNodeLayout_memRep (u := 0) (nd := ⟨1, 0, 0⟩) hv hns
    (by grind) (Nat.two_pow_pos _) (Nat.two_pow_pos _) (s := s)
  have hnodes_s1 : ∀ u < 1,
      r.rdNode s1.mem (r.nodeBase + u) = Function.update sl.nodes 0 ⟨1, 0, 0⟩ u := fun u hu => by
    obtain rfl : u = 0 := by omega
    simpa [Function.update_self] using hselfN
  obtain ⟨_, hrepH, hhefH, houtH⟩ :=
    writeSliceHeaderLayout_memRep (newA := 1) (newR := 0) hv hns (Nat.zero_le _) hnodes_s1 (s := s1)
  have hcsH := clientState_readSliceHeaderLayout r s
  have hresH := clientResult_readSliceHeaderLayout hrep
  have hrw_all : Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s
      (ensureAndSplitRootLayoutProg r) := by
    unfold ensureAndSplitRootLayoutProg
    refine Memory.RWConfined.bind_same ((rwConfined_readSliceHeaderLayout (s := s) hv.w_pos
      hv.hhdrIdx).mono Set.subset_union_left (Set.empty_subset _)) ?_
    rw [hcsH, hresH]
    simpa only [pure_bind, ha0, ↓reduceIte] using rwConfined_initEmptyRootLayoutOp hv hns
  have h_cs : (Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r) =
      (Memory.spec 0).clientState s1 wH := by
    unfold ensureAndSplitRootLayoutProg
    simp only [pure_bind]
    rw [clientState_bind, hcsH, hresH, ite_eq_left ha0, initEmptyRootLayoutOpProg_eq,
      clientState_bind, clientState_bind, StateTransitionSpec.clientState_pure]
  have h_res : (Memory.spec 0).clientResult s (ensureAndSplitRootLayoutProg r) = (1, 0) := by
    unfold ensureAndSplitRootLayoutProg
    simp only [pure_bind]
    rw [clientResult_bind, hcsH, hresH, ite_eq_left ha0, initEmptyRootLayoutOpProg_eq,
      clientResult_bind, clientResult_bind, StateTransitionSpec.clientResult_pure]
  exact ⟨hrw_all.frontier_eq, h_res,
    by prog_cost [ensureAndSplitRootLayoutProg, memoryCost_readSliceHeaderLayout, hcsH, hresH,
      ha0, initEmptyRootLayoutOpProg_eq, memoryCost_writeBTreeNodeLayout,
      memoryCost_writeSliceHeaderLayout],
    hrw_all, h_cs ▸ hrepH, ensureRoot_empty_tree sl hv,
    h_cs ▸ BTreeSliceRef.NodeEntryFrame.of_hdrOut hv (fun i hi hor => hothN i hi (by omega)) houtH,
    fun i hi h1 h2 => h_cs ▸ (hhefH i hi h1 h2).trans (hv.rdHdr_congr_of_nodeOut hi houtN),
    fun _ ha => hrw_all.mem_eq_of_not_mem ha⟩

private theorem splitFullRoot_newRootNd_lt {r : BTreeSliceRef} {B : BTreePoolBounds} {w alloc : ℕ}
    (hv : r.Valid B w) (halloc_val : alloc + 1 < 2 ^ r.wValLane) {sep : ℕ}
    (hsep_lt : sep < 2 ^ (r.fpBits + 2)) :
    let newRootNd : BTreeNode := ⟨2, sep, alloc + ((alloc + 1) <<< r.wValLane)⟩
    newRootNd.metaWord < 2 ^ r.wMeta ∧
    newRootNd.keysWord < 2 ^ r.wKeys ∧
    newRootNd.valsWord < 2 ^ r.wVals := by
  refine ⟨by grind, ?_, ?_⟩
  · exact hsep_lt.trans_le (Nat.pow_le_pow_right (by decide)
      (hv.hwKeys ▸ Nat.le_mul_of_pos_left _ (by grind)))
  · rw [hv.hwVals]
    exact (rootValsWord_lt halloc_val).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by grind)))

private theorem splitFullRoot_setup {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} (hv : r.Valid B w)
    (hrt : T.rootIdx = sl.root)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0 (2 ^ r.fpBits - 1) mf T)
    (halloc : sl.alloc + 2 ≤ B.nSlice) :
    let sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes sl.root)
    let newRootNd : BTreeNode := ⟨2, sp.sep, sl.alloc + ((sl.alloc + 1) <<< r.wValLane)⟩
    sl.root < sl.alloc ∧
    sl.alloc + 1 < 2 ^ r.wValLane ∧
    sp.left.metaWord < 2 ^ r.wMeta ∧ sp.left.keysWord < 2 ^ r.wKeys ∧
    sp.left.valsWord < 2 ^ r.wVals ∧ sp.sep < 2 ^ (r.fpBits + 2) ∧
    sp.right.metaWord < 2 ^ r.wMeta ∧ sp.right.keysWord < 2 ^ r.wKeys ∧
    sp.right.valsWord < 2 ^ r.wVals ∧
    newRootNd.metaWord < 2 ^ r.wMeta ∧ newRootNd.keysWord < 2 ^ r.wKeys ∧
    newRootNd.valsWord < 2 ^ r.wVals := by
  obtain ⟨hrt_lt, _, _, _, hk_rt, hv_rt, _⟩ :=
    validSubtree_root_bounds_gen (Nat.le_of_succ_le hv.two_le_tMin) hv.hmetaCap
      (Nat.sub_lt (Nat.two_pow_pos _) one_pos) hT
  rw [hrt] at hrt_lt hk_rt hv_rt
  have halloc_val : sl.alloc + 1 < 2 ^ r.wValLane := by grind
  obtain ⟨hlM, hlK, hlV, hsep_lt, hrM, hrK, hrV⟩ :=
    splitFullNode_bits_lt_gen hv (hv.hwKeys ▸ hk_rt) (hv.hwVals ▸ hv_rt)
  obtain ⟨hm3, hk3, hv3⟩ := splitFullRoot_newRootNd_lt hv halloc_val hsep_lt
  exact ⟨hrt_lt, halloc_val, hlM, hlK, hlV, hsep_lt, hrM, hrK, hrV, hm3, hk3, hv3⟩

private theorem rwConfined_ensureAndSplitRoot_of_ne_zero {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w : ℕ} {sl : BTreeSlice} {s : Memory.State} (hv : r.Valid B w)
    (hrep : r.MemRep B.nSlice sl s.mem) (ha_ne : sl.alloc ≠ 0) (hrt_lt : sl.root < sl.alloc)
    (hfull_alloc : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1 →
      sl.alloc + 2 ≤ B.nSlice) :
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s (ensureAndSplitRootLayoutProg r) := by
  have hcsH := clientState_readSliceHeaderLayout r s
  have hresH := clientResult_readSliceHeaderLayout hrep
  have hcsN := clientState_readBTreeNodeLayout (r, sl.root) s
  have hresN := clientResult_readBTreeNodeLayout hrt_lt hrep
  have hm_div : (sl.nodes sl.root).metaWord / 2 = metaCount (sl.nodes sl.root).metaWord := rfl
  unfold ensureAndSplitRootLayoutProg
  refine Memory.RWConfined.bind_same ((rwConfined_readSliceHeaderLayout (s := s) hv.w_pos
    hv.hhdrIdx).mono Set.subset_union_left (Set.empty_subset _)) ?_
  rw [hcsH, hresH]
  simp only [pure_bind, ha_ne, ↓reduceIte]
  refine Memory.RWConfined.bind_same ((rwConfined_readBTreeNodeLayout (s := s) hv.w_pos
    (hrt_lt.trans_le hrep.1) hv.hnodeRange).mono Set.subset_union_right (Set.empty_subset _)) ?_
  rw [hcsN, hresN, hm_div]
  split_ifs with hfull
  · exact rwConfined_splitFullRootLayoutOp hv (hfull_alloc hfull) hrt_lt
  · exact Memory.RWConfined.pure _

private theorem ensureRoot_split_eval {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {s : Memory.State} (hv : r.Valid B w)
    (hrep : r.MemRep B.nSlice sl s.mem) (ha_ne : sl.alloc ≠ 0) (hrt_lt : sl.root < sl.alloc)
    (halloc : sl.alloc + 2 ≤ B.nSlice)
    (hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1) :
    let sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes sl.root)
    let newRootNd : BTreeNode := ⟨2, sp.sep, sl.alloc + ((sl.alloc + 1) <<< r.wValLane)⟩
    let w4 := writeSplitFourLayoutProg (r,
      (((sl.alloc, sp.left), (sl.alloc + 1, sp.right)), ((sl.root, newRootNd), sl.alloc + 2)))
    let prog := ensureAndSplitRootLayoutProg r
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s w4 ∧
    (Memory.spec 0).clientResult s prog = (sl.alloc + 2, sl.root) ∧
    memoryCost prog s ≤ 10 + memoryCost w4 s := by
  have hcsH := clientState_readSliceHeaderLayout r s
  have hresH := clientResult_readSliceHeaderLayout hrep
  have hcsN := clientState_readBTreeNodeLayout (r, sl.root) s
  have hresN := clientResult_readBTreeNodeLayout hrt_lt hrep
  have hsp_cs := clientState_splitNodeLayoutOpProg
    (((r.fpBits + 2, r.wValLane), r.tMin), sl.nodes sl.root) s
  have hsp_res := clientResult_splitNodeLayoutOpProg r.fpBits r.wValLane r.tMin (sl.nodes sl.root) s
  have hm_div : (sl.nodes sl.root).metaWord / 2 = metaCount (sl.nodes sl.root).metaWord := rfl
  refine ⟨rwConfined_ensureAndSplitRoot_of_ne_zero hv hrep ha_ne hrt_lt fun _ => halloc, ?_, ?_, ?_⟩
  all_goals
    unfold ensureAndSplitRootLayoutProg
    simp only [pure_bind]
  · rw [clientState_bind, hcsH, hresH, ite_eq_right ha_ne, clientState_bind, hcsN, hresN,
      hm_div, ite_eq_left hfull, splitFullRootLayoutOpProg_eq, clientState_bind, hsp_cs, hsp_res,
      clientState_bind, StateTransitionSpec.clientState_pure]
  · rw [clientResult_bind, hcsH, hresH, ite_eq_right ha_ne, clientResult_bind, hcsN, hresN,
      hm_div, ite_eq_left hfull, splitFullRootLayoutOpProg_eq, clientResult_bind, hsp_cs, hsp_res,
      clientResult_bind, StateTransitionSpec.clientResult_pure]
  · prog_cost [memoryCost_readSliceHeaderLayout, hcsH, hresH, ha_ne, ↓reduceIte,
      memoryCost_readBTreeNodeLayout, hcsN, hresN, hm_div, hfull, splitFullRootLayoutOpProg_eq,
      memoryCost_splitNodeLayoutOpProg, hsp_cs, hsp_res]

private theorem ensureRoot_split_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 1 ≤ sl.alloc) (hrt : T.rootIdx = sl.root) (hht : T.height < hMaxBTree)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0 (2 ^ r.fpBits - 1) mf T)
    (halloc : sl.alloc + 2 ≤ B.nSlice)
    (hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1) :
    let prog := ensureAndSplitRootLayoutProg r
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin sl
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 50 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl1 s'.mem ∧
    sl1.alloc ≤ sl.alloc + 2 ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧
      T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) mf T1) ∧
    r.NodeEntryFrame B sl1.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  obtain ⟨hrt_lt, halloc_val, hlM, hlK, hlV, _, hrM, hrK, hrV, hm3, hk3, hv3⟩ :=
    splitFullRoot_setup hv hrt hT halloc
  obtain ⟨_, ha1_le, hrt1, T1, hT1_rt, hT1_nf, hT1_ht, _, hv1⟩ :=
    splitRootIfFull_spec hv.htMin ha_pos halloc_val hrt hT
  set sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes sl.root)
  let newRootNd : BTreeNode := ⟨2, sp.sep, sl.alloc + ((sl.alloc + 1) <<< r.wValLane)⟩
  obtain ⟨hfr4, hmc4, _, hrep4, hnf4, hhef4, hout4⟩ := threeNodeWrites_and_alloc_layout
    (newA := sl.alloc + 2) (idx1 := sl.alloc) (idx2 := sl.alloc + 1) (idx3 := sl.root)
    (nd1 := sp.left) (nd2 := sp.right) (nd3 := newRootNd) hv hrep (by omega) (by omega)
    (by omega) (by omega) (fun v hv => by omega) hlM hlK hlV hrM hrK hrV hm3 hk3 hv3 (s := s)
  set sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin sl
  have hsl1_def : sl1 = ⟨sl.alloc + 2, sl.root,
      Function.update (Function.update (Function.update sl.nodes sl.alloc sp.left)
        (sl.alloc + 1) sp.right) sl.root newRootNd⟩ := by
    simp only [sl1, splitRootIfFull, hfull, beq_self_eq_true, ↓reduceIte, mkNodeMeta,
      Bool.false_eq_true, zero_add, mul_one]
    rfl
  obtain ⟨hrw_all, h_cs, h_res, h_mc⟩ :=
    ensureRoot_split_eval hv hrep (by omega) hrt_lt halloc hfull
  rw [writeSplitFourLayoutProg_eq] at h_cs h_mc
  rw [hmc4] at h_mc
  dsimp only
  rw [h_cs, h_res]
  rw [hsl1_def] at ha1_le hrt1 hT1_rt hT1_nf hv1 ⊢
  exact ⟨hfr4, rfl, by omega, hrw_all, hrep4, by omega, ⟨T1, hT1_rt, by omega, hT1_nf, hv1⟩,
    hnf4, fun i hi h1 _ => hhef4 i hi h1 (by simp), hout4⟩

private theorem ensureRoot_nonfull_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 1 ≤ sl.alloc) (hrt : T.rootIdx = sl.root) (hht_T : T.height < hMaxBTree)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0 (2 ^ r.fpBits - 1) mf T)
    (hfull : metaCount (sl.nodes sl.root).metaWord ≠ 2 * r.tMin - 1) :
    let prog := ensureAndSplitRootLayoutProg r
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 50 ∧
    r.MemRep B.nSlice sl1 s.mem ∧
    sl1.alloc ≤ sl.alloc + 2 ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧ T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) mf T1) := by
  have ha_ne : sl.alloc ≠ 0 := by omega
  have hrt_lt : sl.root < sl.alloc := hrt ▸ hT.rootIdx_lt_alloc
  have hlt : metaCount (sl.nodes sl.root).metaWord < 2 * r.tMin - 1 :=
    lt_of_le_of_ne (hrt ▸ hT.root_metaCount_le) hfull
  have hsl1_eq : splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl) = sl := by
    simp [ensureRootSlice, ha_ne, splitRootIfFull, hfull]
  have hcsH := clientState_readSliceHeaderLayout r s
  have hresH := clientResult_readSliceHeaderLayout hrep
  have hcsN := clientState_readBTreeNodeLayout (r, sl.root) s
  have hresN := clientResult_readBTreeNodeLayout hrt_lt hrep
  have hmc_if : (sl.nodes sl.root).metaWord / 2 = metaCount (sl.nodes sl.root).metaWord := rfl
  rw [hsl1_eq]
  refine ⟨rwConfined_ensureAndSplitRoot_of_ne_zero hv hrep ha_ne hrt_lt fun h => absurd h hfull,
    ?_, ?_, ?_, hrep, by omega, ⟨T, hrt, hht_T.le, hlt, hT⟩⟩
  all_goals
    unfold ensureAndSplitRootLayoutProg
    simp only [pure_bind]
  · rw [clientState_bind, hcsH, hresH, ite_eq_right ha_ne, clientState_bind, hcsN, hresN,
      hmc_if, ite_eq_right hfull]
    rfl
  · rw [clientResult_bind, hcsH, hresH, ite_eq_right ha_ne, clientResult_bind, hcsN, hresN,
      hmc_if, ite_eq_right hfull]
    rfl
  · prog_cost [memoryCost_readSliceHeaderLayout, hcsH, hresH, ha_ne, ↓reduceIte,
      memoryCost_readBTreeNodeLayout, hcsN, hresN, hmc_if, hfull]

/-- Full specification of `ensureAndSplitRootLayoutProg` (frontier-free for `realize`). -/
theorem ensureAndSplitRootLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hsl : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + 2 ≤ B.nSlice) :
    let prog := ensureAndSplitRootLayoutProg r
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 50 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl1 s'.mem ∧
    sl1.alloc ≤ sl.alloc + 2 ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧
      T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) mf T1) ∧
    r.NodeEntryFrame B sl1.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  rcases hsl with ⟨ha0, rfl⟩ | ⟨ha_pos, T, hrt, hht_T, hT⟩
  · have hne0 : 0 ≠ 2 * r.tMin - 1 := by
      have := hv.htMin
      omega
    have hsl1_eq : splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl) =
        { alloc := 1, root := 0, nodes := Function.update sl.nodes 0 ⟨1, 0, 0⟩ } := by
      simp [ensureRootSlice, splitRootIfFull, ha0, mkNodeMeta, metaCount, hne0]
    obtain ⟨hfrE, hresE, hmcE, hrwE, hrepE, hTE, hnfE, hhefE, houtE⟩ :=
      ensureRoot_empty_spec hv hrep ha0 (by omega) (s := s)
    rw [hsl1_eq]
    exact ⟨hfrE, hresE, hmcE, hrwE, hrepE, Nat.le_succ_of_le (Nat.le_add_left 1 sl.alloc),
      hTE, hnfE, hhefE, houtE⟩
  · by_cases hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1
    · have ha_ne : sl.alloc ≠ 0 := by omega
      have hens : ensureRootSlice sl = sl := by
        unfold ensureRootSlice
        simp [ha_ne]
      obtain ⟨hfrS, hresS, hmcS, hrwS, hrepS, ha1_le, hTS, hnfS, hhefS, houtS⟩ :=
        ensureRoot_split_spec hv hrep ha_pos hrt hht_T hT halloc hfull (s := s)
      rw [hens]
      exact ⟨hfrS, hresS, hmcS, hrwS, hrepS, ha1_le, hTS, hnfS, hhefS, houtS⟩
    · obtain ⟨hrwN, hstN, hresN, hmcN, hrepN, ha1_le, hTN⟩ :=
        ensureRoot_nonfull_spec hv hrep ha_pos hrt hht_T hT hfull (s := s)
      exact ⟨by rw [hstN], hresN, hmcN, hrwN, by rwa [hstN], ha1_le, hTN,
        fun _ _ _ => by rw [hstN], fun _ _ _ _ => by rw [hstN], fun _ _ => by rw [hstN]⟩

private theorem initEmptyRoot_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {s : Memory.State} (hv : r.Valid B w) (hwf : Memory.WellFormed w s)
    (hfr : r.inFrontier B s.frontier) (hns : 1 ≤ B.nSlice) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (initEmptyRootLayoutOpProg r)) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s (initEmptyRootLayoutOpProg r)) := by
  obtain ⟨_, t1, -, -, ftN, hm1, hwf1⟩ :=
    (framedTriple_writeBTreeNodeLayout_wf (u := 0) (nd := ⟨1, 0, 0⟩) hv hwf hfr hns).exists_eq
  obtain ⟨_, _, -, -, ftH, -, hwf2⟩ :=
    (framedTriple_writeSliceHeaderLayout_wf (newA := 1) (newR := 0) hv hwf1
      (hfr.trans hm1.1)).exists_eq
  have ftAll : Memory.FramedTriple w s (initEmptyRootLayoutOpProg r) 20
      (r.ownedSet B) fun _ t => Memory.WellFormed w t := by
    rw [initEmptyRootLayoutOpProg_eq]
    framed_triple
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  exact ⟨ftAll.validHistory, clientState_width w _ s ▸ ftAll.post⟩

private theorem splitFullRoot_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    (sl : BTreeSlice) {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrt_lt : sl.root < sl.alloc) (halloc : sl.alloc + 2 ≤ B.nSlice) :
    let prog := splitFullRootLayoutOpProg (r, ((sl.alloc, sl.root), sl.nodes sl.root))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  set sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes sl.root)
  dsimp only
  rw [splitFullRootLayoutOpProg_eq, splitNodeLayoutOpProg, splitFullNodeScalarProg_eq_pure,
    pure_bind, writeSplitFourLayoutProg_eq]
  obtain ⟨hvh4, hwf4⟩ := threeNodeWrites_and_alloc_layout_validHistory hv hwf hfr
    (newA := sl.alloc + 2) (idx1 := sl.alloc) (idx2 := sl.alloc + 1) (idx3 := sl.root)
    (nd1 := sp.left) (nd2 := sp.right)
    (nd3 := ⟨2, sp.sep, sl.alloc + ((sl.alloc + 1) <<< r.wValLane)⟩)
    (by omega) (by omega) (by omega)
  refine ⟨(validHistory_bind' w _ _ _).mpr ⟨hvh4, trivial⟩, ?_⟩
  rw [clientState_bind, StateTransitionSpec.clientState_pure]
  exact hwf4

theorem ensureAndSplitRootLayout_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hsl : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + 2 ≤ B.nSlice) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (ensureAndSplitRootLayoutProg r)) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r)) := by
  have ftH := framedTriple_readSliceHeaderLayout hv hfr hrep
  obtain ⟨hvhH, _, _, hresH, hcsH⟩ := framedTriple_iff_realization.mp ftH
  unfold ensureAndSplitRootLayoutProg
  rw [validHistory_bind', hcsH, hresH]
  rcases hsl with ⟨ha0, _⟩ | ⟨_, T, hrt, _, hT⟩
  · have h_init := initEmptyRoot_validHistory hv hwf hfr (by omega)
    simp only [pure_bind]
    rw [clientState_bind, hcsH, hresH, ite_eq_left ha0]
    exact ⟨⟨hvhH, h_init.1⟩, h_init.2⟩
  · have hrt_lt : sl.root < sl.alloc := hrt ▸ hT.rootIdx_lt_alloc
    have ha_ne : sl.alloc ≠ 0 := by omega
    have ftN := framedTriple_readBTreeNodeLayout hv hfr hrt_lt hrep
    obtain ⟨hvhN, _, _, hresN, hcsN⟩ := framedTriple_iff_realization.mp ftN
    simp only [pure_bind]
    rw [ite_eq_right ha_ne, validHistory_bind', hcsN, hresN, clientState_bind, hcsH, hresH,
      ite_eq_right ha_ne, clientState_bind, hcsN, hresN]
    have hm_div : (sl.nodes sl.root).metaWord / 2 = metaCount (sl.nodes sl.root).metaWord := rfl
    by_cases hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1
    · have hsp := splitFullRoot_validHistory sl hv hwf hfr hrt_lt halloc
      rw [hm_div, ite_eq_left hfull]
      exact ⟨⟨hvhH, hvhN, hsp.1⟩, hsp.2⟩
    · rw [hm_div, ite_eq_right hfull]
      exact ⟨⟨hvhH, hvhN, trivial⟩, hwf⟩

theorem realizesBounded_ensureAndSplitRootLayout :
    RealizesBounded .exact ensureAndSplitRootLayoutProg
      (encode (α := BTreeSliceRef)) (encode (α := ℕ × ℕ))
      EnsureRootLayoutPre (fun _ _ => 0) := by
  unfold ensureAndSplitRootLayoutProg
  realize [realizesBounded_readSliceHeaderLayout, realizesBounded_initEmptyRootLayoutOp,
    realizesBounded_readBTreeNodeLayout, realizesBounded_splitFullRootLayoutOp]
  all_goals
    obtain ⟨B, sl, mf, hv, hrep, hsl, halloc⟩ := h
    rcases hv.hwEq with rfl
    simp only [clientState_readSliceHeaderLayout d s,
      clientResult_readSliceHeaderLayout hrep] at *
    rcases hsl with ⟨ha0, _⟩ | ⟨_, T, hrt, _, hT⟩
    · first | exact ⟨B, hv⟩ | exact ⟨B, hv, by omega⟩ | omega
    · have hrt_lt : sl.root < sl.alloc := hrt ▸ hT.rootIdx_lt_alloc
      try simp only [clientState_readBTreeNodeLayout (d, sl.root) s,
        clientResult_readBTreeNodeLayout hrt_lt hrep] at *
      first
      | exact (by decide : (2 : ℕ) ≠ 0)
      | exact hv.two_lt_pow_w
      | exact hv.fits_two_tMin
      | exact ⟨B, hv⟩
      | exact ⟨B, hv, by omega⟩
      | exact (by have := hv.htMin; omega : 1 ≤ 2 * d.tMin)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
