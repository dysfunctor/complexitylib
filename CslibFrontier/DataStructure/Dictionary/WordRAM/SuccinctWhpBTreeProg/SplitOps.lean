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
import CslibFrontier.Tactic.Realize

/-!
# Shared Node-Split Primitives and Opaque Layout Call Wrappers

Provides layout-generalized bit-width bounds on `splitFullNode`, the 3-node + `alloc` frame
theorems (`threeNodeWrites_and_alloc_layout`, `threeNodeWrites_and_alloc_layout_validHistory`),
and `@[irreducible]` call wrappers (`writeNodeLayoutOpProg`, `splitNodeLayoutOpProg`,
`wordInsertOpProg`, `writeSplitFourLayoutProg`) shared across root-split, proactive-split
descent, and leaf insertion.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

theorem splitFullNode_bits_lt_gen {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {nd : BTreeNode} (hv : r.Valid B w)
    (hk : nd.keysWord < 2 ^ r.wKeys) (hvW : nd.valsWord < 2 ^ r.wVals) :
    let res := splitFullNode r.fpBits r.wValLane r.tMin nd
    res.left.metaWord < 2 ^ r.wMeta ∧
    res.left.keysWord < 2 ^ r.wKeys ∧
    res.left.valsWord < 2 ^ r.wVals ∧
    res.sep < 2 ^ (r.fpBits + 2) ∧
    res.right.metaWord < 2 ^ r.wMeta ∧
    res.right.keysWord < 2 ^ r.wKeys ∧
    res.right.valsWord < 2 ^ r.wVals := by
  simp only [hv.hwKeys, hv.hwVals] at hk hvW ⊢
  exact splitFullNode_bits_lt (Nat.le_of_succ_le hv.two_le_tMin) hv.hmetaCap hk hvW

private theorem threeNodeWrites_rwConfined {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w newA idx1 idx2 idx3 : ℕ} {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w)
    (hu1 : idx1 < B.nSlice) (hu2 : idx2 < B.nSlice) (hu3 : idx3 < B.nSlice) :
    let prog :=
      writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
      writeSliceAllocLayoutProg (r, newA)
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog := by
  have subN : r.nodeOwnedSet B ⊆ r.ownedSet B := Set.subset_union_right
  have subH : r.hdrOwnedSet B ⊆ r.ownedSet B := Set.subset_union_left
  refine Memory.RWConfined.bind_same
    ((rwConfined_writeBTreeNodeLayout hv.w_pos hu1 hv.hnodeRange).mono subN subN) ?_
  refine Memory.RWConfined.bind_same
    ((rwConfined_writeBTreeNodeLayout hv.w_pos hu2 hv.hnodeRange).mono subN subN) ?_
  refine Memory.RWConfined.bind_same
    ((rwConfined_writeBTreeNodeLayout hv.w_pos hu3 hv.hnodeRange).mono subN subN) ?_
  exact (rwConfined_writeSliceAllocLayout hv.w_pos (Nat.lt_of_succ_lt hv.hhdrIdx)).mono subH subH

private theorem threeNodeWrites_aux_step {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w newA u : ℕ} {nd : BTreeNode} {st : Memory.State} {f : ℕ → BTreeNode}
    (hv : r.Valid B w) (hnewA_hi : newA ≤ B.nSlice)
    (hu : u < newA) (hm : nd.metaWord < 2 ^ r.wMeta) (hk : nd.keysWord < 2 ^ r.wKeys)
    (hvl : nd.valsWord < 2 ^ r.wVals)
    (hf : ∀ v < newA, r.rdNode st.mem (r.nodeBase + v) = f v) :
    let st' := (Memory.spec 0).clientState st (writeBTreeNodeLayoutProg ((r, u), nd))
    (∀ v < newA, r.rdNode st'.mem (r.nodeBase + v) = Function.update f u nd v) ∧
    (∀ i < B.totalNodes, (i < r.nodeBase ∨ r.nodeBase + newA ≤ i) →
      r.rdNode st'.mem i = r.rdNode st.mem i) ∧
    (∀ a, a ∉ r.nodeOwnedSet B → st'.mem a = st.mem a) := by
  obtain ⟨_, hself, hoth, hout⟩ :=
    writeBTreeNodeLayout_memRep hv (hu.trans_le hnewA_hi) hm hk hvl (s := st)
  refine ⟨fun v hv_lt => ?_, fun i hi hor => hoth i hi (by omega), hout⟩
  by_cases hvu : v = u
  · subst hvu
    simpa [Function.update_self] using hself
  · rw [Function.update_of_ne hvu]
    exact (hoth _ (by grind) (by omega)).trans (hf v hv_lt)

private theorem threeNodeWrites_aux_seq {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w newA idx1 idx2 idx3 : ℕ} {sl : BTreeSlice} {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hnewA_hi : newA ≤ B.nSlice)
    (hu1 : idx1 < newA) (hu2 : idx2 < newA) (hu3 : idx3 < newA)
    (hcov : ∀ v < newA, v < sl.alloc ∨ v = idx1 ∨ v = idx2 ∨ v = idx3)
    (hm1 : nd1.metaWord < 2 ^ r.wMeta) (hk1 : nd1.keysWord < 2 ^ r.wKeys)
    (hv1 : nd1.valsWord < 2 ^ r.wVals)
    (hm2 : nd2.metaWord < 2 ^ r.wMeta) (hk2 : nd2.keysWord < 2 ^ r.wKeys)
    (hv2 : nd2.valsWord < 2 ^ r.wVals)
    (hm3 : nd3.metaWord < 2 ^ r.wMeta) (hk3 : nd3.keysWord < 2 ^ r.wKeys)
    (hv3 : nd3.valsWord < 2 ^ r.wVals) :
    let w1 := writeBTreeNodeLayoutProg ((r, idx1), nd1)
    let w2 := writeBTreeNodeLayoutProg ((r, idx2), nd2)
    let w3 := writeBTreeNodeLayoutProg ((r, idx3), nd3)
    let s1 := (Memory.spec 0).clientState s w1
    let s2 := (Memory.spec 0).clientState s1 w2
    let s3 := (Memory.spec 0).clientState s2 w3
    let nodes3 := Function.update
      (Function.update (Function.update sl.nodes idx1 nd1) idx2 nd2) idx3 nd3
    (∀ u < newA, r.rdNode s3.mem (r.nodeBase + u) = nodes3 u) ∧
    (∀ i < B.totalNodes, (i < r.nodeBase ∨ r.nodeBase + newA ≤ i) →
      r.rdNode s3.mem i = r.rdNode s.mem i) ∧
    (∀ a, a ∉ r.nodeOwnedSet B → s3.mem a = s.mem a) := by
  let aux0 : ℕ → BTreeNode := fun v =>
    if v < sl.alloc then sl.nodes v else r.rdNode s.mem (r.nodeBase + v)
  have haux0 : ∀ v < newA, r.rdNode s.mem (r.nodeBase + v) = aux0 v := fun v _ => by
    dsimp only [aux0]
    split_ifs with hlt
    · exact hrep.2.2.2 v hlt
    · rfl
  obtain ⟨hnd1, hnf1, hout1⟩ := threeNodeWrites_aux_step hv hnewA_hi hu1 hm1 hk1 hv1 haux0
  obtain ⟨hnd2, hnf2, hout2⟩ := threeNodeWrites_aux_step hv hnewA_hi hu2 hm2 hk2 hv2 hnd1
  obtain ⟨hnd3, hnf3, hout3⟩ := threeNodeWrites_aux_step hv hnewA_hi hu3 hm3 hk3 hv3 hnd2
  refine ⟨fun u hu => (hnd3 u hu).trans ?_,
    fun i hi hor => (hnf3 i hi hor).trans ((hnf2 i hi hor).trans (hnf1 i hi hor)),
    fun a ha => (hout3 a ha).trans ((hout2 a ha).trans (hout1 a ha))⟩
  rcases hcov u hu with hlt | rfl | rfl | rfl <;> simp [aux0, Function.update_apply, *]

/-- Shared 4-write frame lemma for proactive root/child splits: writing 3 nodes `(idx1, nd1)`,
`(idx2, nd2)`, `(idx3, nd3)` below `newA` followed by `writeSliceAllocLayoutProg` establishes
`MemRep` for the updated slice and frames all other slices, header slots, and outside segments. -/
theorem threeNodeWrites_and_alloc_layout
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w newA idx1 idx2 idx3 : ℕ}
    {sl : BTreeSlice} {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hnewA_hi : newA ≤ B.nSlice)
    (hu1 : idx1 < newA) (hu2 : idx2 < newA) (hu3 : idx3 < newA)
    (hcov : ∀ v < newA, v < sl.alloc ∨ v = idx1 ∨ v = idx2 ∨ v = idx3)
    (hm1 : nd1.metaWord < 2 ^ r.wMeta) (hk1 : nd1.keysWord < 2 ^ r.wKeys)
    (hv1 : nd1.valsWord < 2 ^ r.wVals)
    (hm2 : nd2.metaWord < 2 ^ r.wMeta) (hk2 : nd2.keysWord < 2 ^ r.wKeys)
    (hv2 : nd2.valsWord < 2 ^ r.wVals)
    (hm3 : nd3.metaWord < 2 ^ r.wMeta) (hk3 : nd3.keysWord < 2 ^ r.wKeys)
    (hv3 : nd3.valsWord < 2 ^ r.wVals) :
    let prog :=
      writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
      writeSliceAllocLayoutProg (r, newA)
    let nodes3 := Function.update
      (Function.update (Function.update sl.nodes idx1 nd1) idx2 nd2) idx3 nd3
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 40 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice ⟨newA, sl.root, nodes3⟩ s'.mem ∧
    r.NodeEntryFrame B newA s.mem s'.mem ∧
    r.HdrEntryFrame B false s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  set w1 := writeBTreeNodeLayoutProg ((r, idx1), nd1)
  set w2 := writeBTreeNodeLayoutProg ((r, idx2), nd2)
  set w3 := writeBTreeNodeLayoutProg ((r, idx3), nd3)
  set w4 := writeSliceAllocLayoutProg (r, newA)
  set s3 := (Memory.spec 0).clientState
    ((Memory.spec 0).clientState ((Memory.spec 0).clientState s w1) w2) w3
  obtain ⟨hnodes3, hnf3, hout123⟩ := threeNodeWrites_aux_seq hv hrep hnewA_hi hu1 hu2 hu3 hcov
    hm1 hk1 hv1 hm2 hk2 hv2 hm3 hk3 hv3
  have hhdr_s3 : ∀ i < B.hdrCap, r.rdHdr s3.mem i = r.rdHdr s.mem i := fun i hi =>
    hv.rdHdr_congr_of_nodeOut hi hout123
  obtain ⟨_, hrep4, hhef4, hout4⟩ := writeSliceAllocLayout_memRep hv hnewA_hi
    ((hhdr_s3 _ hv.hhdrIdx).trans hrep.2.2.1) hnodes3 (s := s3)
  have hrw := threeNodeWrites_rwConfined (newA := newA) (nd1 := nd1) (nd2 := nd2) (nd3 := nd3)
    (s := s) hv (hu1.trans_le hnewA_hi) (hu2.trans_le hnewA_hi) (hu3.trans_le hnewA_hi)
  have hs'_eq : (Memory.spec 0).clientState s
      (w1 >>= fun _ => w2 >>= fun _ => w3 >>= fun _ => w4) = (Memory.spec 0).clientState s3 w4 := by
    rw [clientState_bind, clientState_bind, clientState_bind]
  refine ⟨hrw.frontier_eq, by simp [w1, w2, w3, w4, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind],
    hrw, hs'_eq ▸ hrep4, hs'_eq ▸ BTreeSliceRef.NodeEntryFrame.of_hdrOut hv hnf3 hout4,
    fun i hi hne _ => hs'_eq ▸ (hhef4 i hi hne (by simp)).trans (hhdr_s3 i hi),
    fun _ ha => hrw.mem_eq_of_not_mem ha⟩

theorem threeNodeWrites_and_alloc_layout_validHistory
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w newA idx1 idx2 idx3 : ℕ}
    {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hu1 : idx1 < B.nSlice) (hu2 : idx2 < B.nSlice) (hu3 : idx3 < B.nSlice) :
    let prog :=
      writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
      writeSliceAllocLayoutProg (r, newA)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  have ft1 := framedTriple_writeBTreeNodeLayout_wf hv hwf hfr hu1 (nd := nd1)
  obtain ⟨_, t1, -, -, _, hm1, hwf1⟩ := ft1.exists_eq
  have ft2 := framedTriple_writeBTreeNodeLayout_wf hv hwf1 (hfr.trans hm1.1) hu2 (nd := nd2)
  obtain ⟨_, t2, -, -, _, hm2, hwf2⟩ := ft2.exists_eq
  have ft3 := framedTriple_writeBTreeNodeLayout_wf hv hwf2 ((hfr.trans hm1.1).trans hm2.1) hu3
    (nd := nd3)
  obtain ⟨_, t3, -, -, _, hm3, hwf3⟩ := ft3.exists_eq
  have ft4 := framedTriple_writeSliceAllocLayout_wf hv hwf3
    (((hfr.trans hm1.1).trans hm2.1).trans hm3.1) (newA := newA)
  obtain ⟨_, _, -, -, _, -, hwf4⟩ := ft4.exists_eq
  have ft1234 : Memory.FramedTriple w s
      (writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
        writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
        writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
        writeSliceAllocLayoutProg (r, newA))
      40 (r.ownedSet B) fun _ t => Memory.WellFormed w t := by
    framed_triple
    · exact Set.subset_union_right
    · exact Set.subset_union_right
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  exact ⟨ft1234.validHistory, clientState_width w _ s ▸ ft1234.post⟩

/-- Opaque call wrapper for `writeBTreeNodeLayoutProg` so multi-write subroutines do not cause
exponential state unfolding inside `realize`. -/
@[expose, irreducible] def writeNodeLayoutOpProg
    (d : (BTreeSliceRef × ℕ) × BTreeNode) : Memory.Prog Unit :=
  writeBTreeNodeLayoutProg d

theorem rwConfined_writeNodeLayoutOpProg {r : BTreeSliceRef} {B : BTreePoolBounds}
    {s : Memory.State} {u : ℕ} {nd : BTreeNode} (hw : 0 < r.w) (hu : u < B.nSlice)
    (hnr : r.nodeBase + B.nSlice ≤ B.totalNodes) :
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s
      (writeNodeLayoutOpProg ((r, u), nd)) := by
  unfold writeNodeLayoutOpProg
  exact rwConfined_writeBTreeNodeLayout hw hu hnr

theorem realizesBounded_writeNodeLayoutOp :
    RealizesBounded .exact writeNodeLayoutOpProg
      (encode (α := (BTreeSliceRef × ℕ) × BTreeNode)) (encode (α := Unit))
      (fun w ((r, u), _) _ => ∃ B, r.Valid B w ∧ u < B.nSlice) (fun _ _ => 0) := by
  unfold writeNodeLayoutOpProg
  exact realizesBounded_writeBTreeNodeLayout

theorem writeNodeLayoutOpProg_eq (d : (BTreeSliceRef × ℕ) × BTreeNode) :
    writeNodeLayoutOpProg d = writeBTreeNodeLayoutProg d := by
  unfold writeNodeLayoutOpProg
  rfl

/-- Opaque call wrapper for `splitFullNodeScalarProg`. -/
@[expose, irreducible] def splitNodeLayoutOpProg
    (d : ((ℕ × ℕ) × ℕ) × BTreeNode) : Memory.Prog (BTreeNode × (ℕ × BTreeNode)) :=
  splitFullNodeScalarProg d

theorem rwConfined_splitNodeLayoutOpProg {R W : Set ℕ} {s : Memory.State}
    {d : ((ℕ × ℕ) × ℕ) × BTreeNode} :
    Memory.RWConfined R W s (splitNodeLayoutOpProg d) := by
  unfold splitNodeLayoutOpProg
  exact rwConfined_splitFullNodeScalarProg R W s d

theorem realizesBounded_splitNodeLayoutOp :
    RealizesBounded .exact splitNodeLayoutOpProg
      (encode (α := ((ℕ × ℕ) × ℕ) × BTreeNode)) (encode (α := BTreeNode × (ℕ × BTreeNode)))
      (fun w (((wK, wV), t), _) _ => 2 ≤ t ∧ 2 ≤ wK ∧ 2 * t * wK < w ∧ 2 * t * wV < w)
      (fun _ _ => 0) := by
  unfold splitNodeLayoutOpProg
  exact realizesBounded_splitFullNodeScalar

@[scoped grind =]
theorem clientState_splitNodeLayoutOpProg (d : ((ℕ × ℕ) × ℕ) × BTreeNode) (s : Memory.State) :
    (Memory.spec 0).clientState s (splitNodeLayoutOpProg d) = s := by
  unfold splitNodeLayoutOpProg
  exact clientState_splitFullNodeScalarProg d s

@[simp]
theorem clientResult_splitNodeLayoutOpProg (fp wV t : ℕ) (nd : BTreeNode) (s : Memory.State) :
    let out := splitFullNode fp wV t nd
    (Memory.spec 0).clientResult s (splitNodeLayoutOpProg (((fp + 2, wV), t), nd)) =
      (out.left, (out.sep, out.right)) := by
  unfold splitNodeLayoutOpProg
  exact clientResult_splitFullNodeScalarProg fp wV t nd s

@[simp, scoped grind =]
theorem memoryCost_splitNodeLayoutOpProg (d : ((ℕ × ℕ) × ℕ) × BTreeNode) (s : Memory.State) :
    memoryCost (splitNodeLayoutOpProg d) s = 0 := by
  unfold splitNodeLayoutOpProg
  exact memoryCost_splitFullNodeScalarProg d s

/-- Opaque call wrapper for `wordInsertAtGenProg`. -/
@[expose, irreducible] def wordInsertOpProg (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  wordInsertAtGenProg d

theorem rwConfined_wordInsertOpProg {R W : Set ℕ} {s : Memory.State}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} :
    Memory.RWConfined R W s (wordInsertOpProg d) := by
  unfold wordInsertOpProg
  exact rwConfined_wordInsertAtGenProg R W s d

theorem realizesBounded_wordInsertOp :
    RealizesBounded .exact wordInsertOpProg
      (encode (α := ((ℕ × ℕ) × ℕ) × ℕ)) (encode (α := ℕ))
      (fun w (((wL, r), v), wW) _ =>
        ∃ m, r ≤ m ∧ (m + 1) * wL < w ∧ v < 2 ^ wL ∧ wW < 2 ^ (m * wL))
      (fun _ _ => 0) := by
  unfold wordInsertOpProg
  exact realizesBounded_wordInsertAtGen

@[scoped grind =]
theorem clientState_wordInsertOpProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (wordInsertOpProg d) = s := by
  unfold wordInsertOpProg
  exact clientState_wordInsertAtGenProg d s

@[simp, scoped grind =]
theorem clientResult_wordInsertOpProg (wL r v wW : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wordInsertOpProg (((wL, r), v), wW)) =
      wordInsertAt wL r v wW := by
  unfold wordInsertOpProg
  exact clientResult_wordInsertAtGenProg wL r v wW s

@[simp, scoped grind =]
theorem memoryCost_wordInsertOpProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (wordInsertOpProg d) s = 0 := by
  unfold wordInsertOpProg
  exact memoryCost_wordInsertAtGenProg d s

/-- Opaque 4-write split helper (`3` node writes + `writeSliceAlloc`) on `BTreeSliceRef`. -/
@[expose, irreducible] def writeSplitFourLayoutProg :
    (BTreeSliceRef × (((ℕ × BTreeNode) × (ℕ × BTreeNode)) × ((ℕ × BTreeNode) × ℕ))) →
    Memory.Prog Unit
  | (r, (((idx1, nd1), (idx2, nd2)), ((idx3, nd3), newA))) => do
    let b1 ← pure (r.nodeBase + idx1)
    writePackedGenProg ((((r.base, r.offMeta), (r.wMeta, r.w)), b1), nd1.metaWord)
    writePackedGenProg ((((r.base, r.offKeys), (r.wKeys, r.w)), b1), nd1.keysWord)
    writePackedGenProg ((((r.base, r.offVals), (r.wVals, r.w)), b1), nd1.valsWord)
    let b2 ← pure (r.nodeBase + idx2)
    writePackedGenProg ((((r.base, r.offMeta), (r.wMeta, r.w)), b2), nd2.metaWord)
    writePackedGenProg ((((r.base, r.offKeys), (r.wKeys, r.w)), b2), nd2.keysWord)
    writePackedGenProg ((((r.base, r.offVals), (r.wVals, r.w)), b2), nd2.valsWord)
    let b3 ← pure (r.nodeBase + idx3)
    writePackedGenProg ((((r.base, r.offMeta), (r.wMeta, r.w)), b3), nd3.metaWord)
    writePackedGenProg ((((r.base, r.offKeys), (r.wKeys, r.w)), b3), nd3.keysWord)
    writePackedGenProg ((((r.base, r.offVals), (r.wVals, r.w)), b3), nd3.valsWord)
    writePackedGenProg ((((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx), newA)

theorem realizesBounded_writeSplitFourLayout :
    RealizesBounded .exact writeSplitFourLayoutProg
      (encode (α := BTreeSliceRef ×
        (((ℕ × BTreeNode) × (ℕ × BTreeNode)) × ((ℕ × BTreeNode) × ℕ))))
      (encode (α := Unit))
      (fun w (r, (((idx1, _), (idx2, _)), ((idx3, _), _))) _ =>
        ∃ B, r.Valid B w ∧ idx1 < B.nSlice ∧ idx2 < B.nSlice ∧ idx3 < B.nSlice)
      (fun _ _ => 0) := by
  unfold writeSplitFourLayoutProg
  realize [realizesBounded_writePackedGen]
    cases ⟨r, ⟨⟨⟨idx1, nd1⟩, ⟨idx2, nd2⟩⟩, ⟨⟨idx3, nd3⟩, newA⟩⟩⟩
  all_goals
    obtain ⟨B, hv, hu1, hu2, hu3⟩ := h
    rcases hv.hwEq with rfl
    first
    | exact hv.htot.of_le (by grind)
    | exact hv.meta_safe (by grind)
    | exact hv.keys_safe (by grind)
    | exact hv.vals_safe (by grind)
    | exact hv.hdr_safe (by grind)

theorem writeSplitFourLayoutProg_eq
    (r : BTreeSliceRef) (idx1 : ℕ) (nd1 : BTreeNode)
    (idx2 : ℕ) (nd2 : BTreeNode) (idx3 : ℕ) (nd3 : BTreeNode) (newA : ℕ) :
    writeSplitFourLayoutProg (r, (((idx1, nd1), (idx2, nd2)), ((idx3, nd3), newA))) =
      (writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
       writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
       writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
       writeSliceAllocLayoutProg (r, newA)) := by
  unfold writeSplitFourLayoutProg writeBTreeNodeLayoutProg writeSliceAllocLayoutProg
  simp only [pure_bind, bind_assoc]

theorem rwConfined_writeSplitFourLayoutProg {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w idx1 idx2 idx3 newA : ℕ} {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hu1 : idx1 < B.nSlice) (hu2 : idx2 < B.nSlice) (hu3 : idx3 < B.nSlice) :
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s
      (writeSplitFourLayoutProg (r, (((idx1, nd1), (idx2, nd2)), ((idx3, nd3), newA)))) := by
  rw [writeSplitFourLayoutProg_eq]
  exact threeNodeWrites_rwConfined hv hu1 hu2 hu3

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
