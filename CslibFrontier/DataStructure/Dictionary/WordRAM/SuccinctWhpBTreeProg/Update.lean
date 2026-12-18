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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.LocateHit
import CslibFrontier.Tactic.Realize

/-!
# Certified SWAR B+-Tree In-Place Leaf Value Update (`btreeUpdateLayoutProg`, `btreeUpdateGenProg`)

Layout-parameterized and static-`SuccinctWhp` `Memory.Prog` implementations, `O(1)`
specifications, `Memory.RWConfined`/`Memory.FramedTriple` frames, and `RealizesBounded .exact`
certificates for `btreeUpdate` (with unfolding equation `btreeUpdateGenProg_eq` for external
callers).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeUpdateLayoutProg`:
  layout-parameterized `Memory.Prog` implementation of `btreeUpdate`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeUpdateGenProg`:
  parameter-free `SuccinctWhp` `Memory.Prog` wrapper for `btreeUpdate`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeUpdateLayoutProg_spec`,
  `framedTriple_btreeUpdateLayout`, `realizesBounded_btreeUpdateLayout`: layout-level exact
  refinement, `memoryCost ≤ 274`, confinement, and `RealizesBounded .exact`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeUpdateGenProg_spec`,
  `realizesBounded_btreeUpdateGen`, `realizes_btreeUpdateGen`: backward-compatible static
  `SuccinctWhp` specification and realization certificates.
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

/-- Layout-parameterized `btreeUpdate` (`d = ((r, q), newVal)`). -/
@[irreducible] def btreeUpdateLayoutProg : (BTreeSliceRef × ℕ) × ℕ → Memory.Prog Unit
  | ((r, q), newVal) => do
    let loc ← btreeLocateHitLayoutProg (r, q)
    let (hitFlag, rest) := loc
    let ((leafIdx, rank), nd) := rest
    let z0 ← pure 0
    if hitFlag = z0 then
      pure ()
    else do
      let v' ← wordUpdateAtGenProg (((r.wValLane, rank), newVal), nd.valsWord)
      writeBTreeNodeLayoutProg ((r, leafIdx), ⟨nd.metaWord, nd.keysWord, v'⟩)

private theorem btreeUpdateLayout_hit_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q newVal leafIdx rank : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hmc : memoryCost (btreeLocateHitLayoutProg (r, q)) s ≤ 262)
    (hrw : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLocateHitLayoutProg (r, q)))
    (hst : (Memory.spec 0).clientState s (btreeLocateHitLayoutProg (r, q)) = s)
    (hleaf_lt : leafIdx < sl.alloc)
    (hres1 : (Memory.spec 0).clientResult s (btreeLocateHitLayoutProg (r, q)) =
      (1, ((leafIdx, rank), sl.nodes leafIdx))) :
    let nd := sl.nodes leafIdx
    let nd' : BTreeNode := ⟨nd.metaWord, nd.keysWord,
      wordUpdateAt r.wValLane rank newVal nd.valsWord⟩
    Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s
      (btreeUpdateLayoutProg ((r, q), newVal)) ∧
    (Memory.spec 0).clientState s (btreeUpdateLayoutProg ((r, q), newVal)) =
      (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, leafIdx), nd')) ∧
    memoryCost (btreeUpdateLayoutProg ((r, q), newVal)) s ≤ 274 := by
  set nd := sl.nodes leafIdx
  let nd' : BTreeNode := ⟨nd.metaWord, nd.keysWord,
    wordUpdateAt r.wValLane rank newVal nd.valsWord⟩
  have hrw_w := rwConfined_writeBTreeNodeLayout (nd := nd') (s := s) hv.w_pos
    (hleaf_lt.trans_le hrep.1) hv.hnodeRange
  refine ⟨?_, ?_, ?_⟩
  · unfold btreeUpdateLayoutProg
    refine Memory.RWConfined.bind_same (hrw.mono Set.Subset.rfl (Set.empty_subset _)) ?_
    rw [hst, hres1]
    simp only [pure_bind, Nat.one_ne_zero, ↓reduceIte]
    refine Memory.RWConfined.bind_same (rwConfined_wordUpdateAtGenProg _ _ _ _) ?_
    rw [clientState_wordUpdateAtGenProg, clientResult_wordUpdateAtGenProg]
    exact hrw_w.mono Set.subset_union_right Set.Subset.rfl
  · unfold btreeUpdateLayoutProg
    rw [clientState_bind, hst, hres1]
    simp only [pure_bind, Nat.one_ne_zero, ↓reduceIte]
    rw [clientState_bind, clientState_wordUpdateAtGenProg, clientResult_wordUpdateAtGenProg]
  · unfold btreeUpdateLayoutProg
    rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres1]
    simp only [pure_bind, Nat.one_ne_zero, ↓reduceIte, ← PFunctor.FreeM.bind_eq_bind,
      memoryCost_bind, clientResult_wordUpdateAtGenProg, memoryCost_wordUpdateAtGenProg,
      memoryCost_writeBTreeNodeLayout]
    omega

theorem btreeUpdateLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w q newVal : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (hq : q < 2 ^ r.fpBits) (hval : newVal < 2 ^ r.wValLane) :
    let prog := btreeUpdateLayoutProg ((r, q), newVal)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 274 ∧
    Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  obtain ⟨hst, hmc, hrw, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
  rcases hres with ⟨hres0, _, _, hupd0⟩ |
      ⟨leafIdx, rank, hres1, hleaf_lt, hrc, hcnt_le, hm_lt, hk_lt, _, hvw_cnt, _, _, hupd1⟩
  · unfold btreeUpdateLayoutProg
    exact btreeLocateHitLayout_miss_unit hrep hrw hres0
      (by simp only [pure_bind, ↓reduceIte]) (hupd0 newVal)
  · set nd := sl.nodes leafIdx
    let nd' : BTreeNode := ⟨nd.metaWord, nd.keysWord,
      wordUpdateAt r.wValLane rank newVal nd.valsWord⟩
    obtain ⟨hfr, hrep', hnef, hout⟩ := writeBTreeNodeLayout_inPlace_memRep (nd := nd') hv hrep
      hleaf_lt hm_lt hk_lt (btreeUpdate_nd_vals_lt hv hrc hcnt_le hval hvw_cnt) (s := s)
    obtain ⟨hrw', h_cs, h_mc⟩ := btreeUpdateLayout_hit_eval hv hrep hmc hrw hst hleaf_lt hres1
    exact ⟨h_cs ▸ hfr, h_mc, hrw', h_cs.symm ▸ (hupd1 newVal).symm ▸ hrep',
      h_cs ▸ hnef, fun a ha => h_cs ▸ hout a ha⟩

private theorem btreeUpdateLayout_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q newVal : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let prog := btreeUpdateLayoutProg ((r, q), newVal)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  obtain ⟨hst, _, hrw_loc, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
  have hvh_loc := Memory.rwConfined_readOnly_validHistory (w := w) hrw_loc
    (hv.ownedSet_lt_frontier hfr)
  unfold btreeUpdateLayoutProg
  dsimp only
  rcases hres with ⟨hres0, _⟩ | ⟨leafIdx, rank, hres1, hleaf_lt, _⟩
  · rw [validHistory_bind', clientState_bind, hst, hres0]
    exact ⟨⟨hvh_loc, trivial⟩, hwf⟩
  · obtain ⟨hvh_w, _, _, hwf_w⟩ := framedTriple_iff_realization.mp
      (framedTriple_writeBTreeNodeLayout_wf hv hwf hfr (hleaf_lt.trans_le hrep.1)
        (nd := ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
          wordUpdateAt r.wValLane rank newVal (sl.nodes leafIdx).valsWord⟩))
    rw [validHistory_bind', clientState_bind, hst, hres1]
    simp only [pure_bind, Nat.one_ne_zero, ↓reduceIte, wordUpdateAtGenProg_eq_pure]
    exact ⟨⟨hvh_loc, hvh_w⟩, hwf_w⟩

theorem framedTriple_btreeUpdateLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w q newVal : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (hq : q < 2 ^ r.fpBits) (hval : newVal < 2 ^ r.wValLane) :
    Memory.FramedTriple w s (btreeUpdateLayoutProg ((r, q), newVal)) 274 (r.nodeOwnedSet B)
      fun _ t =>
        r.MemRep B.nSlice (btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal) t.mem ∧
        r.NodeEntryFrame B sl.alloc s.mem t.mem ∧
        Memory.WellFormed w t := by
  obtain ⟨_, hmc, hrw, hrep', hnef, _⟩ :=
    btreeUpdateLayoutProg_spec hv hrep hvalid hq hval (s := s)
  obtain ⟨hvh, hwf'⟩ := btreeUpdateLayout_validHistory hv hwf hfr hrep hvalid hq
  exact framedTriple_iff_realization.mpr ⟨hvh, hmc, hrw.modifies, hrep', hnef, hwf'⟩

theorem realizesBounded_btreeUpdateLayout :
    RealizesBounded .exact btreeUpdateLayoutProg
      (encode (α := (BTreeSliceRef × ℕ) × ℕ)) (encode (α := Unit))
      BTreeLayoutUpdatePre (fun _ _ => 0) := by
  unfold btreeUpdateLayoutProg
  realize [realizesBounded_btreeLocateHitLayout, realizesBounded_wordUpdateAtGen,
    realizesBounded_writeBTreeNodeLayout] cases ⟨⟨r, q⟩, newVal⟩
  all_goals
    obtain ⟨B, sl, mf, hv, hrep, hvalid, hq, hval⟩ := h
    rcases hv.hwEq with rfl
    try exact ⟨B, sl, mf, hv, hrep, hvalid, hq⟩
  all_goals
    obtain ⟨hst, _, _, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
    rcases hres with ⟨hres0, _⟩ |
        ⟨leafIdx, rank, hres1, hleaf_lt, hrc, hcnt_le, _, _, _, hvw_cnt, _⟩
    · simp_all
    simp only [hst, hres1] at *
    first
    | exact ⟨metaCount (sl.nodes leafIdx).metaWord, hv.wValLane_pos_of_nSlice_pos (by grind), hrc,
        hv.mul_val_lt (by omega), hval, hvw_cnt⟩
    | exact ⟨B, hv, hleaf_lt.trans_le hrep.1⟩

/-- Parameter-free `btreeUpdate` (`d = ((((cp, base), sIdx), q), newVal)`). -/
@[irreducible] def btreeUpdateGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | ((((cp, base), sIdx), q), newVal) => do
    let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
    btreeUpdateLayoutProg ((r, q), newVal)

/-- Unfolding equation for `btreeUpdateGenProg` into `whpBTreeSliceRefProg` and
`btreeUpdateLayoutProg`. -/
theorem btreeUpdateGenProg_eq (cp : WhpCoreParams) (base sIdx q newVal : ℕ) :
    btreeUpdateGenProg ((((cp, base), sIdx), q), newVal) =
      (do
        let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
        btreeUpdateLayoutProg ((r, q), newVal)) := by
  unfold btreeUpdateGenProg
  rfl

theorem btreeUpdateGenProg_spec {c U V w n_max base sIdx insCount q newVal : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hv : ValidWhpSlice n_max insCount sl mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) (hval : newVal < 2 ^ valLaneBitsWhp n_max) :
    let prog := btreeUpdateGenProg ((((mkWhpCoreParams c U V w n_max, base), sIdx), q), newVal)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl q newVal
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 274 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BTreeSliceMemRep base c U V w n_max sIdx sl' s'.mem ∧
    (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s'.mem) ∧
    (∀ a, a < base + offBtMeta c U V w n_max ∨ base + offTrieChild0 c U V w n_max ≤ a →
      s'.mem a = s.mem a) := by
  have hth := henv.2.2.2.1
  obtain ⟨hr_val, hr_rep, hr_sl, hq', hend⟩ := whpBTreeSlice_gen_setup henv hsIdx hins hv hrep hq
  have hv' : newVal < 2 ^ (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).wValLane :=
    by rwa [whpBTreeSliceRef_wValLane hth]
  obtain ⟨hfr, hmc, _, hrep', hnef, hout⟩ :=
    btreeUpdateLayoutProg_spec hr_val hr_rep hr_sl hq' hv' (s := s)
  have hhef := whp_nodeOut_hdrFrame (tR := true) henv.2.1 hth hout
  unfold btreeUpdateGenProg
  dsimp only
  rw [whpBTreeSliceRefProg_eq_pure, pure_bind]
  refine ⟨hfr, hmc, fun ⟨hwf, hf⟩ => (btreeUpdateLayout_validHistory hr_val hwf
    (hend.trans hf) hr_rep hr_sl hq').1, (whpBTreeSliceRef_memRep_iff hth).mpr ?_,
    fun _ hsIdx' hne _ hr₂ => whp_other_slice_memRep henv hsIdx' hne hr_rep.1 hhef hnef hr₂,
    fun _ ha => hout _ (whp_nodeOwned_outside hth ha)⟩
  simpa only [whpBTreePoolBounds_nSlice, whpBTreeSliceRef_fpBits hth, whpBTreeSliceRef_wValLane hth,
    whpBTreeSliceRef_tMin hth] using hrep'

theorem realizesBounded_btreeUpdateGen :
    RealizesBounded .exact btreeUpdateGenProg
      (encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ))
      (encode (α := Unit))
      BTreeModGenPre
      (fun _ _ => 0) := by
  unfold btreeUpdateGenProg
  realize [realizesBounded_whpBTreeSliceRef, realizesBounded_btreeUpdateLayout]
    cases ⟨⟨⟨⟨cp, base⟩, sIdx⟩, q⟩, newVal⟩
  all_goals
    obtain ⟨h1, h2, h3⟩ := h.toLayoutUpdate
    try rw [clientState_whpBTreeSliceRefProg, clientResult_whpBTreeSliceRefProg]
    first | exact h1 | exact h2 | exact h3

theorem realizes_btreeUpdateGen :
    Realizes .exact btreeUpdateGenProg
      (encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ))
      (encode (α := Unit))
      BTreeModGenPre
      (fun _ _ => 0) :=
  realizesBounded_btreeUpdateGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
