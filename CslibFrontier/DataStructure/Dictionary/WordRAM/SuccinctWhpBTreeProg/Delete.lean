/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Pre
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.LocateHit
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Certified SWAR B+-Tree Lazy Leaf Deletion (`btreeDeleteLayoutProg`, `btreeDeleteGenProg`)

Layout-parameterized and static-`SuccinctWhp` `Memory.Prog` implementations, `O(1)`
specifications, `Memory.RWConfined`/`Memory.FramedTriple` frames, and `RealizesBounded .exact`
certificates for `btreeDelete`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeDeleteLayoutProg`:
  layout-parameterized `Memory.Prog` implementation of `btreeDelete`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeDeleteGenProg`:
  parameter-free `SuccinctWhp` `Memory.Prog` wrapper for `btreeDelete`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeDeleteLayoutProg_spec`,
  `framedTriple_btreeDeleteLayout`, `realizesBounded_btreeDeleteLayout`: layout-level exact
  refinement, `memoryCost ≤ 274`, confinement, and `RealizesBounded .exact`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeDeleteGenProg_spec`,
  `realizes_btreeDeleteGen`: backward-compatible static `SuccinctWhp` specification and
  realization certificates.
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

/-- Layout-parameterized `btreeDelete` (`d = (r, q)`). -/
@[irreducible] def btreeDeleteLayoutProg : BTreeSliceRef × ℕ → Memory.Prog Unit
  | (r, q) => do
    let loc ← btreeLocateHitLayoutProg (r, q)
    let (hitFlag, rest) := loc
    let ((leafIdx, rank), nd) := rest
    let z0 ← pure 0
    if hitFlag = z0 then
      pure ()
    else do
      let cnt ← pure (nd.metaWord / 2)
      let m' ← pure (1 + 2 * (cnt - 1))
      let k' ← wordDeleteAtGenProg ((r.fpBits + 2, rank), nd.keysWord)
      let v' ← wordDeleteAtGenProg ((r.wValLane, rank), nd.valsWord)
      writeBTreeNodeLayoutProg ((r, leafIdx), ⟨m', k', v'⟩)

private theorem btreeDelete_hit_nd_lt {r : BTreeSliceRef} {B : BTreePoolBounds} {w rank : ℕ}
    {nd : BTreeNode} (hv : r.Valid B w) (hrc : rank < metaCount nd.metaWord)
    (hcnt_le : metaCount nd.metaWord ≤ 2 * r.tMin - 1)
    (hkw_cnt : nd.keysWord < 2 ^ (metaCount nd.metaWord * (r.fpBits + 2)))
    (hvw_cnt : nd.valsWord < 2 ^ (metaCount nd.metaWord * r.wValLane)) :
    let nd' : BTreeNode := ⟨mkNodeMeta true (metaCount nd.metaWord - 1),
      wordDeleteAt (r.fpBits + 2) rank nd.keysWord,
      wordDeleteAt r.wValLane rank nd.valsWord⟩
    nd'.metaWord < 2 ^ r.wMeta ∧ nd'.keysWord < 2 ^ r.wKeys ∧ nd'.valsWord < 2 ^ r.wVals := by
  set cnt := metaCount nd.metaWord
  have hcnt_pos : 1 ≤ cnt := by omega
  have hdel_lt {b w0 : ℕ} (hw0 : w0 < 2 ^ (cnt * b)) :
      wordDeleteAt b rank w0 < 2 ^ (2 * r.tMin * b) :=
    (wordDeleteAt_lt (m := cnt - 1) (Nat.le_sub_one_of_lt hrc)
      (by rwa [Nat.sub_add_cancel hcnt_pos])).trans_le
      (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right b ((Nat.sub_le cnt 1).trans (hcnt_le.trans (Nat.sub_le _ _)))))
  exact ⟨by grind [mkNodeMeta], hv.hwKeys ▸ hdel_lt hkw_cnt, hv.hwVals ▸ hdel_lt hvw_cnt⟩

private theorem btreeDeleteLayout_hit_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q leafIdx rank : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hmc : memoryCost (btreeLocateHitLayoutProg (r, q)) s ≤ 262)
    (hrw : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLocateHitLayoutProg (r, q)))
    (hst : (Memory.spec 0).clientState s (btreeLocateHitLayoutProg (r, q)) = s)
    (hleaf_lt : leafIdx < sl.alloc)
    (hres1 : (Memory.spec 0).clientResult s (btreeLocateHitLayoutProg (r, q)) =
      (1, ((leafIdx, rank), sl.nodes leafIdx))) :
    let nd := sl.nodes leafIdx
    let nd' : BTreeNode := ⟨mkNodeMeta true (metaCount nd.metaWord - 1),
      wordDeleteAt (r.fpBits + 2) rank nd.keysWord,
      wordDeleteAt r.wValLane rank nd.valsWord⟩
    Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s (btreeDeleteLayoutProg (r, q)) ∧
    (Memory.spec 0).clientState s (btreeDeleteLayoutProg (r, q)) =
      (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, leafIdx), nd')) ∧
    memoryCost (btreeDeleteLayoutProg (r, q)) s ≤ 274 := by
  set nd := sl.nodes leafIdx
  set cnt := metaCount nd.metaWord
  have hcnt_div : nd.metaWord / 2 = cnt := rfl
  let nd' : BTreeNode := ⟨mkNodeMeta true (cnt - 1),
    wordDeleteAt (r.fpBits + 2) rank nd.keysWord,
    wordDeleteAt r.wValLane rank nd.valsWord⟩
  have hrw_w := rwConfined_writeBTreeNodeLayout (nd := nd') (s := s) hv.w_pos
    (hleaf_lt.trans_le hrep.1) hv.hnodeRange
  refine ⟨?_, ?_, ?_⟩
  · unfold btreeDeleteLayoutProg
    refine Memory.RWConfined.bind_same (hrw.mono Set.Subset.rfl (Set.empty_subset _)) ?_
    rw [hst, hres1]
    simp only [pure_bind, Nat.one_ne_zero, ↓reduceIte, hcnt_div]
    refine Memory.RWConfined.bind_same (rwConfined_wordDeleteAtGenProg _ _ _ _) ?_
    rw [clientState_wordDeleteAtGenProg, clientResult_wordDeleteAtGenProg]
    refine Memory.RWConfined.bind_same (rwConfined_wordDeleteAtGenProg _ _ _ _) ?_
    rw [clientState_wordDeleteAtGenProg, clientResult_wordDeleteAtGenProg]
    exact hrw_w.mono Set.subset_union_right Set.Subset.rfl
  · unfold btreeDeleteLayoutProg
    rw [clientState_bind, hst, hres1]
    simp only [pure_bind, Nat.one_ne_zero, ↓reduceIte, hcnt_div]
    rw [clientState_bind, clientState_wordDeleteAtGenProg, clientResult_wordDeleteAtGenProg,
      clientState_bind, clientState_wordDeleteAtGenProg, clientResult_wordDeleteAtGenProg]
    rfl
  · prog_cost [btreeDeleteLayoutProg, hst, hres1, Nat.one_ne_zero, hcnt_div,
      clientState_wordDeleteAtGenProg, clientResult_wordDeleteAtGenProg,
      memoryCost_wordDeleteAtGenProg, memoryCost_writeBTreeNodeLayout]

theorem btreeDeleteLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let prog := btreeDeleteLayoutProg (r, q)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeDelete r.fpBits r.wValLane r.tMin sl q
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 274 ∧
    Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  obtain ⟨hst, hmc, hrw, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
  rcases hres with ⟨hres0, _, hdel0, _⟩ |
      ⟨leafIdx, rank, hres1, hleaf_lt, hrc, hcnt_le, _, _, hkw_cnt, hvw_cnt, _, hdel1, _⟩
  · unfold btreeDeleteLayoutProg
    exact btreeLocateHitLayout_miss_unit hrep hrw hres0
      (by simp only [pure_bind, ↓reduceIte]) hdel0
  · obtain ⟨hm'_lt, hk'_lt, hv'_lt⟩ := btreeDelete_hit_nd_lt hv hrc hcnt_le hkw_cnt hvw_cnt
    obtain ⟨hfr, hrep', hnef, hout⟩ :=
      writeBTreeNodeLayout_inPlace_memRep hv hrep hleaf_lt hm'_lt hk'_lt hv'_lt (s := s)
    obtain ⟨hrw', h_cs, h_mc⟩ := btreeDeleteLayout_hit_eval hv hrep hmc hrw hst hleaf_lt hres1
    exact ⟨h_cs ▸ hfr, h_mc, hrw', h_cs.symm ▸ hdel1.symm ▸ hrep',
      h_cs ▸ hnef, fun a ha => h_cs ▸ hout a ha⟩

private theorem btreeDeleteLayout_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let prog := btreeDeleteLayoutProg (r, q)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  obtain ⟨hst, _, hrw_loc, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
  have hvh_loc := Memory.rwConfined_readOnly_validHistory (w := w) hrw_loc
    (hv.ownedSet_lt_frontier hfr)
  unfold btreeDeleteLayoutProg
  dsimp only
  rcases hres with ⟨hres0, _⟩ | ⟨leafIdx, rank, hres1, hleaf_lt, _⟩
  · rw [validHistory_bind', clientState_bind, hst, hres0]
    exact ⟨⟨hvh_loc, trivial⟩, hwf⟩
  · obtain ⟨hvh_w, _, _, hwf_w⟩ := framedTriple_iff_realization.mp
      (framedTriple_writeBTreeNodeLayout_wf hv hwf hfr (hleaf_lt.trans_le hrep.1)
        (nd := ⟨1 + 2 * ((sl.nodes leafIdx).metaWord / 2 - 1),
          wordDeleteAt (r.fpBits + 2) rank (sl.nodes leafIdx).keysWord,
          wordDeleteAt r.wValLane rank (sl.nodes leafIdx).valsWord⟩))
    rw [validHistory_bind', clientState_bind, hst, hres1]
    simp only [pure_bind, Nat.one_ne_zero, ↓reduceIte, wordDeleteAtGenProg_eq_pure]
    exact ⟨⟨hvh_loc, hvh_w⟩, hwf_w⟩

theorem framedTriple_btreeDeleteLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    Memory.FramedTriple w s (btreeDeleteLayoutProg (r, q)) 274 (r.nodeOwnedSet B)
      fun _ t =>
        r.MemRep B.nSlice (btreeDelete r.fpBits r.wValLane r.tMin sl q) t.mem ∧
        r.NodeEntryFrame B sl.alloc s.mem t.mem ∧
        Memory.WellFormed w t := by
  obtain ⟨_, hmc, hrw, hrep', hnef, _⟩ := btreeDeleteLayoutProg_spec hv hrep hvalid hq (s := s)
  obtain ⟨hvh, hwf'⟩ := btreeDeleteLayout_validHistory hv hwf hfr hrep hvalid hq
  exact framedTriple_iff_realization.mpr ⟨hvh, hmc, hrw.modifies, hrep', hnef, hwf'⟩

theorem realizesBounded_btreeDeleteLayout :
    RealizesBounded .exact btreeDeleteLayoutProg
      (encode (α := BTreeSliceRef × ℕ)) (encode (α := Unit))
      BTreeLayoutQueryPre (fun _ _ => 0) := by
  unfold btreeDeleteLayoutProg
  realize [realizesBounded_btreeLocateHitLayout, realizesBounded_wordDeleteAtGen,
    realizesBounded_writeBTreeNodeLayout] cases ⟨r, q⟩
  all_goals
    obtain ⟨B, sl, mf, hv, hrep, hvalid, hq⟩ := h
    rcases hv.hwEq with rfl
    try first
      | exact hv.two_lt_pow_w
      | exact hv.fits_fpBits_add_two
  all_goals
    obtain ⟨hst, _, _, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
    rcases hres with ⟨hres0, _⟩ |
        ⟨leafIdx, rank, hres1, hleaf_lt, hrc, hcnt_le, _, _, hkw_cnt, hvw_cnt, _⟩
    · simp_all
    simp only [hst, hres1] at *
    have hcnt_div : (sl.nodes leafIdx).metaWord / 2 = metaCount (sl.nodes leafIdx).metaWord := rfl
    first
    | exact hcnt_div ▸ hv.fits_of_lt_four_tMin (by omega)
    | exact hcnt_div ▸ (by omega : 1 ≤ metaCount (sl.nodes leafIdx).metaWord)
    | exact ⟨metaCount (sl.nodes leafIdx).metaWord - 1, by omega, by omega,
        hv.mul_key_lt (by omega), by rwa [Nat.sub_add_cancel (by omega)]⟩
    | exact ⟨metaCount (sl.nodes leafIdx).metaWord - 1, hv.wValLane_pos_of_nSlice_pos (by grind),
        by omega, hv.mul_val_lt (by omega), by rwa [Nat.sub_add_cancel (by omega)]⟩
    | exact ⟨B, hv, hleaf_lt.trans_le hrep.1⟩

/-- Parameter-free `btreeDelete` (`d = (((cp, base), sIdx), q)`). -/
@[irreducible] def btreeDeleteGenProg :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, base), sIdx), q) => do
    let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
    btreeDeleteLayoutProg (r, q)

theorem btreeDeleteGenProg_spec {c U V w n_max base sIdx insCount q : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hv : ValidWhpSlice n_max insCount sl mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) :
    let prog := btreeDeleteGenProg (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl q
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
  obtain ⟨hfr, hmc, _, hrep', hnef, hout⟩ :=
    btreeDeleteLayoutProg_spec hr_val hr_rep hr_sl hq' (s := s)
  have hhef := whp_nodeOut_hdrFrame (tR := true) henv.2.1 hth hout
  unfold btreeDeleteGenProg
  dsimp only
  rw [whpBTreeSliceRefProg_eq_pure, pure_bind]
  refine ⟨hfr, hmc, fun ⟨hwf, hf⟩ => (btreeDeleteLayout_validHistory hr_val hwf
    (hend.trans hf) hr_rep hr_sl hq').1, (whpBTreeSliceRef_memRep_iff hth).mpr ?_,
    fun _ hsIdx' hne _ hr₂ => whp_other_slice_memRep henv hsIdx' hne hr_rep.1 hhef hnef hr₂,
    fun _ ha => hout _ (whp_nodeOwned_outside hth ha)⟩
  simpa only [whpBTreePoolBounds_nSlice, whpBTreeSliceRef_fpBits hth, whpBTreeSliceRef_wValLane hth,
    whpBTreeSliceRef_tMin hth] using hrep'

private theorem realizesBounded_btreeDeleteGen :
    RealizesBounded .exact btreeDeleteGenProg
      (encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (encode (α := Unit))
      BTreeQueryGenPre
      (fun _ _ => 0) := by
  unfold btreeDeleteGenProg
  realize [realizesBounded_whpBTreeSliceRef, realizesBounded_btreeDeleteLayout]
    cases ⟨⟨⟨cp, base⟩, sIdx⟩, q⟩
  all_goals
    obtain ⟨h1, h2, h3⟩ := h.toLayout
    try rw [clientState_whpBTreeSliceRefProg, clientResult_whpBTreeSliceRefProg]
    first | exact h1 | exact h2 | exact h3

theorem realizes_btreeDeleteGen :
    Realizes .exact btreeDeleteGenProg
      (encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (encode (α := Unit))
      BTreeQueryGenPre
      (fun _ _ => 0) :=
  realizesBounded_btreeDeleteGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
