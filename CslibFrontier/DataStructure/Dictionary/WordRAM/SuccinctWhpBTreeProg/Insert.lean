/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Pre
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.EnsureRoot
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.DescendSplit
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.FinishLeaf
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Certified Top-Down B+-Tree Insertion (`btreeInsertLayoutProg`, `btreeInsertGenProg`)

Assembles `ensureAndSplitRootLayoutProg`, `descendSplitLoopLayoutProg`, and
`finishLeafInsertLayoutProg` into `btreeInsertLayoutProg` and thin wrapper `btreeInsertGenProg`,
with `O(1)` (`memoryCost ≤ 2426`) specifications, `Memory.RWConfined`/`Memory.FramedTriple`
frames, and separate `RealizesBounded .exact` native execution certificates (whose instruction
cost has a uniform realization multiplier).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeInsertLayoutProg`:
  layout-parameterized `Memory.Prog` implementation of `btreeInsert`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeInsertGenProg`:
  parameter-free `SuccinctWhp` `Memory.Prog` wrapper for `btreeInsert`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeInsertLayoutProg_spec`,
  `framedTriple_btreeInsertLayout`, `realizesBounded_btreeInsertLayout`: layout-level exact
  refinement, `memoryCost ≤ 2426`, confinement, and `RealizesBounded .exact`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeInsertGenProg_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_btreeInsertGen`: backward-compatible
  static `SuccinctWhp` specification and realization certificates.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Layout-parameterized `btreeInsert` (`d = ((r, q), val)`), factored cleanly into
`ensureAndSplitRootLayoutProg`, `descendSplitLoopLayoutProg`, and `finishLeafInsertLayoutProg`. -/
@[irreducible] def btreeInsertLayoutProg : (BTreeSliceRef × ℕ) × ℕ → Memory.Prog Unit
  | ((r, q), val) => do
    let ar1 ← ensureAndSplitRootLayoutProg r
    let ar2 ← descendSplitLoopLayoutProg (((r, q), ar1), hMaxBTree)
    finishLeafInsertLayoutProg (((r, ar2.2), q), val)

private theorem btreeInsert_frames {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {s s1 s2 s3 : Memory.State} {a1 a2 : ℕ}
    (hv : r.Valid B w) (ha12 : a1 ≤ a2)
    (hnf1 : r.NodeEntryFrame B a1 s.mem s1.mem)
    (hhef1 : r.HdrEntryFrame B true s.mem s1.mem)
    (hnf2 : r.NodeEntryFrame B a2 s1.mem s2.mem)
    (hhef2 : r.HdrEntryFrame B false s1.mem s2.mem)
    (hnf3 : r.NodeEntryFrame B a2 s2.mem s3.mem)
    (hout3 : ∀ a, a ∉ r.nodeOwnedSet B → s3.mem a = s2.mem a) :
    r.NodeEntryFrame B a2 s.mem s3.mem ∧ r.HdrEntryFrame B true s.mem s3.mem := by
  have hhef3 : r.HdrEntryFrame B true s2.mem s3.mem := fun i hi _ _ =>
    hv.rdHdr_congr_of_nodeOut hi hout3
  exact ⟨(hnf1.trans ha12 hnf2).trans le_rfl hnf3,
    (hhef1.trans hhef2.mono_false).trans hhef3⟩

private theorem btreeInsertLayout_cs_and_mc {r : BTreeSliceRef} {B : BTreePoolBounds}
    {q val : ℕ} {sl : BTreeSlice} {s : Memory.State} :
    let s1 := (Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r)
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
    let s2 := (Memory.spec 0).clientState s1
      (descendSplitLoopLayoutProg (((r, q), (sl1.alloc, sl1.root)), hMaxBTree))
    let p := descendSplitToLeaf r.fpBits r.wValLane r.tMin hMaxBTree sl1 sl1.root q
    (Memory.spec 0).clientResult s (ensureAndSplitRootLayoutProg r) = (sl1.alloc, sl1.root) →
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s (ensureAndSplitRootLayoutProg r) →
    (Memory.spec 0).clientResult s1
      (descendSplitLoopLayoutProg (((r, q), (sl1.alloc, sl1.root)), hMaxBTree)) =
      (p.1.alloc, p.2) →
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s1
      (descendSplitLoopLayoutProg (((r, q), (sl1.alloc, sl1.root)), hMaxBTree)) →
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s2
      (finishLeafInsertLayoutProg (((r, p.2), q), val)) →
    memoryCost (ensureAndSplitRootLayoutProg r) s ≤ 50 →
    memoryCost (descendSplitLoopLayoutProg (((r, q), (sl1.alloc, sl1.root)), hMaxBTree)) s1 ≤
      52 * hMaxBTree →
    memoryCost (finishLeafInsertLayoutProg (((r, p.2), q), val)) s2 ≤ 24 →
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s (btreeInsertLayoutProg ((r, q), val)) ∧
    (Memory.spec 0).clientState s (btreeInsertLayoutProg ((r, q), val)) =
      (Memory.spec 0).clientState s2 (finishLeafInsertLayoutProg (((r, p.2), q), val)) ∧
    memoryCost (btreeInsertLayoutProg ((r, q), val)) s ≤ 2426 := by
  intro s1 sl1 s2 p hres1 hrw1 hres2 hrw2 hrw3 hmc1 hmc2 hmc3
  have hrw3' := hrw3.mono (Set.subset_union_right : r.nodeOwnedSet B ⊆ r.ownedSet B)
    (Set.subset_union_right : r.nodeOwnedSet B ⊆ r.ownedSet B)
  refine ⟨?_, ?_, ?_⟩
  · unfold btreeInsertLayoutProg
    refine Memory.RWConfined.bind_same hrw1 ?_
    rw [hres1]
    refine Memory.RWConfined.bind_same hrw2 ?_
    rw [hres2]
    exact hrw3'
  · unfold btreeInsertLayoutProg
    dsimp only
    rw [clientState_bind, hres1, clientState_bind, hres2]
  · dsimp only [s1, s2] at hres2 hmc2 hmc3
    have hmc2' : memoryCost (descendSplitLoopLayoutProg (((r, q), (sl1.alloc, sl1.root)),
        hMaxBTree)) ((Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r)) ≤ 2184 :=
      hmc2.trans (by rw [hMaxBTree_eq])
    prog_cost [btreeInsertLayoutProg, hres1, hres2]

theorem btreeInsertLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice)
    (hq : q < 2 ^ r.fpBits) (hval : val < 2 ^ r.wValLane) :
    let prog := btreeInsertLayoutProg ((r, q), val)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeInsert r.fpBits r.wValLane r.tMin sl q val
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 2426 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl'.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  obtain ⟨hfr1, hres1, hmc1, hrw1, hrep1, halloc1, ⟨T1, hrt1, hht1, hnf1, hv1⟩,
    hnf_1, hhef_1, _⟩ := ensureAndSplitRootLayoutProg_spec hv hrep hvalid (by omega) (s := s)
  set s1 := (Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r)
  set sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
  have hhi : 2 ^ r.fpBits - 1 < 2 ^ r.fpBits := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  obtain ⟨hfr2, hres2, hmc2, hrw2, _, hrep2, ⟨_, cntL, _, _, hcntL, _, _, _, hvlf⟩,
    hnf_2, hhef_2, _⟩ := descendSplitLoopLayoutProg_spec hv hrep1 (by omega) hrt1 hnf1 hht1
      (Nat.zero_le q) (by omega) hhi hv1 (s := s1) (fuel := hMaxBTree)
  set s2 := (Memory.spec 0).clientState s1
    (descendSplitLoopLayoutProg (((r, q), (sl1.alloc, sl1.root)), hMaxBTree))
  set p := descendSplitToLeaf r.fpBits r.wValLane r.tMin hMaxBTree sl1 sl1.root q
  obtain ⟨hfr3, hmc3, hrw3, hrep3, hnf_3, hout3⟩ :=
    finishLeafInsertLayoutProg_spec hv hrep2 hcntL
      (hq.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))) hval hvlf (s := s2)
  have hp_le : sl1.alloc ≤ p.1.alloc :=
    descendSplitToLeaf_alloc_le r.fpBits r.wValLane r.tMin sl1 hMaxBTree sl1.root q
  obtain ⟨hnf_all, hhef_all⟩ :=
    btreeInsert_frames hv hp_le hnf_1 hhef_1 hnf_2 hhef_2 hnf_3 hout3
  obtain ⟨hrw_all, h_cs, hmc_all⟩ :=
    btreeInsertLayout_cs_and_mc hres1 hrw1 hres2 hrw2 hrw3 hmc1 hmc2
      (by simpa only [s1, s2, sl1, p] using (hmc3.le.trans (by decide)))
  have hfin_alloc : (btreeInsert r.fpBits r.wValLane r.tMin sl q val).alloc = p.1.alloc := by
    simp only [btreeInsert, finishLeafInsert]
    split_ifs <;> rfl
  exact ⟨h_cs ▸ hfr3.trans (hfr2.trans hfr1), hmc_all, hrw_all, h_cs ▸ hrep3,
    h_cs ▸ hfin_alloc.symm ▸ hnf_all, h_cs ▸ hhef_all, fun _ ha => hrw_all.mem_eq_of_not_mem ha⟩

private theorem btreeInsertLayout_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q val : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice)
    (hq : q < 2 ^ r.fpBits) (hval : val < 2 ^ r.wValLane) :
    let prog := btreeInsertLayoutProg ((r, q), val)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  obtain ⟨hvh1, hwf1⟩ := ensureAndSplitRootLayout_validHistory hv hwf hfr hrep hvalid (by omega)
  obtain ⟨hfr1, hres1, _, _, hrep1, halloc1, ⟨T1, hrt1, hht1, hnf1, hv1⟩, _, _, _⟩ :=
    ensureAndSplitRootLayoutProg_spec hv hrep hvalid (by omega) (s := s)
  set s1 := (Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r)
  have hhi : 2 ^ r.fpBits - 1 < 2 ^ r.fpBits := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  obtain ⟨hvh2, hwf2⟩ := descendSplitLoopLayout_validHistory hv hwf1 (hfr1 ▸ hfr) hrep1
    (by omega) hrt1 hnf1 hv1
  obtain ⟨hfr2, hres2, _, _, _, hrep2, ⟨_, cntL, _, _, hcntL, _, _, _, hvlf⟩,
    _, _, _⟩ := descendSplitLoopLayoutProg_spec hv hrep1 (by omega) hrt1 hnf1 hht1
      (Nat.zero_le q) (by omega) hhi hv1 (s := s1) (fuel := hMaxBTree)
  set sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
  set s2 := (Memory.spec 0).clientState s1
    (descendSplitLoopLayoutProg (((r, q), (sl1.alloc, sl1.root)), hMaxBTree))
  obtain ⟨hvh3, hwf3⟩ := finishLeafInsertLayout_validHistory hv hwf2 (hfr2 ▸ hfr1 ▸ hfr)
    hrep2 hcntL (hq.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))) hval hvlf (s := s2)
  unfold btreeInsertLayoutProg
  dsimp only
  rw [validHistory_bind', hres1, validHistory_bind', hres2, clientState_bind, hres1,
    clientState_bind, hres2]
  exact ⟨⟨hvh1, hvh2, hvh3⟩, hwf3⟩

theorem framedTriple_btreeInsertLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice)
    (hq : q < 2 ^ r.fpBits) (hval : val < 2 ^ r.wValLane) :
    Memory.FramedTriple w s (btreeInsertLayoutProg ((r, q), val)) 2426 (r.ownedSet B)
      fun _ t =>
        r.MemRep B.nSlice (btreeInsert r.fpBits r.wValLane r.tMin sl q val) t.mem ∧
        r.NodeEntryFrame B (btreeInsert r.fpBits r.wValLane r.tMin sl q val).alloc
          s.mem t.mem ∧
        r.HdrEntryFrame B true s.mem t.mem ∧
        Memory.WellFormed w t := by
  obtain ⟨_, hmc, hrw, hrep', hnef, hhef, _⟩ :=
    btreeInsertLayoutProg_spec hv hrep hvalid halloc hq hval (s := s)
  obtain ⟨hvh, hwf'⟩ :=
    btreeInsertLayout_validHistory hv hwf hfr hrep hvalid halloc hq hval
  exact framedTriple_iff_realization.mpr ⟨hvh, hmc, hrw.modifies, hrep', hnef, hhef, hwf'⟩

theorem realizesBounded_btreeInsertLayout :
    RealizesBounded .exact btreeInsertLayoutProg
      (encode (α := (BTreeSliceRef × ℕ) × ℕ)) (encode (α := Unit))
      BTreeLayoutInsertPre (fun _ _ => 0) := by
  unfold btreeInsertLayoutProg
  realize [realizesBounded_ensureAndSplitRootLayout, realizesBounded_descendSplitLoopLayout,
    realizesBounded_finishLeafInsertLayout] cases ⟨⟨r, q⟩, val⟩
  all_goals
    obtain ⟨B, sl, mf, hv, hrep, hvalid, halloc, hq, hval⟩ := h
    rcases hv.hwEq with rfl
    try first
      | exact hv.fits_hMaxBTree
      | exact ⟨B, sl, mf, hv, hrep, hvalid, by omega⟩
  all_goals
    obtain ⟨_, hres1, _, _, hrep1, halloc1, ⟨T1, hrt1, hht1, hnf1, hv1⟩, _, _, _⟩ :=
      ensureAndSplitRootLayoutProg_spec hv hrep hvalid (by omega) (s := s)
    simp only [hres1] at *
    obtain ⟨_, hres2, _, _, hpre2, hrep2, ⟨isR, cntL, loL, hiL, hcntL, _, _, hhiL, hvlf⟩,
      _, _, _⟩ := descendSplitLoopLayoutProg_spec hv hrep1 (by omega) hrt1 hnf1 hht1
        (Nat.zero_le q) (by omega) (Nat.sub_lt (Nat.two_pow_pos _) one_pos) hv1
        (s := (Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r)) (fuel := hMaxBTree)
    first
    | exact hpre2
    | (rw [hres2]
       exact ⟨B, _, isR, cntL, loL, hiL, mf, hv, hrep2, hcntL, hq, hhiL, hval, hvlf⟩)

/-- Parameter-free `btreeInsert` (`d = ((((cp, base), sIdx), q), val)`), factored cleanly into
`whpBTreeSliceRefProg` and `btreeInsertLayoutProg`. -/
@[irreducible] def btreeInsertGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | ((((cp, base), sIdx), q), val) => do
    let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
    btreeInsertLayoutProg ((r, q), val)

private theorem btreeInsertGenProg_bkt_and_out {c U V w n_max base sIdx : ℕ}
    {m₁ m₂ : ℕ → ℕ} (hth : whpThreshold c ≤ n_max)
    (hhef : (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).HdrEntryFrame
      (whpBTreePoolBounds n_max) true m₁ m₂)
    (hout : ∀ a, a ∉ (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).ownedSet
      (whpBTreePoolBounds n_max) → m₂ a = m₁ a) :
    (∀ idx < 16 * numBucketsWhp n_max,
      idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
      idx ≠ 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3) →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w m₂ idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w m₁ idx) ∧
    (∀ a, (a < base + offBktMeta c U V w n_max ∨
        (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max) ∨
        base + offTrieChild0 c U V w n_max ≤ a) →
      m₂ a = m₁ a) := by
  refine ⟨fun idx hidx h1 h2 => ?_, fun a ha => hout a (whp_ownedSet_outside hth ha)⟩
  have h := hhef idx hidx h1 fun _ => by
    dsimp [whpBTreeSliceRef]
    omega
  dsimp only [BTreeSliceRef.rdHdr, whpBTreeSliceRef] at h
  rwa [wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth] at h

theorem btreeInsertGenProg_spec {c U V w n_max base sIdx insCount q val : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hv : ValidWhpSlice n_max insCount sl mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) (hval : val < 2 ^ valLaneBitsWhp n_max) :
    let prog := btreeInsertGenProg ((((mkWhpCoreParams c U V w n_max, base), sIdx), q), val)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl q val
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 2426 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BTreeSliceMemRep base c U V w n_max sIdx sl' s'.mem ∧
    ValidWhpSlice n_max (insCount + 1) sl' (Function.update mapFn q (some val)) ∧
    (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s'.mem) ∧
    (∀ idx < 16 * numBucketsWhp n_max,
      idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
      idx ≠ 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3) →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
    (∀ a, (a < base + offBktMeta c U V w n_max ∨
        (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max) ∨
        base + offTrieChild0 c U V w n_max ≤ a) →
      s'.mem a = s.mem a) := by
  have hth := henv.2.2.2.1
  obtain ⟨hr_val, hr_rep, hr_sl, hq', hend⟩ := whpBTreeSlice_gen_setup henv hsIdx hins hv hrep hq
  have halloc_old := (hv.alloc_and_height_lt hth hins).1
  have halloc : sl.alloc + hMaxBTree + 2 ≤ (whpBTreePoolBounds n_max).nSlice := by grind
  have hv' : val < 2 ^ (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).wValLane :=
    by rwa [whpBTreeSliceRef_wValLane hth]
  obtain ⟨hfr, hmc, _, hrep', hnef, hhef, hout⟩ :=
    btreeInsertLayoutProg_spec hr_val hr_rep hr_sl halloc hq' hv' (s := s)
  obtain ⟨hbm, hout'⟩ := btreeInsertGenProg_bkt_and_out hth hhef hout
  unfold btreeInsertGenProg
  dsimp only
  rw [whpBTreeSliceRefProg_eq_pure, pure_bind]
  refine ⟨hfr, hmc, fun ⟨hwf, hf⟩ => (btreeInsertLayout_validHistory hr_val hwf
    (hend.trans hf) hr_rep hr_sl halloc hq' hv').1, (whpBTreeSliceRef_memRep_iff hth).mpr ?_,
    (hv.insert_spec hth hins hq hval).2,
    fun _ hsIdx' hne _ hr₂ => whp_other_slice_memRep henv hsIdx' hne hrep'.1 hhef hnef hr₂,
    hbm, hout'⟩
  simpa only [whpBTreePoolBounds_nSlice, whpBTreeSliceRef_fpBits hth, whpBTreeSliceRef_wValLane hth,
    whpBTreeSliceRef_tMin hth] using hrep'

private theorem realizesBounded_btreeInsertGen :
    RealizesBounded .exact btreeInsertGenProg
      (encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ)) (encode (α := Unit))
      BTreeModGenPre (fun _ _ => 0) := by
  unfold btreeInsertGenProg
  realize [realizesBounded_whpBTreeSliceRef, realizesBounded_btreeInsertLayout]
    cases ⟨⟨⟨⟨cp, base⟩, sIdx⟩, q⟩, val⟩
  all_goals
    obtain ⟨h1, h2, h3⟩ := h.toLayoutInsert
    try rw [clientState_whpBTreeSliceRefProg, clientResult_whpBTreeSliceRefProg]
    first | exact h1 | exact h2 | exact h3

theorem realizes_btreeInsertGen :
    Realizes .exact btreeInsertGenProg
      (encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ)) (encode (α := Unit))
      BTreeModGenPre (fun _ _ => 0) :=
  realizesBounded_btreeInsertGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
