/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Pre
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.LocateHit
import CslibFrontier.Tactic.Realize

/-!
# Certified SWAR B+-Tree Lookup (`btreeLookupLayoutProg`, `btreeLookupGenProg`)

Layout-parameterized and static-`SuccinctWhp` `Memory.Prog` implementations, `O(1)`
specifications, `Memory.RWConfined`/`Memory.FramedTriple` frames, and `RealizesBounded .exact`
certificates for `btreeLookup`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupLayoutProg`:
  layout-parameterized `Memory.Prog` implementation of `btreeLookup`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupGenProg`:
  parameter-free `SuccinctWhp` `Memory.Prog` wrapper for `btreeLookup`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupLayoutProg_spec`,
  `framedTriple_btreeLookupLayout`, `realizesBounded_btreeLookupLayout`: layout-level exact
  refinement, `memoryCost ≤ 262`, confinement, and `RealizesBounded .exact`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupGenProg_spec`,
  `realizes_btreeLookupGen`: backward-compatible static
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

/-- Layout-parameterized `btreeLookup` (`d = (r, q)`), returning `(1, val)` on hit or `(0, 0)` on
miss. -/
@[irreducible] def btreeLookupLayoutProg : BTreeSliceRef × ℕ → Memory.Prog (ℕ × ℕ)
  | (r, q) => do
    let loc ← btreeLocateHitLayoutProg (r, q)
    let (hitFlag, rest) := loc
    let ((_, rank), nd) := rest
    let z0 ← pure 0
    if hitFlag = z0 then
      pure (z0, z0)
    else do
      let v_r ← laneGetGenProg ((r.wValLane, nd.valsWord), rank)
      let z1 ← pure 1
      pure (z1, v_r)

theorem btreeLookupLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let prog := btreeLookupLayoutProg (r, q)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match mf q with | some v => (1, v) | none => (0, 0)) ∧
    memoryCost prog s ≤ 262 ∧
    Memory.RWConfined (r.ownedSet B) ∅ s prog := by
  obtain ⟨hst, hmc, hrw, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
  rcases hres with ⟨hres0, hmap0, _, _⟩ |
      ⟨leafIdx, rank, hres1, _, _, _, _, _, _, _, hmap1, _, _⟩
  · have hrw' : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLookupLayoutProg (r, q)) := by
      unfold btreeLookupLayoutProg
      refine Memory.RWConfined.bind_same hrw ?_
      rw [hst, hres0]
      exact Memory.RWConfined.pure _
    refine ⟨hrw'.clientState_eq_of_empty (w := 0), ?_, ?_, hrw'⟩
    · simp only [btreeLookupLayoutProg, clientResult_bind, hst, hres0, hmap0, pure_bind,
        ↓reduceIte, StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    · unfold btreeLookupLayoutProg
      rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres0]
      simpa [memoryCost_pure] using hmc
  · have hrw' : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLookupLayoutProg (r, q)) := by
      unfold btreeLookupLayoutProg
      refine Memory.RWConfined.bind_same hrw ?_
      rw [hst, hres1]
      simp only [pure_bind, Nat.one_ne_zero, ↓reduceIte]
      exact Memory.RWConfined.bind_same (rwConfined_laneGetGenProg _ _ _ _)
        (Memory.RWConfined.pure _)
    refine ⟨hrw'.clientState_eq_of_empty (w := 0), ?_, ?_, hrw'⟩
    · simp [btreeLookupLayoutProg, clientResult_bind, hst, hres1, hmap1, laneGetGenProg_eq_pure,
        StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    · unfold btreeLookupLayoutProg
      rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres1]
      simpa [laneGetGenProg_eq_pure, memoryCost_pure] using hmc

theorem framedTriple_btreeLookupLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    Memory.FramedTriple w s (btreeLookupLayoutProg (r, q)) 262 ∅
      fun res t => res = (match mf q with | some v => (1, v) | none => (0, 0)) ∧ t = s := by
  obtain ⟨hst, hres, hmc, hrw⟩ := btreeLookupLayoutProg_spec hv hrep hvalid hq
  exact Memory.FramedTriple.of_readOnly
    (Memory.rwConfined_readOnly_validHistory hrw (hv.ownedSet_lt_frontier hfr)) hst hres hmc

theorem realizesBounded_btreeLookupLayout :
    RealizesBounded .exact btreeLookupLayoutProg
      (encode (α := BTreeSliceRef × ℕ)) (encode (α := ℕ × ℕ))
      BTreeLayoutQueryPre (fun _ _ => 0) := by
  unfold btreeLookupLayoutProg
  realize [realizesBounded_btreeLocateHitLayout, realizesBounded_laneGetGen] cases ⟨r, q⟩
  all_goals
    obtain ⟨B, sl, mf, hv, hrep, hvalid, hq⟩ := h
    rcases hv.hwEq with rfl
    try first
      | exact hv.one_lt_pow_w
      | exact hv.wValLane_lt
  obtain ⟨_, _, _, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
  rcases hres with ⟨hres0, _⟩ | ⟨leafIdx, rank, hres1, _, hrc, hcnt_le, _⟩
  · simp_all
  · simp only [hres1] at *
    exact (hv.mul_val_lt (by omega)).trans Nat.lt_two_pow_self

/-- Parameter-free `btreeLookup` (`d = (((cp, base), sIdx), q)`), returning `(1, val)` on hit or
`(0, 0)` on miss. -/
@[irreducible] def btreeLookupGenProg :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | (((cp, base), sIdx), q) => do
    let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
    btreeLookupLayoutProg (r, q)

theorem btreeLookupGenProg_spec {c U V w n_max base sIdx insCount q : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hv : ValidWhpSlice n_max insCount sl mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) :
    let prog := btreeLookupGenProg (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match mapFn q with | some v => (1, v) | none => (0, 0)) ∧
    memoryCost prog s ≤ 262 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨hr_val, hr_rep, hval', hq', hend⟩ := whpBTreeSlice_gen_setup henv hsIdx hins hv hrep hq
  obtain ⟨hst, hres, hmc, hrw⟩ := btreeLookupLayoutProg_spec hr_val hr_rep hval' hq' (s := s)
  unfold btreeLookupGenProg
  dsimp only
  rw [whpBTreeSliceRefProg_eq_pure, pure_bind]
  exact ⟨hst, hres, hmc, fun ⟨_, hf⟩ =>
    Memory.rwConfined_readOnly_validHistory hrw (hr_val.ownedSet_lt_frontier (hend.trans hf))⟩

private theorem realizesBounded_btreeLookupGen :
    RealizesBounded .exact btreeLookupGenProg
      (encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (encode (α := ℕ × ℕ))
      BTreeQueryGenPre
      (fun _ _ => 0) := by
  unfold btreeLookupGenProg
  realize [realizesBounded_whpBTreeSliceRef, realizesBounded_btreeLookupLayout]
    cases ⟨⟨⟨cp, base⟩, sIdx⟩, q⟩
  all_goals
    obtain ⟨h1, h2, h3⟩ := h.toLayout
    try rw [clientState_whpBTreeSliceRefProg, clientResult_whpBTreeSliceRefProg]
    first | exact h1 | exact h2 | exact h3

theorem realizes_btreeLookupGen :
    Realizes .exact btreeLookupGenProg
      (encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (encode (α := ℕ × ℕ))
      BTreeQueryGenPre
      (fun _ _ => 0) :=
  realizesBounded_btreeLookupGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
