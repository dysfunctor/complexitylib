/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Pop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Level-1 Root Storage Forest: Region Frames, Clearing, and Initialization

Intermediate Word-RAM realization step extending
`CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base`
([LiLiangYuZhou2024];
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)):

* Bitstream region-frame preservation lemmas (`slice_write_frame`, `hdr_write_frame`,
  `pool_write_frame`) for per-root B+-tree, header, and shared pool writes.
* `RootStorage.rootClearOneGenProg` (`cost ≤ (36 * fe.slabSize + 12) * card + 14`, amortized
  `209 * card + 14` against `rootForestPot`): clears one root `u₁` by resetting its B+-tree,
  zeroing `insCount`, and popping its active values from `RootPool`.
* `RootStorage.rootInitAllGenProg` (`cost ≤ 20 * fe.numRoots + 8`): initializes the entire level-1
  forest to empty `StorageTable`s with `rootForestPot = 0`.

## Main definitions

* `RootStorage.RootClearOnePre`, `RootStorage.rootClearOneGenProg`: parameter-free (`¬ReadsWidth`)
  single-root clearing program and admissibility domain.
* `RootStorage.RootInitAllPre`, `RootStorage.rootInitAllGenProg`: parameter-free (`¬ReadsWidth`)
  full-forest initialization program and admissibility domain.

## Main results

* `RootStorage.slice_write_frame`, `RootStorage.hdr_write_frame`,
  `RootStorage.pool_write_frame`: region-frame preservation lemmas across disjoint bitstream writes.
* `RootStorage.rootClearOneGenProg_framedTriple`, `RootStorage.realizes_rootClearOneGen`:
  amortized `Memory.FramedTriple` and `Realizes .exact` certificates for `rootClearOneGenProg`.
* `RootStorage.rootInitAllGenProg_framedTriple`, `RootStorage.realizes_rootInitAllGen`:
  `O(N_1)` `Memory.FramedTriple` and `Realizes .exact` certificates for `rootInitAllGenProg`.

## Implementation notes

* Exports `RootStorage.writeRootHdrGenProg`, `RootStorage.readRootHdrGenProg`,
  `RootStorage.WriteRootHdrPre`, `RootStorage.ReadRootHdrPre`,
  `RootStorage.realizes_writeRootHdrGen`, `RootStorage.realizes_readRootHdrGen`,
  `RootStorage.writeRootHdr_framedTriple`, `RootStorage.readRootHdr_framedTriple`,
  `RootStorage.rootPoolPtrBounds_of_valid`, and `RootStorage.witnessRegime3` for reuse across
  sibling `RootStorage` modules.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Finset

/-! ## Section 1: Region-Frame Preservation Lemmas -/

/-- Disjoint writes inside root slice `u₁` preserve headers, keys, quotients, `rootMapOf`,
other slices, `RootPoolRep`, and `rootPoolPot`. -/
theorem slice_write_frame {w V u₁ : ℕ} {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hew : w = fe.w) (hu : u₁ < fe.numRoots)
    (heq : ∀ off width,
      (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ + oneSliceBits fe ≤ off) →
      readBitsAt fe.streamBase off width w mem' = readBitsAt fe.streamBase off width w mem) :
    rootCountsOf fe mem' = rootCountsOf fe mem ∧
    (∀ u < fe.numRoots,
      readRootCount fe mem' u = readRootCount fe mem u ∧
      readRootInsCount fe mem' u = readRootInsCount fe mem u) ∧
    (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe mem' u i = readRootKey fe mem u i ∧
      readRootQuot fe mem' u i = readRootQuot fe mem u i) ∧
    (∀ u < fe.numRoots, rootMapOf fe mem' u = rootMapOf fe mem u) ∧
    (∀ u < fe.numRoots, u ≠ u₁ →
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem' =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem) ∧
    (∀ vals, RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem) vals mem →
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem') vals mem') ∧
    rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem') mem' =
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem) mem := by
  subst hew
  have hpre : ∀ off width, off + width ≤ rootSlicesOff fe →
      readBitsAt fe.streamBase off width fe.w mem' = readBitsAt fe.streamBase off width fe.w mem :=
    fun off width hhi => heq off width (Or.inl (by wram_omega [hhi]))
  have hpost : ∀ off width, rootKeyArrOff fe ≤ off →
      readBitsAt fe.streamBase off width fe.w mem' = readBitsAt fe.streamBase off width fe.w mem :=
    fun off width hlo => heq off width (Or.inr (by stride_omega [hlo]))
  have hcnt : rootCountsOf fe mem' = rootCountsOf fe mem :=
    rootCountsOf_congr fun off width _ hhi => hpre off width hhi
  have hhdr : ∀ u < fe.numRoots,
      readRootCount fe mem' u = readRootCount fe mem u ∧
      readRootInsCount fe mem' u = readRootInsCount fe mem u := fun u hu' =>
    have _ : 2 * u + 1 < 2 * fe.numRoots := by omega
    ⟨hpre (rootCountOff fe u) fe.ptrBits (by stride_omega),
      hpre (rootInsCountOff fe u) fe.ptrBits (by stride_omega)⟩
  have hkq : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe mem' u i = readRootKey fe mem u i ∧
      readRootQuot fe mem' u i = readRootQuot fe mem u i := fun u _ i _ =>
    ⟨hpost (rootKeySlotOff fe u i) fe.fpBits (by wram_omega),
      hpost (rootQuotSlotOff fe u i) fe.quot1Bits (by wram_omega)⟩
  refine ⟨hcnt, hhdr, hkq, fun u hu' => ?_, fun u _ hne => ?_,
    fun vals hp => hcnt ▸ hp.congr
      (fun _ _ => hpost _ _ (by
        dsimp only [readDirField, rootPoolEnv]
        wram_omega))
      (fun _ _ => hpost _ _ (by
        dsimp only [rootPoolEnv]
        wram_omega)),
    by
      rw [hcnt]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [readDirField, rootPoolEnv]
      rw [hpost _ _ (by wram_omega)]⟩
  · dsimp only [rootMapOf]
    rw [(hhdr u hu').1]
    exact rootMapPrefix_congr fun i _ => hpost (rootKeySlotOff fe u i) fe.fpBits (by wram_omega)
  · refine extractBTreeSlice_congr fun off width hlo hhi => heq off width ?_
    rw [btreeSliceBits_rootSliceEnv] at hhi
    dsimp only [rootSliceEnv] at hlo hhi
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (by stride_omega)
    · exact Or.inr (by stride_omega)

/-- Disjoint writes inside the forest header preserve all B+-tree slices, keys, quotients,
`RootPoolRep`, and `rootPoolPot`. -/
theorem hdr_write_frame {w V : ℕ} {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hew : w = fe.w)
    (heq : ∀ off width, rootSlicesOff fe ≤ off →
      readBitsAt fe.streamBase off width w mem' = readBitsAt fe.streamBase off width w mem) :
    (∀ u < fe.numRoots,
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem' =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem) ∧
    (∀ u < fe.numRoots, ∀ i,
      readRootKey fe mem' u i = readRootKey fe mem u i ∧
      readRootQuot fe mem' u i = readRootQuot fe mem u i) ∧
    (∀ counts vals, RootPoolRep V (rootPoolEnv fe) counts vals mem →
      RootPoolRep V (rootPoolEnv fe) counts vals mem') ∧
    (∀ counts, rootPoolPot (rootPoolEnv fe) counts mem' =
      rootPoolPot (rootPoolEnv fe) counts mem) := by
  subst hew
  refine ⟨fun u _ => extractBTreeSlice_congr fun off width hlo _ =>
      heq off width (by
        dsimp only [rootSliceEnv] at hlo
        wram_omega [hlo]),
    fun u _ i =>
      ⟨heq _ _ (by wram_omega), heq _ _ (by wram_omega)⟩,
    fun _ _ hp => hp.congr
      (fun _ _ => heq _ _ (by
        dsimp only [readDirField, rootPoolEnv]
        wram_omega))
      (fun _ _ => heq _ _ (by
        dsimp only [rootPoolEnv]
        wram_omega)),
    fun _ => Finset.sum_congr rfl fun u _ => by
      dsimp only [readDirField, rootPoolEnv]
      rw [heq _ _ (by wram_omega)]⟩

/-- Disjoint writes inside the `RootPool` region preserve `rootCountsOf`, headers, all B+-tree
slices, keys, and quotients. -/
theorem pool_write_frame {w : ℕ} {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hew : w = fe.w)
    (heq : ∀ off width, off + width ≤ rootPoolOff fe →
      readBitsAt fe.streamBase off width w mem' = readBitsAt fe.streamBase off width w mem) :
    rootCountsOf fe mem' = rootCountsOf fe mem ∧
    (∀ u < fe.numRoots,
      readRootCount fe mem' u = readRootCount fe mem u ∧
      readRootInsCount fe mem' u = readRootInsCount fe mem u) ∧
    (∀ u < fe.numRoots,
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem' =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem) ∧
    (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe mem' u i = readRootKey fe mem u i ∧
      readRootQuot fe mem' u i = readRootQuot fe mem u i) := by
  subst hew
  refine ⟨rootCountsOf_congr fun off width _ hhi => heq off width (by wram_omega [hhi]),
    fun u hu =>
      have _ : 2 * u + 1 < 2 * fe.numRoots := by omega
      ⟨heq _ _ (by stride_omega), heq _ _ (by stride_omega)⟩,
    fun u hu => by
      refine extractBTreeSlice_congr fun off width _ hhi => ?_
      rw [btreeSliceBits_rootSliceEnv] at hhi
      dsimp only [rootSliceEnv] at hhi
      exact heq off width (by stride_omega [hhi]),
    fun u hu i hi =>
      have hlt : u * fe.tableCap1 + i < fe.numRoots * fe.tableCap1 := by stride_omega
      ⟨heq _ _ (by stride_omega), heq _ _ (by
        wram_omega [Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.quot1Bits) hlt])⟩⟩

/-! ## Section 2: Word-Bounds and Header Primitives -/

/-- Extract `RootPoolPtrBounds (rootPoolEnv fe)` from `RootForestEnvValid`. -/
theorem rootPoolPtrBounds_of_valid {w totalBits V : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) :
    RootPoolPtrBounds (rootPoolEnv fe) := by
  have htc : fe.tableCap1 + 1 < 2 ^ fe.ptrBits := by
    have := hv.two_tableCap1_add_two_lt_pow
    omega
  have hpc : fe.poolCap + 1 < 2 ^ fe.ptrBits := by
    have := hv.poolCap_add_two_lt_pow
    omega
  refine ⟨(Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans htc.le,
    (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans hpc.le, ?_⟩
  dsimp only [tailDirCap, rootPoolEnv]
  exact hv.tailDirCap_lt_pow.le

/-- Write header field `hidx` (`count` at `2 * u₁`, `insCount` at `2 * u₁ + 1`) inside `fe`. -/
def writeRootHdrGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (fe, (hidx, v)) =>
    writeBitsAtGenProg (⟨fe.streamBase, fe.forestBitOff + hidx * fe.ptrBits, fe.ptrBits, fe.w⟩, v)

/-- Read header field `hidx` (`count` at `2 * u₁`, `insCount` at `2 * u₁ + 1`) inside `fe`. -/
def readRootHdrGenProg : RootForestEnv × ℕ → Memory.Prog ℕ
  | (fe, hidx) =>
    readBitsAtGenProg ⟨fe.streamBase, fe.forestBitOff + hidx * fe.ptrBits, fe.ptrBits, fe.w⟩

/-- Admissibility domain for `writeRootHdrGenProg`. -/
@[expose] def WriteRootHdrPre (w : ℕ) : RootForestEnv × (ℕ × ℕ) → Memory.State → Prop
  | (fe, (hidx, v)), s =>
    ∃ totalBits V,
      RootForestEnvValid w totalBits V fe s ∧ hidx < 2 * fe.numRoots ∧ v < 2 ^ fe.ptrBits

/-- Admissibility domain for `readRootHdrGenProg`. -/
@[expose] def ReadRootHdrPre (w : ℕ) : RootForestEnv × ℕ → Memory.State → Prop
  | (fe, hidx), s =>
    ∃ totalBits V, RootForestEnvValid w totalBits V fe s ∧ hidx < 2 * fe.numRoots

private theorem rootHdrOff_lt_totalBits {w totalBits V hidx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hhidx : hidx < 2 * fe.numRoots) :
    fe.forestBitOff + hidx * fe.ptrBits + fe.ptrBits ≤ rootSlicesOff fe ∧
    fe.forestBitOff + hidx * fe.ptrBits + fe.ptrBits < totalBits :=
  have htot := hv.forestEnd_lt_totalBits
  ⟨by stride_omega, by stride_omega [htot]⟩

private theorem rootHdr_bitAccess_facts {w totalBits V hidx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hhidx : hidx < 2 * fe.numRoots) :
    BitAccessPre fe.w ⟨fe.streamBase, fe.forestBitOff + hidx * fe.ptrBits, fe.ptrBits, fe.w⟩ s ∧
    fe.forestBitOff + hidx * fe.ptrBits < 2 ^ fe.w ∧
    hidx * fe.ptrBits < 2 ^ fe.w := by
  have hlt := (rootHdrOff_lt_totalBits hv hhidx).2
  rcases hv.w_eq with rfl
  have hslot_w : fe.forestBitOff + hidx * fe.ptrBits < 2 ^ fe.w :=
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt).trans_le hv.totalBits_le_pow
  have hw_pos : 0 < fe.w := Nat.lt_of_lt_of_le (by decide) hv.w_ge
  exact ⟨⟨totalBits, rfl, hw_pos, hv.ptrBits_le,
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt, hv.frontier_le⟩, hslot_w, by stride_omega⟩

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `writeRootHdrGenProg`. -/
theorem realizes_writeRootHdrGen :
    Realizes .exact writeRootHdrGenProg encode encode WriteRootHdrPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨fe, ⟨hidx, v⟩⟩
    obtain ⟨totalBits, V, hv, hhidx, hv_lt⟩ := h
    have har := rootForestEnvValid_arith hv
    have hsub := rootForest_subterms_lt_pow hv
    have hf := rootHdr_bitAccess_facts hv hhidx
    rcases hv.w_eq with rfl
    dsimp only [Fits] at *
    first | exact hf.1 | omega

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `readRootHdrGenProg`. -/
theorem realizes_readRootHdrGen :
    Realizes .exact readRootHdrGenProg encode encode ReadRootHdrPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨fe, hidx⟩
    obtain ⟨totalBits, V, hv, hhidx⟩ := h
    have har := rootForestEnvValid_arith hv
    have hsub := rootForest_subterms_lt_pow hv
    have hf := rootHdr_bitAccess_facts hv hhidx
    rcases hv.w_eq with rfl
    dsimp only [Fits] at *
    first | exact hf.1 | omega

/-- `Memory.FramedTriple` specification (`cost ≤ 4`) for `writeRootHdrGenProg`. -/
theorem writeRootHdr_framedTriple {w totalBits V hidx v : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hhidx : hidx < 2 * fe.numRoots) (hv_lt : v < 2 ^ fe.ptrBits) :
    Memory.FramedTriple w s (writeRootHdrGenProg (fe, (hidx, v))) 4
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      readBitsAt fe.streamBase (fe.forestBitOff + hidx * fe.ptrBits) fe.ptrBits w t.mem = v ∧
      (∀ j < 2 * fe.numRoots, j ≠ hidx →
        readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w t.mem =
          readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w s.mem) ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ rootSlicesOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hv.w_ge
  have hlt := rootHdrOff_lt_totalBits hv hhidx
  rcases hv.w_eq with rfl
  refine (writeBitsAtGenProg_framedTriple rfl hv.ptrBits_le
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt.2) hwf hv.frontier_le).mono le_rfl
    fun _ t ht => ?_
  subst ht
  dsimp only
  refine ⟨hwf.writeBitsAt hv.ptrBits_le v, rfl, readBitsAt_writeBitsAt_self _ _ _ _ _ hv_lt,
    fun j _ hne => readBitsAt_writeBitsAt_of_disjoint hw_pos (by stride_omega) _ _,
    fun off width hdisj =>
      readBitsAt_writeBitsAt_of_disjoint hw_pos (by wram_omega [hlt.1, hdisj]) _ _⟩

/-- Read-only `Memory.FramedTriple` specification (`cost ≤ 2`) for `readRootHdrGenProg`. -/
theorem readRootHdr_framedTriple {w totalBits V hidx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hhidx : hidx < 2 * fe.numRoots) :
    Memory.FramedTriple w s (readRootHdrGenProg (fe, hidx)) 2 ∅ fun r t =>
      r = readBitsAt fe.streamBase (fe.forestBitOff + hidx * fe.ptrBits) fe.ptrBits w s.mem ∧
      t = s := by
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hv.w_ge
  have hlt := (rootHdrOff_lt_totalBits hv hhidx).2
  rcases hv.w_eq with rfl
  exact readBitsAtGenProg_framedTriple rfl hw_pos
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt) hv.frontier_le

/-! ## Section 3: Single-Root Clearing (`rootClearOneGenProg`) -/

private def rootPopOneStepGenProg : (RootForestEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((fe, u₁), rem) => do
    let pe ← mkRootPoolEnvGenProg fe
    let _ ← poolPopBackGenProg (pe, (u₁, rem))
    writeRootHdrGenProg (fe, (2 * u₁, rem - 1))
    pure (rem - 1)

private def RootPopOneStepPre (w : ℕ) : (RootForestEnv × ℕ) × ℕ → Memory.State → Prop
  | ((fe, u₁), rem), s =>
    ∃ totalBits V vals,
      RootForestEnvValid w totalBits V fe s ∧
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem ∧
      u₁ < fe.numRoots ∧
      1 ≤ rem ∧
      rem = readRootCount fe s.mem u₁

private theorem realizes_rootPopOneStepGen :
    Realizes .exact rootPopOneStepGenProg encode encode RootPopOneStepPre (fun _ _ => 0) := by
  realize [realizes_mkRootPoolEnvGen, realizes_poolPopBackGen, realizes_writeRootHdrGen]
  all_goals
    rcases d with ⟨⟨fe, u₁⟩, rem⟩
    obtain ⟨totalBits, V, vals, hv, hpool, hu, hrem1, hrem_eq⟩ := h
    have har := rootForestEnvValid_arith hv
    have hsub := rootForest_subterms_lt_pow hv
    have hv_pe := hv.pool
    have hptr := rootPoolPtrBounds_of_valid hv
    have hc_tc : rem ≤ fe.tableCap1 := by
      have hr := (hpool.root_bounds u₁ hu).1
      rw [hrem_eq]
      simpa only [rootCountsOf, ite_eq_left hu, rootPoolEnv] using hr
    have hcnt_u : rem = rootCountsOf fe s.mem u₁ := by
      dsimp only [rootCountsOf]
      rw [ite_eq_left hu, hrem_eq]
    obtain ⟨_, s1, _, hppb_st, _, _, _, hfr1, _, _, _, _⟩ :=
      (poolPopBack_framedTriple hv_pe hmem hv.frontier_le hptr hpool hu hcnt_u hrem1).exists_eq
    rcases hv.w_eq with rfl
    have htc_p : fe.tableCap1 + 1 < 2 ^ fe.ptrBits := by
      have := hv.two_tableCap1_add_two_lt_pow
      omega
    have hrem_w : rem < 2 ^ fe.w :=
      (hc_tc.trans_lt (Nat.lt_of_succ_lt htc_p)).trans_le
        (Nat.pow_le_pow_right Nat.two_pos hv.ptrBits_le)
    have htc_w : fe.tableCap1 < 2 ^ fe.w :=
      (Nat.lt_of_succ_lt htc_p).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.ptrBits_le)
    dsimp only [MkRootPoolEnvPre, PoolPopBackPre, WriteRootHdrPre, Fits] at *
    try rw [clientState_mkRootPoolEnvGenProg] at *
    try rw [clientResult_mkRootPoolEnvGenProg] at *
    first
    | exact ⟨totalBits, V, hv⟩
    | exact ⟨totalBits, V, rootCountsOf fe s.mem, vals, hv_pe, hv.frontier_le, hptr,
        hpool, hu, hcnt_u, hrem1⟩
    | exact ⟨totalBits, V, hppb_st ▸ hv.of_frontier hfr1.ge, by omega, by omega⟩
    | omega

private theorem rootPopOneStep_framedTriple {w totalBits V u₁ k : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s)
    (hpool : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem)
    (hu : u₁ < fe.numRoots) (hrc : readRootCount fe s.mem u₁ = k + 1) :
    let prog := rootPopOneStepGenProg ((fe, u₁), k + 1)
    Memory.FramedTriple w s prog (36 * fe.slabSize + 12)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = k ∧
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      memoryCost prog s + 46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe t.mem) t.mem ≤
        46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem + 96 ∧
      readRootCount fe t.mem u₁ = k ∧
      (∀ u < fe.numRoots, u ≠ u₁ → readRootCount fe t.mem u = readRootCount fe s.mem u) ∧
      (∀ u < fe.numRoots, readRootInsCount fe t.mem u = readRootInsCount fe s.mem u) ∧
      (∀ u < fe.numRoots,
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem =
          extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem) ∧
      (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
        readRootKey fe t.mem u i = readRootKey fe s.mem u i ∧
        readRootQuot fe t.mem u i = readRootQuot fe s.mem u i) ∧
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe t.mem) vals t.mem ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  intro prog
  obtain ⟨_, sA, _, hpop_st, hpop_eq, _, _, hfrA, hwfA, hpotA, hpoolA, hdisA⟩ :=
    (poolPopBack_framedTriple hv.pool hwf hv.frontier_le (rootPoolPtrBounds_of_valid hv) hpool hu
      (count_b := k + 1) (by simp only [rootCountsOf, ite_eq_left hu, hrc]) (by omega)).exists_eq
  have hfr_P := pool_write_frame hv.w_eq fun off width hhi => hdisA off width (Or.inl hhi)
  have hk_p : k < 2 ^ fe.ptrBits := by
    have h1 := (hpool.root_bounds u₁ hu).1
    have h2 := hv.two_tableCap1_add_two_lt_pow
    simp only [rootCountsOf, ite_eq_left hu, hrc, rootPoolEnv] at h1
    omega
  obtain ⟨_, sB, hwh_res, hwh_st, hwh_eq, _, hwfB, hfrB, hrcB, hothB, hdisB⟩ :=
    (writeRootHdr_framedTriple (hv.of_frontier hfrA.ge) hwfA (by omega : 2 * u₁ < 2 * fe.numRoots)
      hk_p).exists_eq
  have hfr_H := hdr_write_frame (V := V) hv.w_eq fun off width hlo => hdisB off width (Or.inr hlo)
  have hrcB' : readRootCount fe sB.mem u₁ = k := by
    rw [readRootCount, rootCountOff, ← hv.w_eq]
    exact hrcB
  have hrcB_oth : ∀ u < fe.numRoots, u ≠ u₁ →
      readRootCount fe sB.mem u = readRootCount fe s.mem u :=
    fun u hu' hne => (hv.w_eq ▸ hothB (2 * u) (by omega) (by omega)).trans (hfr_P.2.1 u hu').1
  have hcntB : rootCountsOf fe sB.mem = Function.update (rootCountsOf fe s.mem) u₁ k := by
    funext u
    rcases eq_or_ne u u₁ with rfl | hne
    · simp only [rootCountsOf, ite_eq_left hu, Function.update_self, hrcB']
    · simp only [Function.update_of_ne hne, rootCountsOf]
      split_ifs with hu'
      · exact hrcB_oth u hu' hne
      · rfl
  refine (?_ : Memory.FramedTriple w s prog (36 * fe.slabSize + 12)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w))
      fun r t => r = k ∧ t = sB).mono le_rfl fun r t ⟨hr, ht⟩ => ?_
  · rw [show prog = rootPopOneStepGenProg ((fe, u₁), k + 1) from rfl, rootPopOneStepGenProg,
      mkRootPoolEnvGenProg_eq, pure_bind, Nat.add_sub_cancel]
    refine (hpop_eq.seq (c₂ := 4) Set.Subset.rfl ?_).mono (by
      dsimp only [rootPoolEnv]
      omega) fun _ _ h => h
    rw [hpop_st]
    refine (hwh_eq.seq (c₂ := 0) Set.Subset.rfl ?_).mono le_rfl fun _ _ h => h
    rw [hwh_st]
    framed_triple
  · subst r t
    refine ⟨rfl, hwfB, hfrB.trans hfrA, ?_, hrcB', hrcB_oth,
      fun u hu' => (hv.w_eq ▸ hothB (2 * u + 1) (by omega) (by omega)).trans (hfr_P.2.1 u hu').2,
      fun u hu' => (hfr_H.1 u hu').trans (hfr_P.2.2.1 u hu'),
      fun u hu' i hi' => ⟨(hfr_H.2.1 u hu' i).1.trans (hfr_P.2.2.2 u hu' i hi').1,
        (hfr_H.2.1 u hu' i).2.trans (hfr_P.2.2.2 u hu' i hi').2⟩,
      hcntB ▸ hfr_H.2.2.1 _ _ hpoolA, fun off width hdisj => ?_⟩
    · have hc_step : memoryCost prog s =
          memoryCost (poolPopBackGenProg (rootPoolEnv fe, u₁, k + 1)) s + 4 := by
        prog_cost [prog, rootPopOneStepGenProg, mkRootPoolEnvGenProg_eq, hpop_st,
          writeRootHdrGenProg, memoryCost_writeBitsAtGenProg]
      rw [hc_step, hcntB, hfr_H.2.2.2 _]
      rw [Nat.add_sub_cancel] at hpotA
      omega
    · rw [hdisB off width (hdisj.elim (fun _ => Or.inl (by omega))
        (fun _ => Or.inr (by wram_omega)))]
      refine hdisA off width ?_
      dsimp only [rootPoolEnv, poolValBits]
      exact hdisj.elim (fun _ => Or.inl (by wram_omega)) (fun _ => Or.inr (by wram_omega))

private def rootPopAllLoopProg : ((RootForestEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((ctx, rem₀), fuel) => iterate rootPopOneStepGenProg ctx fuel rem₀

private theorem realizes_rootPopAllLoop :
    Realizes .exact rootPopAllLoopProg encode encode
      (fun w ((ctx, rem₀), fuel) s =>
        iterationSafe rootPopOneStepGenProg RootPopOneStepPre w ctx fuel rem₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ encode encode realizes_rootPopOneStepGen fun ⟨⟨fe, u₁⟩, rem⟩ s => by
    prog_cost [rootPopOneStepGenProg, mkRootPoolEnvGenProg_eq, writeRootHdrGenProg,
      memoryCost_writeBitsAtGenProg]

private theorem rootPopAllLoop_framedTriple {w totalBits V u₁ : ℕ} {fe : RootForestEnv}
    (hu : u₁ < fe.numRoots) :
    ∀ (rem : ℕ) {vals : ℕ → ℕ → ℕ} {s : Memory.State},
      RootForestEnvValid w totalBits V fe s →
      Memory.WellFormed w s →
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem →
      readRootCount fe s.mem u₁ = rem →
      let prog := rootPopAllLoopProg (((fe, u₁), rem), rem)
      iterationSafe rootPopOneStepGenProg RootPopOneStepPre w (fe, u₁) rem rem s ∧
      Memory.FramedTriple w s prog ((36 * fe.slabSize + 12) * rem)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun _ t =>
        Memory.WellFormed w t ∧
        t.frontier = s.frontier ∧
        memoryCost prog s + 46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe t.mem) t.mem ≤
          46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem + 96 * rem ∧
        readRootCount fe t.mem u₁ = 0 ∧
        (∀ u < fe.numRoots, u ≠ u₁ → readRootCount fe t.mem u = readRootCount fe s.mem u) ∧
        (∀ u < fe.numRoots, readRootInsCount fe t.mem u = readRootInsCount fe s.mem u) ∧
        (∀ u < fe.numRoots,
          extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem =
            extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem) ∧
        (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
          readRootKey fe t.mem u i = readRootKey fe s.mem u i ∧
          readRootQuot fe t.mem u i = readRootQuot fe s.mem u i) ∧
        RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe t.mem) vals t.mem ∧
        (∀ off width,
          (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
          readBitsAt fe.streamBase off width w t.mem =
            readBitsAt fe.streamBase off width w s.mem)
  | 0, _, s, _, hwf, hpool, hrc0 => by
    dsimp only [rootPopAllLoopProg, iterate, iterationSafe]
    refine ⟨trivial, ?_⟩
    framed_triple
    exact ⟨hwf, rfl, by simp only [memoryCost_pure, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
      le_refl], hrc0, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ _ => ⟨rfl, rfl⟩, hpool, fun _ _ _ => rfl⟩
  | k + 1, vals, s, hv, hwf, hpool, hrc_eq => by
    obtain ⟨r1, s1, hr1, hst1, heq1, _, hr1_eq, hwf1, hfr1, hpot1, hrc1, hrc1_o, hri1, hsl1, hkq1,
      hpool1, hdis1⟩ := (rootPopOneStep_framedTriple hv hwf hpool hu hrc_eq).exists_eq
    have hr1_k : (Memory.spec 0).clientResult s (rootPopOneStepGenProg ((fe, u₁), k + 1)) = k :=
      hr1.trans hr1_eq
    obtain ⟨hsafe_k, hft_k⟩ := rootPopAllLoop_framedTriple hu k (hv.of_frontier hfr1.ge) hwf1 hpool1
      hrc1
    obtain ⟨_, s2, _, _, heq2, _, hwf2, hfr2, hpot2, hrc2, hrc2_o, hri2, hsl2, hkq2,
      hpool2, hdis2⟩ := hft_k.exists_eq
    refine ⟨⟨⟨totalBits, V, vals, hv, hpool, hu, by omega, hrc_eq.symm⟩, ?_⟩, ?_⟩
    · rw [hr1_k, hst1]
      exact hsafe_k
    refine ((heq1.seq (Q := fun _ t => t = s2) Set.Subset.rfl ?_).mono
      (by rw [Nat.mul_succ, Nat.add_comm]) fun _ _ h => h).mono le_rfl fun _ t ht => ?_
    · rw [hr1_k, hst1]
      exact heq2.mono le_rfl fun _ _ h => h.2
    · subst ht
      refine ⟨hwf2, hfr2.trans hfr1, ?_, hrc2,
        fun u hu' hne => (hrc2_o u hu' hne).trans (hrc1_o u hu' hne),
        fun u hu' => (hri2 u hu').trans (hri1 u hu'),
        fun u hu' => (hsl2 u hu').trans (hsl1 u hu'),
        fun u hu' i hi' => ⟨(hkq2 u hu' i hi').1.trans (hkq1 u hu' i hi').1,
          (hkq2 u hu' i hi').2.trans (hkq1 u hu' i hi').2⟩,
        hpool2, fun off width hdisj => (hdis2 off width hdisj).trans (hdis1 off width hdisj)⟩
      rw [show rootPopAllLoopProg (((fe, u₁), k + 1), k + 1) =
        rootPopOneStepGenProg ((fe, u₁), k + 1) >>= fun rem =>
          rootPopAllLoopProg (((fe, u₁), rem), k) from rfl, memoryCost_bind', hr1_k, hst1]
      omega

/-- Clear all entries of root `u₁` (`O(count + 1)` amortized), resetting its B+-tree,
setting `insCount := 0`, and popping its `count` values from `RootPool`. -/
def rootClearOneGenProg : RootForestEnv × ℕ → Memory.Prog Unit
  | (fe, u₁) => do
    let se ← mkRootSliceEnvGenProg (fe, u₁)
    btreeResetGenProg se
    writeRootHdrGenProg (fe, (2 * u₁ + 1, 0))
    let count ← readRootHdrGenProg (fe, 2 * u₁)
    let _ ← rootPopAllLoopProg (((fe, u₁), count), count)
    pure ()

/-- Admissibility domain for `rootClearOneGenProg`. -/
@[expose] def RootClearOnePre (w : ℕ) : RootForestEnv × ℕ → Memory.State → Prop
  | (fe, u₁), s =>
    ∃ totalBits V vals,
      RootForestEnvValid w totalBits V fe s ∧
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem ∧
      u₁ < fe.numRoots

private theorem rootClearOne_prefix {w totalBits V u₁ : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s)
    (hpool : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem)
    (hu : u₁ < fe.numRoots) :
    let s1 := (Memory.spec 0).clientState s (btreeResetGenProg (rootSliceEnv fe u₁))
    let s2 := (Memory.spec 0).clientState s1 (writeRootHdrGenProg (fe, (2 * u₁ + 1, 0)))
    s1.frontier = s.frontier ∧
    s2.frontier = s1.frontier ∧
    Memory.WellFormed w s1 ∧
    Memory.WellFormed w s2 ∧
    memoryCost (btreeResetGenProg (rootSliceEnv fe u₁)) s ≤ 8 ∧
    memoryCost (writeRootHdrGenProg (fe, (2 * u₁ + 1, 0))) s1 ≤ 4 ∧
    (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s2.mem).alloc = 0 ∧
    readRootInsCount fe s2.mem u₁ = 0 ∧
    readRootCount fe s2.mem u₁ = readRootCount fe s.mem u₁ ∧
    (∀ u < fe.numRoots, u ≠ u₁ → readRootCount fe s2.mem u = readRootCount fe s.mem u) ∧
    (∀ u < fe.numRoots, u ≠ u₁ →
      readRootInsCount fe s2.mem u = readRootInsCount fe s.mem u) ∧
    (∀ u < fe.numRoots, u ≠ u₁ →
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s2.mem =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem) ∧
    (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe s2.mem u i = readRootKey fe s.mem u i ∧
      readRootQuot fe s2.mem u i = readRootQuot fe s.mem u i) ∧
    RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s2.mem) vals s2.mem ∧
    rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s2.mem) s2.mem =
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem ∧
    (∀ off width,
      (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
      readBitsAt fe.streamBase off width w s2.mem =
        readBitsAt fe.streamBase off width w s.mem) ∧
    (Memory.FramedTriple w s (btreeResetGenProg (rootSliceEnv fe u₁)) 8
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w))
      fun () t => t = s1) ∧
    (Memory.FramedTriple w s1 (writeRootHdrGenProg (fe, (2 * u₁ + 1, 0))) 4
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w))
      fun () t => t = s2) := by
  have hft1 := btreeResetGenProg_framedTriple (hv.slice hu) hwf
  obtain ⟨_, s1', _, hst1, heq1, _, hwf1, hfr1, ha1, _, _, hdis1, _⟩ := hft1.exists_eq
  have hfr_R := slice_write_frame (V := V) hv.w_eq hu fun off width hd =>
    hdis1 off width (by
      rw [btreeSliceBits_rootSliceEnv]
      exact hd)
  have hft2 := writeRootHdr_framedTriple (hv.of_frontier hfr1.ge) hwf1
    (by omega : 2 * u₁ + 1 < 2 * fe.numRoots) (Nat.two_pow_pos fe.ptrBits)
  obtain ⟨_, s2', _, hst2, heq2, _, hwf2, hfr2, hri2, hoth2, hdis2⟩ := hft2.exists_eq
  have hfr_H := hdr_write_frame (V := V) hv.w_eq fun off width hlo => hdis2 off width (Or.inr hlo)
  have hcnt2 : rootCountsOf fe s2'.mem = rootCountsOf fe s.mem := by
    rw [← hfr_R.1]
    funext u
    dsimp only [rootCountsOf]
    split_ifs with hu'
    · dsimp only [readRootCount, rootCountOff]
      exact (hv.w_eq ▸ hoth2 (2 * u) (by omega) (by omega))
    · rfl
  have hm1 : memoryCost (btreeResetGenProg (rootSliceEnv fe u₁)) s ≤ 8 :=
    memoryCost_eq_totalCost w _ s ▸ hft1.cost_le
  have hm2 : memoryCost (writeRootHdrGenProg (fe, (2 * u₁ + 1, 0))) s1' ≤ 4 :=
    memoryCost_eq_totalCost w _ s1' ▸ hft2.cost_le
  subst hst1 hst2
  refine ⟨hfr1, hfr2, hwf1, hwf2, hm1, hm2,
    (congrArg BTreeSlice.alloc (hfr_H.1 u₁ hu)).trans ha1, by
      rw [readRootInsCount, rootInsCountOff, ← hv.w_eq]
      exact hri2,
    (hv.w_eq ▸ hoth2 (2 * u₁) (by omega) (by omega)).trans (hfr_R.2.1 u₁ hu).1,
    fun u hu' _ => (hv.w_eq ▸ hoth2 (2 * u) (by omega) (by omega)).trans (hfr_R.2.1 u hu').1,
    fun u hu' _ => (hv.w_eq ▸ hoth2 (2 * u + 1) (by omega) (by omega)).trans (hfr_R.2.1 u hu').2,
    fun u hu' hne => (hfr_H.1 u hu').trans (hfr_R.2.2.2.2.1 u hu' hne),
    fun u hu' i hi' => ⟨(hfr_H.2.1 u hu' i).1.trans (hfr_R.2.2.1 u hu' i hi').1,
      (hfr_H.2.1 u hu' i).2.trans (hfr_R.2.2.1 u hu' i hi').2⟩,
    hcnt2 ▸ hfr_R.1 ▸ hfr_H.2.2.1 _ vals (hfr_R.2.2.2.2.2.1 vals hpool),
    by
      rw [hcnt2]
      exact (hfr_H.2.2.2 _).trans (hfr_R.1 ▸ hfr_R.2.2.2.2.2.2),
    fun off width hdisj => ?_,
    (heq1.frame_mono fun a ha => by
      dsimp only [BTreeSliceEnv.writeRegion, rootSliceEnv] at ha
      rw [← hv.w_eq] at ha
      exact ha).mono le_rfl fun _ _ h => h.2,
    heq2.mono le_rfl fun _ _ h => h.2⟩
  · rw [hdis2 off width (hdisj.elim (fun _ => Or.inl (by omega))
      (fun _ => Or.inr (by wram_omega)))]
    exact hdis1 off width (by
      rw [btreeSliceBits_rootSliceEnv]
      dsimp only [rootSliceEnv]
      rcases hdisj with hlo | hhi
      · exact Or.inl (by wram_omega [hlo])
      · exact Or.inr (by stride_omega))

/-- Uniform parameter-free `Realizes .exact` certificate for `rootClearOneGenProg`. -/
theorem realizes_rootClearOneGen :
    Realizes .exact rootClearOneGenProg encode encode RootClearOnePre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeResetGen, realizes_writeRootHdrGen,
    realizes_readRootHdrGen, realizes_rootPopAllLoop]
  all_goals
    rcases d with ⟨fe, u₁⟩
    obtain ⟨totalBits, V, vals, hv, hpool, hu⟩ := h
    have har := rootForestEnvValid_arith hv
    have hsub := rootForest_subterms_lt_pow hv
    obtain ⟨hfr1, hfr2, _, hwf2, _, _, _, _, _, _, _, _, _, hpool2, _, _, _, _⟩ :=
      rootClearOne_prefix hv hmem hpool hu
    have hv1 := hv.of_frontier hfr1.ge
    have hv2 := hv1.of_frontier hfr2.ge
    obtain ⟨r3, s3, hr3_res, hr3_st, _, _, hr3_eq, hs3_eq⟩ :=
      (readRootHdr_framedTriple hv2 (by omega : 2 * u₁ < 2 * fe.numRoots)).exists_eq
    let s2' := (Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (btreeResetGenProg (rootSliceEnv fe u₁)))
      (writeRootHdrGenProg (fe, (2 * u₁ + 1, 0)))
    have hcnt_w : readRootCount fe s2'.mem u₁ < 2 ^ fe.w :=
      (readBitsAt_lt _ _ _ _ _).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (hv.w_eq ▸ hv.ptrBits_le))
    obtain ⟨hsafe_lp, _⟩ := rootPopAllLoop_framedTriple hu (readRootCount fe s2'.mem u₁) hv2 hwf2
      hpool2 rfl
    rw [hs3_eq] at hr3_st
    rcases hv.w_eq with rfl
    dsimp only [readRootCount, rootCountOff] at hr3_eq hsafe_lp hcnt_w
    dsimp only [MkRootSliceEnvPre, BTreeResetPre, WriteRootHdrPre, ReadRootHdrPre, Fits] at *
    first
    | exact ⟨totalBits, V, hv, hu⟩
    | (rw [clientState_mkRootSliceEnvGenProg, clientResult_mkRootSliceEnvGenProg]
       first
       | exact ⟨totalBits, fe.nSlice, hv.slice hu⟩
       | exact ⟨totalBits, V, hv1, by omega, Nat.two_pow_pos fe.ptrBits⟩
       | exact ⟨totalBits, V, hv2, by omega⟩
       | (rw [hr3_res, hr3_st]
          exact hr3_eq ▸ hsafe_lp))
    | omega

private theorem rootClearOne_core_rep {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {vals : ℕ → ℕ → ℕ} {mem₀ mem₃ : ℕ → ℕ} (hcore : RootForestCoreRep h fe vals mem₀)
    (hq_tbl : ∀ (u' : Fin ((canonicalSchedule h).numNodes 1))
        (k : Fin (2 ^ (canonicalSchedule h).idBits 1)),
      ((rootsTbl u').query k).map (fun qv => (qv.1.val, qv.2.val)) =
        (rootMapOf fe mem₀ u'.val k.val).map fun idx =>
          (readRootQuot fe mem₀ u'.val idx, vals u'.val idx))
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    (hpool3 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem₃) vals mem₃)
    (hrc_self : readRootCount fe mem₃ u₁.val = 0)
    (hri_self : readRootInsCount fe mem₃ u₁.val = 0)
    (hsl_self : (extractBTreeSlice (rootSliceEnv fe u₁.val) fe.nSlice mem₃).alloc = 0)
    (hrc_oth : ∀ u < fe.numRoots, u ≠ u₁.val → readRootCount fe mem₃ u = readRootCount fe mem₀ u)
    (hri_oth : ∀ u < fe.numRoots, u ≠ u₁.val →
      readRootInsCount fe mem₃ u = readRootInsCount fe mem₀ u)
    (hsl_oth : ∀ u < fe.numRoots, u ≠ u₁.val →
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem₃ =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem₀)
    (hkq : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe mem₃ u i = readRootKey fe mem₀ u i ∧
      readRootQuot fe mem₃ u i = readRootQuot fe mem₀ u i) :
    let emptyTbl := StorageTable.empty ((canonicalSchedule h).idBits 1)
      ((canonicalSchedule h).tableCap 1) ((canonicalSchedule h).quotUniv_pos 1)
      (canonicalSchedule h).val_pos
    RootStorageRep h fe (Function.update rootsTbl u₁ emptyTbl) mem₃ := by
  intro emptyTbl
  have hmap_self : rootMapOf fe mem₃ u₁.val = fun _ => none := by
    simp only [rootMapOf, hrc_self]
    rfl
  have hmap_oth : ∀ u < fe.numRoots, u ≠ u₁.val →
      rootMapOf fe mem₃ u = rootMapOf fe mem₀ u := fun u hu' hne => by
    dsimp only [rootMapOf]
    rw [hrc_oth u hu' hne]
    exact rootMapPrefix_congr fun i hi =>
      (hkq u hu' i (hi.trans_le (rootCount_le_tc hcore hu'))).1
  refine ⟨vals, ⟨hcore.fe_eq, hpool3, fun u hu' => ?_, fun u hu' idx hidx => ?_,
      fun u hu' i hi j hj he => ?_, fun u hu' => ?_⟩, fun u' k' => ?_⟩
  · rcases eq_or_ne u u₁.val with rfl | hne
    · exact hri_self.symm ▸ Nat.zero_le _
    · exact (hri_oth u hu' hne).symm ▸ hcore.insCount_le u hu'
  · rcases eq_or_ne u u₁.val with rfl | hne
    · exact absurd (hrc_self ▸ hidx) (Nat.not_lt_zero _)
    · rw [(hkq u hu' idx ((hrc_oth u hu' hne ▸ hidx).trans_le (rootCount_le_tc hcore hu'))).2]
      exact hcore.quot_lt u hu' idx (hrc_oth u hu' hne ▸ hidx)
  · rcases eq_or_ne u u₁.val with rfl | hne
    · exact absurd (hrc_self ▸ hi) (Nat.not_lt_zero _)
    · have hi' := hrc_oth u hu' hne ▸ hi
      have hj' := hrc_oth u hu' hne ▸ hj
      refine hcore.key_inj u hu' i hi' j hj' ?_
      rwa [← (hkq u hu' i (hi'.trans_le (rootCount_le_tc hcore hu'))).1,
        ← (hkq u hu' j (hj'.trans_le (rootCount_le_tc hcore hu'))).1]
  · rcases eq_or_ne u u₁.val with rfl | hne
    · rw [hri_self, hmap_self]
      exact Or.inl ⟨hsl_self, rfl⟩
    · rw [hri_oth u hu' hne, hmap_oth u hu' hne, hsl_oth u hu' hne]
      exact hcore.slice_valid u hu'
  · have hu' : u'.val < fe.numRoots := hcore.fe_eq ▸ u'.isLt
    rcases eq_or_ne u' u₁ with rfl | hne
    · rw [Function.update_self, hmap_self, StorageTable.query_empty]
      rfl
    · have hne_val : u'.val ≠ u₁.val := fun heq => hne (Fin.ext heq)
      rw [Function.update_of_ne hne, hmap_oth u'.val hu' hne_val, hq_tbl u' k']
      rcases hm' : rootMapOf fe mem₀ u'.val k'.val with _ | j
      · rfl
      · obtain ⟨hj_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu')).mp hm'
        rw [Option.map_some, Option.map_some,
          (hkq u'.val hu' j (hj_cnt.trans_le (rootCount_le_tc hcore hu'))).2]

private theorem rootClearOne_core_pot {fe : RootForestEnv} {mem₀ mem₃ : ℕ → ℕ}
    {cost0 costLp card u₁ : ℕ}
    (hm_cost : cost0 ≤ 14 + costLp)
    (hpot_lp : costLp + 46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem₃) mem₃ ≤
      46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem₀) mem₀ + 96 * card)
    (hri_self : readRootInsCount fe mem₃ u₁ = 0)
    (hri_oth : ∀ u < fe.numRoots, u ≠ u₁ →
      readRootInsCount fe mem₃ u = readRootInsCount fe mem₀ u) :
    cost0 + rootForestPot fe mem₃ ≤ rootForestPot fe mem₀ + 209 * card + 14 := by
  have hins : (∑ u ∈ range fe.numRoots, readRootInsCount fe mem₃ u) ≤
      ∑ u ∈ range fe.numRoots, readRootInsCount fe mem₀ u := by
    refine Finset.sum_le_sum fun u hm => ?_
    have hu' := Finset.mem_range.mp hm
    rcases eq_or_ne u u₁ with rfl | hne
    · rw [hri_self]
      exact Nat.zero_le _
    · rw [hri_oth u hu' hne]
  have hpool : costLp + 100 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem₃) mem₃ ≤
      100 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem₀) mem₀ + 209 * card := by
    omega
  dsimp only [rootForestPot]
  omega

/-- `Memory.FramedTriple` specification for `rootClearOneGenProg`: clears root `u₁` in worst-case
cost `(36 * fe.slabSize + 12) * card + 14` and amortized `209 * card + 14` against `rootForestPot`,
updating `rootsTbl u₁` to `StorageTable.empty` while preserving disjoint bitstream reads. -/
theorem rootClearOneGenProg_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hrep : RootStorageRep h fe rootsTbl s.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let prog := rootClearOneGenProg (fe, u₁.val)
    let emptyTbl := StorageTable.empty ((canonicalSchedule h).idBits 1)
      ((canonicalSchedule h).tableCap 1) ((canonicalSchedule h).quotUniv_pos 1)
      (canonicalSchedule h).val_pos
    Memory.FramedTriple w s prog
      ((36 * fe.slabSize + 12) * (rootsTbl u₁).tableMeta.dom.card + 14)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      memoryCost prog s + rootForestPot fe t.mem ≤
        rootForestPot fe s.mem + 209 * (rootsTbl u₁).tableMeta.dom.card + 14 ∧
      RootStorageRep h fe (Function.update rootsTbl u₁ emptyTbl) t.mem ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  intro prog emptyTbl
  have hcard := hrep.count_eq_card_dom u₁
  obtain ⟨vals, hcore, hq_tbl⟩ := hrep
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  obtain ⟨hfr1, hfr2, _, hwf2, hm1, hm2, ha1, hri2, hrc2, hrc2_oth, hri2_oth, hsl2_oth, hkq2,
      hpool2, hpot_s2, hdis2, heq1, heq2⟩ := rootClearOne_prefix hv hwf hcore.pool hu
  have hv2 := (hv.of_frontier hfr1.ge).of_frontier hfr2.ge
  have hft_rd := readRootHdr_framedTriple hv2 (by omega : 2 * u₁.val < 2 * fe.numRoots)
  obtain ⟨r3, s3, hr3, hst3, heq3, _, hr3_eq, hs3_eq⟩ := hft_rd.exists_eq
  have hr3_cnt : r3 = readRootCount fe s.mem u₁.val := by
    dsimp only [readRootCount, rootCountOff] at hrc2 ⊢
    exact (hv.w_eq ▸ hr3_eq).trans hrc2
  have hft_lp := (rootPopAllLoop_framedTriple hu (readRootCount fe s.mem u₁.val) hv2 hwf2 hpool2
    hrc2).2
  obtain ⟨_, s4, _, _, heq4, _, hwf4, hfr4, hpot4, hrc4_self, hrc4_oth, hri4, hsl4, hkq4,
    hpool4, hdis4⟩ := hft_lp.exists_eq
  refine (?_ : Memory.FramedTriple w s prog ((36 * fe.slabSize + 12) *
      (rootsTbl u₁).tableMeta.dom.card + 14) (Set.Ico fe.streamBase (fe.streamBase +
      packedWords totalBits 1 w)) fun () t => t = s4).mono le_rfl fun _ t ht => ?_
  · dsimp only [prog, rootClearOneGenProg]
    rw [mkRootSliceEnvGenProg_eq, pure_bind, ← hcard]
    refine (heq1.seq (c₂ := (36 * fe.slabSize + 12) * readRootCount fe s.mem u₁.val + 6)
      Set.Subset.rfl ?_).mono (by omega) fun _ _ h => h
    refine (heq2.seq (c₂ := (36 * fe.slabSize + 12) * readRootCount fe s.mem u₁.val + 2)
      Set.Subset.rfl ?_).mono (by omega) fun _ _ h => h
    refine (heq3.seq (c₂ := (36 * fe.slabSize + 12) * readRootCount fe s.mem u₁.val)
      (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
    rw [hr3, hst3, hr3_cnt, hs3_eq]
    refine (heq4.seq (c₂ := 0) Set.Subset.rfl ?_).mono le_rfl fun _ _ h => h
    framed_triple
  · subst t
    let s2' := (Memory.spec 0).clientState ((Memory.spec 0).clientState s
      (btreeResetGenProg (rootSliceEnv fe u₁.val))) (writeRootHdrGenProg (fe, (2 * u₁.val + 1, 0)))
    have hm_cost : memoryCost prog s ≤ 14 + memoryCost (rootPopAllLoopProg (((fe, u₁.val),
        (rootsTbl u₁).tableMeta.dom.card), (rootsTbl u₁).tableMeta.dom.card)) s2' := by
      have hm3 : memoryCost (readRootHdrGenProg (fe, 2 * u₁.val)) s2' = 2 :=
        memoryCost_readBitsAtGenProg _ _
      dsimp only [s2'] at hm3 ⊢
      prog_cost [prog, rootClearOneGenProg, mkRootSliceEnvGenProg_eq, hr3, hst3, hr3_cnt,
        hs3_eq, ← hcard, hm3]
    refine ⟨hwf4, hfr4.trans (hfr2.trans hfr1),
      rootClearOne_core_pot hm_cost (hcard ▸ hpot_s2 ▸ hpot4)
        ((hri4 u₁.val hu).trans hri2) (fun u hu' hne => (hri4 u hu').trans (hri2_oth u hu' hne)),
      rootClearOne_core_rep hcore hq_tbl hpool4 hrc4_self ((hri4 u₁.val hu).trans hri2)
        ((congrArg BTreeSlice.alloc (hsl4 u₁.val hu)).trans ha1)
        (fun u hu' hne => (hrc4_oth u hu' hne).trans (hrc2_oth u hu' hne))
        (fun u hu' hne => (hri4 u hu').trans (hri2_oth u hu' hne))
        (fun u hu' hne => (hsl4 u hu').trans (hsl2_oth u hu' hne))
        (fun u hu' i hi' => ⟨(hkq4 u hu' i hi').1.trans (hkq2 u hu' i hi').1,
          (hkq4 u hu' i hi').2.trans (hkq2 u hu' i hi').2⟩),
      fun off width hdisj => (hdis4 off width hdisj).trans (hdis2 off width hdisj)⟩

/-! ## Section 4: Full-Forest Initialization (`rootInitAllGenProg`) -/

private def rootInitSliceStepGenProg : RootForestEnv × ℕ → Memory.Prog Unit
  | (fe, k) => do
    let se ← mkRootSliceEnvGenProg (fe, k)
    btreeResetGenProg se
    writeRootHdrGenProg (fe, (2 * k, 0))
    writeRootHdrGenProg (fe, (2 * k + 1, 0))

private def RootInitSliceStepPre (w : ℕ) : RootForestEnv × ℕ → Memory.State → Prop
  | (fe, k), s => ∃ totalBits V, RootForestEnvValid w totalBits V fe s ∧ k < fe.numRoots

private theorem realizes_rootInitSliceStepGen :
    Realizes .exact rootInitSliceStepGenProg encode encode RootInitSliceStepPre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeResetGen, realizes_writeRootHdrGen]
  all_goals
    rcases d with ⟨fe, k⟩
    obtain ⟨totalBits, V, hv, hk⟩ := h
    have har := rootForestEnvValid_arith hv
    have hsub := rootForest_subterms_lt_pow hv
    obtain ⟨_, s1, _, hst1, _, _, hwf1, hfr1, _, _, _, _, _⟩ :=
      (btreeResetGenProg_framedTriple (hv.slice hk) hmem).exists_eq
    have hv1 := hv.of_frontier hfr1.ge
    obtain ⟨_, s2, _, hst2, _, _, _, hfr2, _, _, _⟩ :=
      (writeRootHdr_framedTriple hv1 hwf1 (by omega : 2 * k < 2 * fe.numRoots)
        (Nat.two_pow_pos fe.ptrBits)).exists_eq
    rcases hv.w_eq with rfl
    dsimp only [MkRootSliceEnvPre, BTreeResetPre, WriteRootHdrPre] at *
    try rw [clientState_mkRootSliceEnvGenProg] at *
    try rw [clientResult_mkRootSliceEnvGenProg] at *
    first
    | exact ⟨totalBits, V, hv, hk⟩
    | exact ⟨totalBits, fe.nSlice, hv.slice hk⟩
    | (rw [hst1]
       exact ⟨totalBits, V, hv1, by omega, Nat.two_pow_pos fe.ptrBits⟩)
    | (rw [hst1, hst2]
       exact ⟨totalBits, V, hv1.of_frontier hfr2.ge, by omega, Nat.two_pow_pos fe.ptrBits⟩)
    | dsimp only [Fits] at *
      omega

private theorem rootInitSliceStep_framedTriple {w totalBits V k : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hk : k < fe.numRoots) :
    Memory.FramedTriple w s (rootInitSliceStepGenProg (fe, k)) 16
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      readRootCount fe t.mem k = 0 ∧
      readRootInsCount fe t.mem k = 0 ∧
      (extractBTreeSlice (rootSliceEnv fe k) fe.nSlice t.mem).alloc = 0 ∧
      (∀ u < k,
        readRootCount fe t.mem u = readRootCount fe s.mem u ∧
        readRootInsCount fe t.mem u = readRootInsCount fe s.mem u ∧
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem =
          extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem) ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ rootKeyArrOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  have hft1 := btreeResetGenProg_framedTriple (hv.slice hk) hwf
  obtain ⟨_, s1, hr1, hst1, heq1, _, hwf1, hfr1, ha1, _, _, hdis1, _⟩ := hft1.exists_eq
  have hfr_R := slice_write_frame (V := V) hv.w_eq hk fun off width hd =>
    hdis1 off width (by
      rw [btreeSliceBits_rootSliceEnv]
      exact hd)
  have hv1 := hv.of_frontier hfr1.ge
  have hft2 := writeRootHdr_framedTriple hv1 hwf1 (by omega : 2 * k < 2 * fe.numRoots)
    (Nat.two_pow_pos fe.ptrBits)
  obtain ⟨_, s2, hr2, hst2, heq2, _, hwf2, hfr2, hrc2, hoth2, hdis2⟩ := hft2.exists_eq
  have hv2 := hv1.of_frontier hfr2.ge
  have hft3 := writeRootHdr_framedTriple hv2 hwf2 (by omega : 2 * k + 1 < 2 * fe.numRoots)
    (Nat.two_pow_pos fe.ptrBits)
  obtain ⟨_, s3, hr3, hst3, heq3, _, hwf3, hfr3, hri3, hoth3, hdis3⟩ := hft3.exists_eq
  have hfr_H2 := hdr_write_frame (V := V) hv.w_eq fun off width hlo => hdis2 off width (Or.inr hlo)
  have hfr_H3 := hdr_write_frame (V := V) hv.w_eq fun off width hlo => hdis3 off width (Or.inr hlo)
  have hft_bind : Memory.FramedTriple w s (rootInitSliceStepGenProg (fe, k)) 16
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t => t = s3 := by
    dsimp only [rootInitSliceStepGenProg]
    rw [mkRootSliceEnvGenProg_eq, pure_bind]
    refine (heq1.seq (c₂ := 8) (by
      dsimp only [BTreeSliceEnv.writeRegion, rootSliceEnv]
      rw [← hv.w_eq]) ?_).mono (by omega) fun _ _ h => h
    rw [hst1]
    refine (heq2.seq (c₂ := 4) Set.Subset.rfl ?_).mono le_rfl fun _ _ h => h
    rw [hst2]
    exact heq3.mono le_rfl fun _ _ h => h.2
  refine hft_bind.mono le_rfl fun _ _ ht => ?_
  subst ht
  dsimp only [readRootCount, readRootInsCount, rootCountOff, rootInsCountOff] at *
  rw [hv.w_eq] at hrc2 hoth2 hri3 hoth3
  refine ⟨hwf3, hfr3.trans (hfr2.trans hfr1),
    (hoth3 (2 * k) (by omega) (by omega)).trans hrc2, hri3,
    (congrArg BTreeSlice.alloc ((hfr_H3.1 k hk).trans (hfr_H2.1 k hk))).trans ha1,
    fun u hu => ⟨(hoth3 (2 * u) (by omega) (by omega)).trans ((hoth2 (2 * u) (by omega)
        (by omega)).trans (hfr_R.2.1 u (hu.trans hk)).1),
      (hoth3 (2 * u + 1) (by omega) (by omega)).trans ((hoth2 (2 * u + 1) (by omega)
        (by omega)).trans (hfr_R.2.1 u (hu.trans hk)).2),
      (hfr_H3.1 u (hu.trans hk)).trans ((hfr_H2.1 u (hu.trans hk)).trans
        (hfr_R.2.2.2.2.1 u (hu.trans hk) hu.ne))⟩,
    fun off width hdisj => ?_⟩
  rw [hdis3 off width (hdisj.elim (fun _ => Or.inl (by omega))
      (fun _ => Or.inr (by wram_omega))),
    hdis2 off width (hdisj.elim (fun _ => Or.inl (by omega))
      (fun _ => Or.inr (by wram_omega)))]
  exact hdis1 off width (by
    rw [btreeSliceBits_rootSliceEnv]
    dsimp only [rootSliceEnv]
    rcases hdisj with hlo | hhi
    · exact Or.inl (by wram_omega [hlo])
    · exact Or.inr (by stride_omega))

private theorem rootInitSliceLoop_framed {w totalBits V : ℕ} {fe : RootForestEnv}
    {s₀ : Memory.State} (hv₀ : RootForestEnvValid w totalBits V fe s₀)
    (hwf₀ : Memory.WellFormed w s₀) :
    forRangeSafe rootInitSliceStepGenProg RootInitSliceStepPre w fe fe.numRoots s₀ ∧
    Memory.FramedTriple w s₀ (forRangeProg rootInitSliceStepGenProg fe fe.numRoots)
      (16 * fe.numRoots) (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w))
      fun () t =>
      t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧
      (∀ u < fe.numRoots,
        readRootCount fe t.mem u = 0 ∧
        readRootInsCount fe t.mem u = 0 ∧
        (extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem).alloc = 0) ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ rootKeyArrOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s₀.mem) :=
  forRangeProg_framed (body := rootInitSliceStepGenProg) (bodySafe := RootInitSliceStepPre)
    (env := fe) (n := fe.numRoots) (c := 16)
    (fun k t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ u < k, readRootCount fe t.mem u = 0 ∧ readRootInsCount fe t.mem u = 0 ∧
        (extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem).alloc = 0) ∧
      (∀ off width, (off + width ≤ fe.forestBitOff ∨ rootKeyArrOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem = readBitsAt fe.streamBase off width w s₀.mem))
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t ⟨hfr_t, hwf_t, hz_k, hdis_k⟩ _ => by
      have hv_t := hv₀.of_frontier hfr_t.ge
      refine ⟨⟨totalBits, V, hv_t, hk⟩,
        (rootInitSliceStep_framedTriple hv_t hwf_t hk).mono le_rfl
          fun _ t' ⟨hwf', hfr', hrc', hri', ha', hprev', hdis'⟩ =>
            ⟨hfr'.trans hfr_t, hwf', fun u hu => ?_,
              fun off width hd => (hdis' off width hd).trans (hdis_k off width hd)⟩⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hu_k
      · exact ⟨hrc', hri', ha'⟩
      · have hpr := hprev' u hu_k
        have hzk := hz_k u hu_k
        exact ⟨hpr.1.trans hzk.1, hpr.2.1.trans hzk.2.1,
          (congrArg BTreeSlice.alloc hpr.2.2).trans hzk.2.2⟩)
    fun _ h _ => h

/-- Initialize the entire level-1 root storage forest in `O(N_1)` worst-case steps, establishing
`RootStorageRep` on empty tables with `rootForestPot = 0`. -/
def rootInitAllGenProg : RootForestEnv → Memory.Prog Unit
  | fe => do
    let pe ← mkRootPoolEnvGenProg fe
    poolInitDirGenProg pe
    forRangeProg rootInitSliceStepGenProg fe fe.numRoots

/-- Admissibility domain for `rootInitAllGenProg`. -/
@[expose] def RootInitAllPre (w : ℕ) : RootForestEnv → Memory.State → Prop
  | fe, s => ∃ totalBits V, RootForestEnvValid w totalBits V fe s

/-- Uniform parameter-free `Realizes .exact` certificate for `rootInitAllGenProg`. -/
theorem realizes_rootInitAllGen :
    Realizes .exact rootInitAllGenProg encode encode RootInitAllPre (fun _ _ => 0) := by
  have hlp : Realizes .exact (fun (env, n) => forRangeProg rootInitSliceStepGenProg env n)
      encode encode (fun w (env, n) s =>
        forRangeSafe rootInitSliceStepGenProg RootInitSliceStepPre w env n s) (fun _ _ => 0) :=
    realizes_forRangeProg realizes_rootInitSliceStepGen fun ⟨fe, k⟩ s => by
      prog_cost [rootInitSliceStepGenProg, mkRootSliceEnvGenProg_eq, writeRootHdrGenProg,
        memoryCost_writeBitsAtGenProg]
  realize [realizes_mkRootPoolEnvGen, realizes_poolInitDirGen, hlp]
  all_goals
    obtain ⟨totalBits, V, hv⟩ := h
    obtain ⟨_, s1, _, hst1, _, _, hfr1, hwf1, _, _, _⟩ :=
      (poolInitDir_framedTriple hv.pool hmem hv.frontier_le).exists_eq
    obtain ⟨hsafe_lp, _⟩ := rootInitSliceLoop_framed (hv.of_frontier hfr1.ge) hwf1
    rcases hv.w_eq with rfl
    dsimp only [MkRootPoolEnvPre, PoolInitDirPre, Fits] at *
    try rw [clientState_mkRootPoolEnvGenProg] at *
    try rw [clientResult_mkRootPoolEnvGenProg] at *
    first
    | exact ⟨totalBits, V, hv⟩
    | exact ⟨totalBits, V, hv.pool, hv.frontier_le⟩
    | exact hst1 ▸ hsafe_lp

/-- `Memory.FramedTriple` specification for `rootInitAllGenProg` (`cost ≤ 20 * fe.numRoots + 8`),
establishing `RootStorageRep` on empty tables with `rootForestPot = 0` while preserving disjoint
bitstream reads. -/
theorem rootInitAllGenProg_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff) :
    let emptyTbls :
        Fin ((canonicalSchedule h).numNodes 1) →
          StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
            ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound :=
      fun _ => StorageTable.empty _ _ ((canonicalSchedule h).quotUniv_pos 1)
        (canonicalSchedule h).val_pos
    Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      rootForestPot fe t.mem = 0 ∧
      RootStorageRep h fe emptyTbls t.mem ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  intro emptyTbls
  obtain ⟨_, s1, hr1, hst1, heq1, _, hfr1, hwf1, hpool1, hpot1, hdis1⟩ :=
    (poolInitDir_framedTriple hv.pool hwf hv.frontier_le).exists_eq
  obtain ⟨_, s2, _, _, heq2, _, hfr2, hwf2, hz2, hdis2⟩ :=
    (rootInitSliceLoop_framed (hv.of_frontier hfr1.ge) hwf1).2.exists_eq
  have hcnt2 : rootCountsOf fe s2.mem = fun _ => 0 :=
    funext fun u => by
      dsimp only [rootCountsOf]
      split_ifs with hu
      · exact (hz2 u hu).1
      · rfl
  have hdir2 : ∀ fidx,
      readDirField (rootPoolEnv fe) s2.mem fidx = readDirField (rootPoolEnv fe) s1.mem fidx :=
    fun fidx => by
      dsimp only [readDirField, rootPoolEnv]
      exact hv.w_eq ▸ hdis2 (rootPoolOff fe + fidx * fe.ptrBits) fe.ptrBits (Or.inr (by wram_omega))
  have hpool2 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s2.mem) (fun _ _ => 0) s2.mem :=
    hcnt2 ▸ hpool1.congr (fun fidx _ => hdir2 fidx) fun p _ => by
      dsimp only [readPoolSlot, rootPoolEnv]
      exact hv.w_eq ▸ hdis2 (rootPoolValOff fe + p * fe.valBits) fe.valBits (Or.inr (by wram_omega))
  refine (?_ : Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w))
      fun () t => t = s2).mono le_rfl fun _ t ht => ?_
  · dsimp only [rootInitAllGenProg]
    rw [mkRootPoolEnvGenProg_eq, pure_bind]
    refine (heq1.seq (c₂ := 16 * fe.numRoots) Set.Subset.rfl ?_).mono (by
      dsimp only [rootPoolEnv]
      omega) fun _ _ h => h
    rw [hst1]
    exact heq2.mono le_rfl fun _ _ h => h.2
  · subst t
    refine ⟨hwf2, hfr2.trans hfr1, ?_, ⟨fun _ _ => 0, ⟨hfe, hpool2,
      fun u hu => (hz2 u hu).2.1 ▸ Nat.zero_le _,
      fun u hu _ hi => absurd ((hz2 u hu).1 ▸ hi) (Nat.not_lt_zero _),
      fun u hu _ hi => absurd ((hz2 u hu).1 ▸ hi) (Nat.not_lt_zero _), fun u hu => ?_⟩, ?_⟩,
      fun off width hd => ?_⟩
    · dsimp only [rootForestPot, rootPoolPot]
      rw [hcnt2, (Finset.sum_congr rfl fun u _ => by rw [hdir2 (dirSlabCntIdx u)]).trans hpot1,
        Finset.sum_eq_zero fun u hu => (hz2 u (Finset.mem_range.mp hu)).2.1]
      simp only [Nat.mul_zero, Nat.add_zero]
    · rw [(hz2 u hu).2.1, show rootMapOf fe s2.mem u = fun _ => none from by
        dsimp only [rootMapOf]
        rw [(hz2 u hu).1]
        rfl]
      exact Or.inl ⟨(hz2 u hu).2.2, rfl⟩
    · intro u₁ _
      dsimp only [emptyTbls, rootMapOf, rootMapPrefix]
      rw [(hz2 u₁.val (hfe ▸ u₁.isLt)).1, List.range_zero, List.find?_nil,
        StorageTable.query_empty]
      rfl
    · rw [hdis2 off width (hd.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by wram_omega)))]
      rw [poolDirBits, poolDirFields_rootPoolEnv hv.slabSize_ge] at hdis1
      dsimp only [rootPoolEnv] at hdis1
      exact hdis1 off width (hd.elim (fun _ => Or.inl (by wram_omega))
        (fun _ => Or.inr (by wram_omega)))

/-! ## Section 5: Closed Non-Vacuity Witness -/

/-- Concrete `ValidRegime` witness (`V = 3`) for non-vacuity examples. -/
theorem witnessRegime3 :
    ValidRegime (thresholdN 1 1 ^ 2) 3 (thresholdN 1 1) (2 ^ (thresholdLogN 1 1 - 2)) 1 1 1 1 := by
  have h4 := ValidRegime.four_le_thresholdLogN 1 1
  have htn := thresholdN_eq 1 1
  have h410 : 4 ^ 10 ≤ thresholdLogN 1 1 := (by decide : 4 ^ 10 ≤ 2560000).trans
    ((Nat.le_mul_of_pos_right _ (by decide : 1 ≤ 6 ^ 4)).trans (poly_le_thresholdLogN 1 1))
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, (pow_one _).ge, (pow_one _).le,
    Nat.two_pow_pos _, htn ▸ Nat.pow_le_pow_right Nat.two_pos (by omega), ?_⟩
  rw [htn, Nat.log_pow Nat.one_lt_two, show (2 ^ thresholdLogN 1 1) ^ 10 =
      (2 ^ (thresholdLogN 1 1 - 2)) ^ 10 * 4 ^ 10 by
    rw [← Nat.mul_pow, show 2 ^ (thresholdLogN 1 1 - 2) * 4 = 2 ^ thresholdLogN 1 1 by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]]]
  exact Nat.mul_le_mul_left _ h410

private example :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      1 < V ∧
      let fe := canonicalRootForestEnv hreg w 0 0
      0 < fe.numRoots ∧
      2 ≤ fe.slabSize ∧
      let emptyTbls :
          Fin ((canonicalSchedule hreg).numNodes 1) →
            StorageTable ((canonicalSchedule hreg).idBits 1) ((canonicalSchedule hreg).tableCap 1)
              ((canonicalSchedule hreg).quotUniv 1) (canonicalSchedule hreg).valBound :=
        fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        Memory.WellFormed w t₁ ∧
        t₁.frontier = s.frontier ∧
        rootForestPot fe t₁.mem = 0 ∧
        RootStorageRep hreg fe emptyTbls t₁.mem ∧
        Memory.FramedTriple w t₁ (rootClearOneGenProg (fe, u0.val))
          ((36 * fe.slabSize + 12) * (emptyTbls u0).tableMeta.dom.card + 14)
          (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₂ =>
          Memory.WellFormed w t₂ ∧
          t₂.frontier = s.frontier ∧
          memoryCost (rootClearOneGenProg (fe, u0.val)) t₁ + rootForestPot fe t₂.mem ≤ 14 ∧
          RootStorageRep hreg fe (Function.update emptyTbls u0 (emptyTbls u0)) t₂.mem := by
  set totalBits := rootForestBits (canonicalRootForestEnv witnessRegime3 0 0 0) + 1
  set w := max (2 * thresholdLogN 1 1) (Nat.clog 2 totalBits + 2)
  set fe := canonicalRootForestEnv witnessRegime3 w 0 0
  have h4 := ValidRegime.four_le_thresholdLogN 1 1
  have htot : totalBits ≤ 2 ^ w := (Nat.le_pow_clog Nat.one_lt_two totalBits).trans
    (Nat.pow_le_pow_right Nat.two_pos (le_trans (Nat.le_add_right _ 2) (le_max_right _ _)))
  have hfitU : thresholdN 1 1 ^ 2 ≤ 2 ^ w := by
    rw [thresholdN_eq 1 1, ← Nat.pow_mul, mul_comm]
    exact Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)
  let s : Memory.State := { mem := fun _ => 0, frontier := packedWords totalBits 1 w }
  have hbits : 0 + rootForestBits (canonicalRootForestEnv witnessRegime3 w 0 0) < totalBits := by
    rw [Nat.zero_add]
    exact Nat.lt_succ_self _
  have hv := canonicalRootForestEnv_valid witnessRegime3 (totalBits := totalBits) (streamBase := 0)
    (forestBitOff := 0) (s := s) hfitU ((by decide : 3 ≤ 4).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega : 2 ≤ w)))
    hbits htot (Nat.zero_add _).le
  have hwf : Memory.WellFormed w s := by
    have hwm : totalBits ≤ w * totalBits :=
      Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge)
    have hdiv : (totalBits * 1 + w - 1) / w ≤ totalBits :=
      Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_succ w totalBits, Nat.mul_one]
        omega))
    have h1 := Nat.le_pow_clog Nat.one_lt_two totalBits
    have h2 : 2 ^ Nat.clog 2 totalBits * 4 ≤ 2 ^ w :=
      Nat.pow_add 2 _ 2 ▸ Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _)
    have : 1 ≤ 2 ^ Nat.clog 2 totalBits := Nat.two_pow_pos _
    refine ⟨?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [s, packedWords, Fits]
    omega
  have hft_init := rootInitAllGenProg_framedTriple hv hwf rfl
  refine ⟨_, _, _, _, _, _, _, _, w, totalBits, witnessRegime3, s, by decide,
    hv.numRoots_pos, ?_, hft_init.mono le_rfl fun _ t₁ ⟨hwf1, hfr1, hpot1, hrep1, _⟩ => ?_⟩
  · have h2c : 2 ≤ Nat.clog 2 ((canonicalSchedule witnessRegime3).cap + 2) := by
      by_contra hlt
      have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp
        (by omega : Nat.clog 2 ((canonicalSchedule witnessRegime3).cap + 2) ≤ 1)
      have := (canonicalSchedule witnessRegime3).two_le_cap
      omega
    dsimp only [fe, canonicalRootForestEnv, TreeSchedule.rootSlabSize]
    exact (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left h2c 2)
  · have hft_clr := rootClearOneGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
      ⟨0, (canonicalSchedule witnessRegime3).numNodes_pos 1⟩
    exact ⟨hwf1, hfr1, hpot1, hrep1, hft_clr.mono le_rfl
      fun _ t₂ ⟨hwf2, hfr2, hpot2, hrep2, _⟩ => by
        rw [hpot1, StorageTable.dom_empty, Finset.card_empty] at hpot2
        exact ⟨hwf2, hfr2.trans hfr1, by omega, hrep2⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

end
