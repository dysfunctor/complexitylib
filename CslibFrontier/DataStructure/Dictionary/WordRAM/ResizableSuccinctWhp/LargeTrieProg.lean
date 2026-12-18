/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Params
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Lookup
import CslibFrontier.Tactic.Realize

/-!
# Large-Epoch Buffer-Trie Layout Bridge and Empty Initializer (`LargeTrieProg`)

This module is an intermediate Word-RAM building block toward `#3167` and `#5356`, motivated by the
dual per-epoch buffer tries in [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA 2024,
Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]. Full epoch-header packing, deletion-time
active-key overwrite at `itemAlloc = qEpochWhp N`, and top-level dynamic epoch operations remain
open under `#3167` and `#5356`.

Rather than duplicating `SuccinctWhpBufferTrieProg`, `EpochTrieLayout` maps both large-epoch buffer
copies (`role = 0` and `role = 1`) directly onto `SuccinctWhp.BufRt` using parameterized header and
packed-array word offsets matching the capacities in `Params.epochMetaWordsWhp`. Once projected via
`EpochTrieLayout.toBufRt`, downstream modules invoke `SuccinctWhpBufferTrieProg`'s existing
certified in-place operations (`bufLookupRtProg`, `bufEverPresentRtProg`, `bufDeleteRtProg`,
`bufInsertRtProg`, `bufCheckSlotRtProg`, and `bufClearStepsRtProg`) directly.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochTrieLayout`: flat 14-word
  parameterized layout descriptor for the dual large-epoch buffer-trie copies.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochTrieLayout.toBufRt`: projects
  role `0` or nonzero role (`1`) to `SuccinctWhp.BufRt`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochTrieLayout.Valid`: validity and
  interleaved non-overlap invariant for both buffer-trie copies.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BufInitEmptyPre`: minimal bounded
  realization precondition for `bufInitEmptyRtProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bufInitEmptyRtProg`: writes
  `nodeAlloc := 1` and `itemAlloc := 0` to initialize a zero-backed `SuccinctWhp.BufRt`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochTrieLayout.toBufRt_endAddr_le`:
  each projected buffer copy ends at or before `EpochTrieLayout.endAddr`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochTrieLayout.toBufRt_valid`:
  derives `SuccinctWhp.BufRt.Valid` from `EpochTrieLayout.Valid` via `largeEpoch_param_bounds` and
  `large_bounds_lt_n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochTrieLayout.toBufRt_disjoint`:
  the two buffer copies (`role = 0` and `role = 1`) own disjoint word sets.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_bufInitEmptyRt`:
  width-independent `RealizesBounded .exact` certificate for `bufInitEmptyRtProg` with zero extra
  scratch words.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bufInitEmptyRtProg_framedTriple`,
  `bufInitEmptyRtProg_writes_framedTriple`: `Memory.FramedTriple` specifications (memory cost at
  most `2`, write frame `rt.hdrSet`), respectively yielding `rt.MemRep emptyBufTrie` on zero-backed
  child and metadata regions and raw two-write without zeroedness assumptions.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-- Flat parameterized layout descriptor for the dual character-trie buffers (`role = 0` and
`role = 1`) of a large hashed epoch at failure exponent `c`, word width `w`, and target capacity
`N`. All header and packed-array offsets are measured in machine words relative to `base`. -/
structure EpochTrieLayout where
  /-- High-probability failure exponent determining trie depth `cTabWhp c`. -/
  c : ℕ
  /-- Machine word width `w` in bits. -/
  w : ℕ
  /-- Large-epoch target capacity `N`. -/
  N : ℕ
  /-- Shared base word address for both buffer-trie copies. -/
  base : ℕ
  /-- Header word offset storing `nodeAlloc` for buffer role `0`. -/
  hdrNA0 : ℕ
  /-- Header word offset storing `itemAlloc` for buffer role `0`. -/
  hdrIA0 : ℕ
  /-- Header word offset storing `nodeAlloc` for buffer role `1`. -/
  hdrNA1 : ℕ
  /-- Header word offset storing `itemAlloc` for buffer role `1`. -/
  hdrIA1 : ℕ
  /-- Word offset of the child-pointer packed array for buffer role `0`. -/
  offChild0 : ℕ
  /-- Word offset of the child-pointer packed array for buffer role `1`. -/
  offChild1 : ℕ
  /-- Word offset of the node-metadata packed array for buffer role `0`. -/
  offMeta0 : ℕ
  /-- Word offset of the node-metadata packed array for buffer role `1`. -/
  offMeta1 : ℕ
  /-- Word offset of the item-log packed array for buffer role `0`. -/
  offItems0 : ℕ
  /-- Word offset of the item-log packed array for buffer role `1`. -/
  offItems1 : ℕ
  deriving DecidableEq

namespace EpochTrieLayout

variable (L : EpochTrieLayout)

/-- Packed word length of one epoch buffer's child-pointer array. -/
@[expose] def childWords : ℕ :=
  packedWords (maxTrieNodesWhp L.c L.N * 2 ^ bCharWhp L.N) (globalPtrBits L.N) L.w

/-- Packed word length of one epoch buffer's node-metadata array. -/
@[expose] def metaWords : ℕ :=
  packedWords (6 * maxTrieNodesWhp L.c L.N) (globalPtrBits L.N) L.w

/-- Packed word length of one epoch buffer's item-log array. -/
@[expose] def itemsWords : ℕ :=
  packedWords (6 * qEpochWhp L.N + 6) (globalPtrBits L.N) L.w

/-- Exclusive end word address past the role-`1` item-log array. -/
@[expose] def endAddr : ℕ :=
  L.base + L.offItems1 + L.itemsWords

/-- Project buffer copy `role` (`0` selects the `0`-suffixed offsets; any nonzero value selects the
`1`-suffixed offsets) to an in-place `SuccinctWhp.BufRt`. -/
@[expose] def toBufRt (role : ℕ) : BufRt where
  base := L.base
  w := L.w
  gBits := globalPtrBits L.N
  bChar := bCharWhp L.N
  powBChar := 2 ^ bCharWhp L.N
  maskBChar := 2 ^ bCharWhp L.N - 1
  cTab := cTabWhp L.c
  qEp := qEpochWhp L.N
  maxNodes := maxTrieNodesWhp L.c L.N
  offChild := if role = 0 then L.offChild0 else L.offChild1
  offMeta := if role = 0 then L.offMeta0 else L.offMeta1
  offItems := if role = 0 then L.offItems0 else L.offItems1
  hdrNA := if role = 0 then L.hdrNA0 else L.hdrNA1
  hdrIA := if role = 0 then L.hdrIA0 else L.hdrIA1

/-- Validity and interleaved non-overlap invariant for the dual buffer-trie layout `L`. -/
structure Valid : Prop where
  /-- Capacity `N` meets the large-regime threshold for exponent `c`. -/
  hth : whpThreshold L.c ≤ L.N
  /-- Capacity `N` fits in one `w`-bit machine word. -/
  hN : Fits L.w L.N
  /-- All four per-role header offsets (`nodeAlloc` and `itemAlloc` for roles `0` and `1`) are
  pairwise distinct. -/
  hhdrNodup : [L.hdrNA0, L.hdrIA0, L.hdrNA1, L.hdrIA1].Nodup
  /-- All four header offsets precede the role-`0` child-pointer array. -/
  hhdrLt : ∀ h ∈ [L.hdrNA0, L.hdrIA0, L.hdrNA1, L.hdrIA1], h < L.offChild0
  /-- Role-`0` child-pointer array precedes role-`1` child-pointer array without overlap. -/
  hc0_le_c1 : L.offChild0 + L.childWords ≤ L.offChild1
  /-- Role-`1` child-pointer array precedes role-`0` node-metadata array without overlap. -/
  hc1_le_m0 : L.offChild1 + L.childWords ≤ L.offMeta0
  /-- Role-`0` node-metadata array precedes role-`1` node-metadata array without overlap. -/
  hm0_le_m1 : L.offMeta0 + L.metaWords ≤ L.offMeta1
  /-- Role-`1` node-metadata array precedes role-`0` item-log array without overlap. -/
  hm1_le_i0 : L.offMeta1 + L.metaWords ≤ L.offItems0
  /-- Role-`0` item-log array precedes role-`1` item-log array without overlap. -/
  hi0_le_i1 : L.offItems0 + L.itemsWords ≤ L.offItems1
  /-- The exclusive layout end address fits in one `w`-bit machine word. -/
  hfitEnd : Fits L.w L.endAddr

variable {L}

/-- Each projected buffer-trie copy ends at or before `L.endAddr`. -/
theorem toBufRt_endAddr_le (hi0 : L.offItems0 ≤ L.offItems1) (role : ℕ) :
    (L.toBufRt role).endAddr ≤ L.endAddr := by
  dsimp only [BufRt.endAddr, BufRt.itemsEntries, toBufRt, endAddr, itemsWords]
  split_ifs <;> omega

/-- Each projected buffer-trie copy satisfies `SuccinctWhp.BufRt.Valid L.w`. -/
theorem toBufRt_valid (hv : L.Valid) (role : ℕ) : (L.toBufRt role).Valid L.w := by
  have hbounds := largeEpoch_param_bounds hv.hth hv.hN
  obtain ⟨hptr_w, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htc_le, _⟩ := hbounds
  have hpow_g : L.N < 2 ^ globalPtrBits L.N :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self L.N) (Nat.le_pow_clog Nat.one_lt_two (L.N + 1))
  obtain ⟨_, _, _, _, _, hmt_lt, hq_lt, hpow_bc⟩ := large_bounds_lt_n_max hv.hth
  have hbc_le : bCharWhp L.N ≤ globalPtrBits L.N :=
    Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hpow_bc.trans hpow_g))
  have hfit_end : Fits L.w (L.toBufRt role).endAddr :=
    hv.hfitEnd.of_le (toBufRt_endAddr_le (Nat.le_of_add_right_le hv.hi0_le_i1) role)
  have hnd := hv.hhdrNodup
  have hlt := hv.hhdrLt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] at hnd hlt
  obtain ⟨⟨h01, _, _⟩, ⟨_, _⟩, h23⟩ := hnd
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hlt
  have ⟨hc0, hc1, hm0, hm1, hi0⟩ :=
    (⟨hv.hc0_le_c1, hv.hc1_le_m0, hv.hm0_le_m1, hv.hm1_le_i0, hv.hi0_le_i1⟩ :
      L.offChild0 + L.childWords ≤ L.offChild1 ∧ L.offChild1 + L.childWords ≤ L.offMeta0 ∧
      L.offMeta0 + L.metaWords ≤ L.offMeta1 ∧ L.offMeta1 + L.metaWords ≤ L.offItems0 ∧
      L.offItems0 + L.itemsWords ≤ L.offItems1)
  dsimp only [childWords, metaWords, itemsWords] at hc0 hc1 hm0 hm1 hi0
  by_cases hr : role = 0 <;>
    refine ⟨rfl, hptr_w, hbc_le, rfl, rfl, Nat.succ_pos _, hmt_lt.trans hpow_g, hq_lt.trans hpow_g,
      hv.hN.of_le htc_le, ?_, ?_, ?_, ?_, ?_, hfit_end⟩ <;>
    (dsimp only [toBufRt, BufRt.childEntries, BufRt.metaEntries]
     simp only [hr, ↓reduceIte]
     omega)

/-- The role-`0` and role-`1` buffer-trie projections own disjoint sets of word addresses. -/
theorem toBufRt_disjoint (hv : L.Valid) {r₁ r₂ : ℕ} (hr₁ : r₁ < 2) (hr₂ : r₂ < 2)
    (hne : r₁ ≠ r₂) : Disjoint (L.toBufRt r₁).ownedSet (L.toBufRt r₂).ownedSet := by
  have hnd := hv.hhdrNodup
  have hlt := hv.hhdrLt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] at hnd hlt
  obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hnd
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hlt
  have hc0 := hv.hc0_le_c1
  have hc1 := hv.hc1_le_m0
  have hm0 := hv.hm0_le_m1
  have hm1 := hv.hm1_le_i0
  have hi0 := hv.hi0_le_i1
  dsimp only [childWords, metaWords, itemsWords] at hc0 hc1 hm0 hm1 hi0
  rw [Set.disjoint_left]
  intro a ha₁ ha₂
  dsimp only [BufRt.ownedSet, BufRt.hdrSet, BufRt.childSet, BufRt.metaSet, BufRt.itemsSet,
    BufRt.seg, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries, toBufRt] at ha₁ ha₂
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha₁ ha₂
  have hcases : (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [↓reduceIte, Nat.one_ne_zero] at ha₁ ha₂
     rcases ha₁ with (((rfl | rfl) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩ <;>
       rcases ha₂ with (((h | h) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩ <;> omega)

end EpochTrieLayout

/-- Minimal width-parameterized precondition ensuring the two header-word address computations and
written constant `1` in `bufInitEmptyRtProg` fit in a `w`-bit machine word. -/
@[expose] def BufInitEmptyPre (w : ℕ) (rt : BufRt) (_s : Memory.State) : Prop :=
  1 ≤ w ∧
  Fits w (rt.base + rt.hdrNA) ∧
  Fits w (rt.base + rt.hdrIA)

/-- Initialize an in-place `SuccinctWhp.BufRt` whose child-pointer and node-metadata regions are
already zeroed by writing `nodeAlloc := 1` and `itemAlloc := 0` to its two header words. -/
@[irreducible] def bufInitEmptyRtProg (rt : BufRt) : Memory.Prog Unit := do
  let aNA ← pure (rt.base + rt.hdrNA)
  let one ← pure 1
  Memory.write aNA one
  let aIA ← pure (rt.base + rt.hdrIA)
  let zeroVal ← pure 0
  Memory.write aIA zeroVal

/-- Width-independent bounded Word-RAM realization of `bufInitEmptyRtProg` with zero extra scratch
allocations. -/
theorem realizesBounded_bufInitEmptyRt :
    RealizesBounded .exact bufInitEmptyRtProg
      (WordEncoding.encode (α := BufRt))
      (WordEncoding.encode (α := Unit))
      BufInitEmptyPre
      (fun _ _ => 0) := by
  unfold bufInitEmptyRtProg
  realize
  all_goals
    obtain ⟨hw1, hNA_fit, hIA_fit⟩ := h
    first
      | exact hNA_fit
      | exact hIA_fit
      | exact Nat.one_lt_two_pow_iff.mpr (by omega)

/-- Raw header-write `Memory.FramedTriple` specification for `bufInitEmptyRtProg`: writes
`nodeAlloc := 1` and `itemAlloc := 0` inside `rt.hdrSet` at memory cost at most `2` and leaves
`s.frontier` unchanged, without requiring zeroed child or metadata regions. -/
theorem bufInitEmptyRtProg_writes_framedTriple {w : ℕ} {rt : BufRt} {s : Memory.State}
    (hv : rt.Valid w) (hfr : rt.inFrontier s.frontier) :
    Memory.FramedTriple w s (bufInitEmptyRtProg rt) 2 rt.hdrSet fun _ t =>
      t.frontier = s.frontier ∧
      t.mem = Function.update (Function.update s.mem (rt.base + rt.hdrNA) 1)
        (rt.base + rt.hdrIA) 0 := by
  have hNA_mem : rt.base + rt.hdrNA ∈ rt.hdrSet := Or.inl rfl
  have hIA_mem : rt.base + rt.hdrIA ∈ rt.hdrSet := Or.inr rfl
  have hw4 := hv.four_le_w
  have h1_fit : Fits w 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
  have h0_fit : Fits w 0 := Nat.two_pow_pos w
  unfold bufInitEmptyRtProg
  simp only [pure_bind]
  refine Memory.FramedTriple.write_bind_of_mem
    (lt_of_lt_of_le hv.hdrNA_lt_end hfr) h1_fit hNA_mem ?_
  exact Memory.FramedTriple.write
    (lt_of_lt_of_le hv.hdrIA_lt_end hfr) h0_fit hIA_mem ⟨rfl, rfl⟩

/-- Framed specification for `bufInitEmptyRtProg`: writes `nodeAlloc := 1` and `itemAlloc := 0`
inside `rt.hdrSet` at memory cost at most `2`, leaves `s.frontier` unchanged, and establishes
`rt.MemRep emptyBufTrie` whenever `rt.childSet` and `rt.metaSet` hold all zeros initially. -/
theorem bufInitEmptyRtProg_framedTriple {w : ℕ} {rt : BufRt} {s : Memory.State}
    (hv : rt.Valid w) (hfr : rt.inFrontier s.frontier)
    (hzeroC : ∀ a ∈ rt.childSet, s.mem a = 0)
    (hzeroM : ∀ a ∈ rt.metaSet, s.mem a = 0) :
    Memory.FramedTriple w s (bufInitEmptyRtProg rt) 2 rt.hdrSet fun _ t =>
      t.frontier = s.frontier ∧
      t.mem = Function.update (Function.update s.mem (rt.base + rt.hdrNA) 1)
        (rt.base + rt.hdrIA) 0 ∧
      rt.MemRep emptyBufTrie t.mem := by
  refine (bufInitEmptyRtProg_writes_framedTriple hv hfr).mono le_rfl fun _ t ⟨hft, hmem⟩ =>
    ⟨hft, hmem, ?_⟩
  have hne := hv.hhdrNe
  have hna_lt := hv.hhdrNA
  have hia_lt := hv.hhdrIA
  have hcm := hv.hdisjCM
  have hmn := hv.hmaxNodesPos
  have hw_pos := hv.hw_pos
  rw [hmem]
  refine BufRt.memRep_empty hmn ?_ ?_ (fun idx hidx => ?_) ?_
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · exact Function.update_self _ _ _
  · rw [readPacked_update_outside hw_pos hidx (Or.inl (by omega)),
      readPacked_update_outside hw_pos hidx (Or.inl (by omega))]
    exact readPacked_eq_zero_of_zero_range hw_pos hidx fun a h1 h2 => hzeroC a ⟨h1, h2⟩
  · have hm2 : 2 < rt.metaEntries := by
      dsimp only [BufRt.metaEntries]
      omega
    dsimp only [BufRt.rdMeta]
    rw [readPacked_update_outside hw_pos hm2 (Or.inl (by omega)),
      readPacked_update_outside hw_pos hm2 (Or.inl (by omega))]
    exact readPacked_eq_zero_of_zero_range hw_pos hm2 fun a h1 h2 => hzeroM a ⟨h1, h2⟩

section SmokeTests

private example :
    ∃ L : EpochTrieLayout, L.Valid ∧ (L.toBufRt 0).Valid L.w ∧ (L.toBufRt 1).Valid L.w ∧
      (L.toBufRt 0).endAddr ≤ L.endAddr ∧
      Disjoint (L.toBufRt 0).ownedSet (L.toBufRt 1).ownedSet := by
  let N := whpThreshold 1
  let bc := maxTrieNodesWhp 1 N * 2 ^ bCharWhp N * globalPtrBits N
  let bm := 6 * maxTrieNodesWhp 1 N * globalPtrBits N
  let bi := (6 * qEpochWhp N + 6) * globalPtrBits N
  let w := max (N + 1) (5 + 2 * (bc + 3) + 2 * (bm + 3) + 2 * (bi + 3))
  let cw := packedWords (maxTrieNodesWhp 1 N * 2 ^ bCharWhp N) (globalPtrBits N) w
  let mw := packedWords (6 * maxTrieNodesWhp 1 N) (globalPtrBits N) w
  let iw := packedWords (6 * qEpochWhp N + 6) (globalPtrBits N) w
  let L : EpochTrieLayout :=
    { c := 1, w := w, N := N, base := 0, hdrNA0 := 0, hdrIA0 := 1, hdrNA1 := 2, hdrIA1 := 3
      offChild0 := 4, offChild1 := 4 + cw, offMeta0 := 4 + cw + cw
      offMeta1 := 4 + cw + cw + mw, offItems0 := 4 + cw + cw + mw + mw
      offItems1 := 4 + cw + cw + mw + mw + iw }
  have hpw : ∀ n k, packedWords n k w ≤ n * k + 3 := fun n k => by
    dsimp only [packedWords]
    have h1 : (n * k + w - 1) / w ≤ (n * k + w) / w := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (by omega)] at h1
    have h2 : n * k / w ≤ n * k := Nat.div_le_self _ _
    omega
  have hcw : cw ≤ bc + 3 := hpw _ _
  have hmw : mw ≤ bm + 3 := hpw _ _
  have hiw : iw ≤ bi + 3 := hpw _ _
  have hv : L.Valid :=
    { hth := le_rfl
      hN := Nat.lt_trans
        (by
          dsimp only [L]
          omega)
        Nat.lt_two_pow_self
      hhdrNodup := by decide
      hhdrLt := by decide
      hc0_le_c1 := le_rfl
      hc1_le_m0 := le_rfl
      hm0_le_m1 := le_rfl
      hm1_le_i0 := le_rfl
      hi0_le_i1 := le_rfl
      hfitEnd := Nat.lt_trans
        (by
          dsimp only [EpochTrieLayout.endAddr, EpochTrieLayout.itemsWords, L]
          omega)
        Nat.lt_two_pow_self }
  exact ⟨L, hv, EpochTrieLayout.toBufRt_valid hv 0, EpochTrieLayout.toBufRt_valid hv 1,
    EpochTrieLayout.toBufRt_endAddr_le (Nat.le_of_add_right_le hv.hi0_le_i1) 0,
    EpochTrieLayout.toBufRt_disjoint hv (by decide) (by decide) (by decide)⟩

private example :
    let rt : BufRt :=
      { base := 100, w := 16, gBits := 4, bChar := 1, powBChar := 2, maskBChar := 1, cTab := 1
        qEp := 2, maxNodes := 2, offChild := 2, offMeta := 10, offItems := 20, hdrNA := 0
        hdrIA := 1 }
    let m₀ : ℕ → ℕ := Function.update (Function.update (Function.update (fun _ => 0) 150 99)
      100 7) 101 5
    let s₀ : Memory.State := ⟨m₀, 200⟩
    BufInitEmptyPre 16 rt s₀ ∧
      Memory.FramedTriple 16 s₀ (bufInitEmptyRtProg rt) 2 rt.hdrSet fun _ t =>
        t.frontier = 200 ∧ t.mem 100 = 1 ∧ t.mem 101 = 0 ∧ t.mem ≠ s₀.mem ∧
        t.mem 150 = 99 ∧ rt.MemRep emptyBufTrie t.mem ∧
        Memory.FramedTriple 16 t (bufLookupRtProg (rt, 0)) 10 ∅ fun r u =>
          u = t ∧ r = (0, (0, 0)) := by
  intro rt m₀ s₀
  have hv : rt.Valid 16 :=
    ⟨rfl, by decide, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩
  have hfr : rt.inFrontier s₀.frontier := by
    dsimp only [BufRt.inFrontier, BufRt.endAddr, BufRt.itemsEntries, rt, s₀, packedWords]
    decide
  have hpre : BufInitEmptyPre 16 rt s₀ := ⟨by decide, by decide, by decide⟩
  have hinit := bufInitEmptyRtProg_framedTriple hv hfr
    (fun a ⟨h1, h2⟩ => by
      dsimp only [rt, BufRt.childEntries] at h1 h2
      have hpw : packedWords (2 * 2) 4 16 = 3 := by decide
      rw [hpw] at h2
      simp only [s₀, m₀, Function.update_of_ne (show a ≠ 101 by omega),
        Function.update_of_ne (show a ≠ 100 by omega),
        Function.update_of_ne (show a ≠ 150 by omega)])
    (fun a ⟨h1, h2⟩ => by
      dsimp only [rt, BufRt.metaEntries] at h1 h2
      have hpw : packedWords (6 * 2) 4 16 = 5 := by decide
      rw [hpw] at h2
      simp only [s₀, m₀, Function.update_of_ne (show a ≠ 101 by omega),
        Function.update_of_ne (show a ≠ 100 by omega),
        Function.update_of_ne (show a ≠ 150 by omega)])
  refine ⟨hpre, hinit.mono le_rfl ?_⟩
  rintro _ t ⟨htfr, htm, hrep⟩
  change t.mem = Function.update (Function.update s₀.mem 100 1) 101 0 at htm
  have h100 : t.mem 100 = 1 := by
    rw [htm, Function.update_of_ne (by decide), Function.update_self]
  have h101 : t.mem 101 = 0 := by
    rw [htm, Function.update_self]
  have hne : t.mem ≠ s₀.mem := fun heq => by
    have hEq100 := congrFun heq 100
    dsimp only [s₀, m₀] at hEq100
    rw [h100, Function.update_of_ne (by decide), Function.update_self] at hEq100
    omega
  have h150 : t.mem 150 = 99 := by
    rw [htm, Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    dsimp only [s₀, m₀]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
  have hlk := bufLookupRtProg_framedTriple (rKey := 0) hv (htfr.symm ▸ hfr) hrep
    (validBufTrie_empty 1 1)
  have hnone : bufLookup rt.cTab rt.bChar emptyBufTrie 0 = none :=
    (validBufTrie_empty 1 1).lookup_eq (rKey := 0) (by decide)
  rw [hnone] at hlk
  exact ⟨htfr, h100, h101, hne, h150, hrep, hlk⟩

end SmokeTests

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
