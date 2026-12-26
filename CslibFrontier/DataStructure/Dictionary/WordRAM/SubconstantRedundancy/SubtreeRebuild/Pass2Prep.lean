/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Regions
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecSteps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadix
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.NextPrevMerge
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.TwoPass
import CslibFrontier.Tactic.StrideOmega

/-!
# Pass-2 Slot-Code Sort, Conflict Merge, and Active Low-Value Relocation

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5). Provides the two `TreeMemRep`-free, Pass-1-independent
Word-RAM stages that prepare and execute Pass 2's in-place relocation of `valLowBitsOf h`-bit
payload slices during a canonical subtree rebuild at level `1 ≤ lvl0 ≤ depth`, each paired with a
uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) and a `Memory.FramedTriple`
specification:

1. `pass2SortMergeProg` (pre-forest, requiring only `U ≤ 2 ^ w` and a `forestBitOffOf P` frontier):
   reads the `len` old slot codes from item-buffer field `f4` and new slot codes from field `f1`,
   packs and 4-pass radix-sorts each `(code, idx)` stream (`3 * qB`-bit key, `qB`-bit index, where
   `qB = P.idBits lvl0 / 4`) back to back inside `[workRadixArrOffOf P, workRadixTmpOffOf P)` via
   `LeafSort.fillCodePairsProg` and `LeafSort.pairRadixSortProg`, and runs
   `ValPerm.buildNextPrevMergeProg` to populate the `1`-based `next` and `prev` conflict-pointer
   arrays at `workBucketCntOffOf P` and `workRootOverflowCntOffOf P` in at most
   `80 * 2 ^ qB + 268 * len` memory calls.
2. `pass2RelocateProg` (active relocation under `U ≤ 2 ^ w` and `V ≤ 2 ^ w`): assembles
   `mkCanonicalSlotDecodeCfg` via `SubtreeHarvest.buildSlotDecodeCfgGenProg`, invokes
   `pass2SortMergeProg`, and executes `ValPerm.twoPassValPermProg` with the `len`-bit `done`
   bitmap placed at `workRKeysOffOf P` in at most `48 + 80 * 2 ^ qB + 886 * len` memory calls. It
   relocates every item's `valLowBitsOf h`-bit payload (using `freshValLow` for the fresh-insert
   sentinel `oldCode i = 0`) while stating its frame as `ModifiesStore` over `Layout.coreLayout`
   (preserving every untouched `CoreRegion`, including metadata, `items`, `rootPref`, `bridgeSeed`,
   `rootOverflowSlots`, `rootMeta`, `rootPoolDir`, `guard`, and every `valStore` bit outside the
   target slots), alongside the external strict-ancestor slot table and slot-code decoding.

## Main definitions

* `SubtreeRebuild.Pass2WorkOffs`, `SubtreeRebuild.encPass2WorkOffs`,
  `SubtreeRebuild.Pass2WorkOffs.ofLayout`: `5`-word workspace offset record
  `(arrOff, tmpOff, cntOff, nextOff, prevOff)`, its faithful register encoding, and its
  `TreeLayout` projection.
* `SubtreeRebuild.Pass2SortMergeEnv`, `SubtreeRebuild.encPass2SortMergeEnv`,
  `SubtreeRebuild.canonicalPass2SortMergeEnv`: `13`-word sort-and-merge environment, its faithful
  register encoding, and its canonical projection.
* `SubtreeRebuild.pass2SortMergeProg`, `SubtreeRebuild.Pass2SortMergePre`,
  `SubtreeRebuild.pass2SortMergeFootprint`, `SubtreeRebuild.Pass2SortMergePost`: pre-forest
  slot-code sort and conflict-pointer merge program, its non-exposed safety domain, its
  `CoreRegion` footprint, and its postcondition record.
* `SubtreeRebuild.Pass2RelocateInput`, `SubtreeRebuild.encPass2RelocateInput`,
  `SubtreeRebuild.Pass2RelocateInput.ofLayout`: `36`-word active Pass-2 input record bundling
  `BuildSlotDecodeInput`, `Pass2WorkOffs`, and `(itemsBitOff, doneOff, len, freshValLow)`, its
  faithful register encoding, and its `TreeLayout` projection.
* `SubtreeRebuild.pass2Footprint`: `CoreRegion` footprint of `pass2RelocateProg`, covering the six
  pre-forest scratch regions and the target bit set inside `CoreRegion.valStore`.
* `SubtreeRebuild.pass2RelocateProg`, `SubtreeRebuild.Pass2RelocatePre`,
  `SubtreeRebuild.Pass2RelocatePost`: active Pass-2 low-value relocation program, its non-exposed
  safety domain, and its postcondition record.

## Main results

* `SubtreeRebuild.realizesBounded_pass2SortMerge`, `SubtreeRebuild.pass2SortMerge_canonical_spec`:
  uniform frontier-bounded `RealizesBounded .exact` certificate (`work = 0`) and pre-forest
  `Memory.FramedTriple` (`≤ 80 * 2 ^ qB + 268 * len` calls) for `pass2SortMergeProg`.
* `SubtreeRebuild.realizesBounded_pass2Relocate`, `SubtreeRebuild.pass2Relocate_canonical_spec`:
  uniform frontier-bounded `RealizesBounded .exact` certificate (`work = 0`) and canonical
  `Memory.FramedTriple` (`≤ 48 + 80 * 2 ^ qB + 886 * len` calls) for `pass2RelocateProg`.

## Implementation notes

Both canonical specifications accept the independent weak bounds `len ≤ workMaxSubtreeItems P` and
`len ≤ 2 ^ (P.idBits lvl0 / 4)` (including `len = 0`), because item indices `k < len` need only
`k < 2 ^ qB` while `1`-based pointers and radix bucket counts use `ptrBitsOf P`. The shared
strided pair-fill loop `LeafSort.fillCodePairsProg` reads each item's single `f4` or `f1` field
directly via `readBitsAtGenProg` (`10` calls per item) rather than decoding all six `ItemTuple`
fields, and `pass2RelocateProg` reuses `SubtreeHarvest.buildSlotDecodeCfgGenProg` directly rather
than duplicating a narrow `SlotDecodeCfg` builder. Both `Pass2SortMergePre` and `Pass2RelocatePre`
(and their programs) are non-exposed and discharged by the canonical specifications. Two closing
unconditional `private example`s built from `SubtreeHarvest.exists_canonical_desc_witness` at the
weak boundary `U = V = 2 ^ w` and `lvl0 = 2` (`1 ≤ valLowBitsOf h`) exercise
`pass2SortMerge_canonical_spec` (both `len = 0` and a `len = 2` overlapping open path checking
matched and unmatched `next`/`prev` entries) and `pass2Relocate_canonical_spec` (the same `len = 2`
open path with a fresh-insert sentinel `0` writing `0` into leaf slot `0` and shifting leaf slot
`0`'s prior value `1` into leaf slot `1`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Workspace Offsets and Strided Code-Pair Fill-and-Sort -/

/-- Five-word record of pre-forest workspace bit offsets shared by `pass2SortMergeProg` and
`pass2RelocateProg`. -/
structure Pass2WorkOffs where
  /-- Bit offset of the primary radix-sort pair array (`workRadixArrOffOf`). -/
  arrOff : ℕ
  /-- Bit offset of the auxiliary radix-sort ping-pong array (`workRadixTmpOffOf`). -/
  tmpOff : ℕ
  /-- Bit offset of the radix-sort bucket-counter array (`workRadixCntOffOf`). -/
  cntOff : ℕ
  /-- Bit offset of the `next` conflict-pointer array (`workBucketCntOffOf`). -/
  nextOff : ℕ
  /-- Bit offset of the `prev` conflict-pointer array (`workRootOverflowCntOffOf`). -/
  prevOff : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `Pass2WorkOffs`. -/
word_enc_structure encPass2WorkOffs : Pass2WorkOffs where
  arrOff : wordWords, tmpOff : wordWords, cntOff : wordWords,
  nextOff : wordWords, prevOff : wordWords

instance : WordEncoding Pass2WorkOffs := ⟨5, encPass2WorkOffs⟩

/-- Project the five Pass-2 sort-and-merge workspace bit offsets from `tl`. -/
@[expose] def Pass2WorkOffs.ofLayout (tl : TreeLayout) : Pass2WorkOffs where
  arrOff := tl.wl.workRadixArrOff
  tmpOff := tl.wl.workRadixTmpOff
  cntOff := tl.wl.workRadixCntOff
  nextOff := tl.wl.workBucketCntOff
  prevOff := tl.wl.workRootOverflowCntOff

private def fillAndSortCodesProg (e : FillCodeSortEnv) : Memory.Prog Unit := do
  fillCodePairsProg e
  pairRadixSortProg e.re

private def FillAndSortCodesPre (w : ℕ) (e : FillCodeSortEnv) (s : Memory.State) : Prop :=
  FillCodePairsPre w e s ∧
  PairRadixSortPre w e.re ((Memory.spec 0).clientState s (fillCodePairsProg e))

private theorem realizesBounded_fillAndSortCodes :
    RealizesBounded .exact fillAndSortCodesProg WordEncoding.encode WordEncoding.encode
      FillAndSortCodesPre (fun _ _ => 0) := by
  realize [realizesBounded_fillCodePairs, realizesBounded_pairRadixSort]
  all_goals
    obtain ⟨hfill, hsort⟩ := h
    first | exact hfill | exact hsort

private theorem fillAndSortCodes_spec {w tb : ℕ} {e : FillCodeSortEnv} {s₀ : Memory.State}
    {codeFn : Fin e.re.len → ℕ}
    (hrv : PairRadixValid w tb e.re s₀) (hwf₀ : Memory.WellFormed w s₀)
    (hsb_pos : 1 ≤ e.srcBits) (hsb_w : e.srcBits ≤ w) (hlen_v : e.re.len ≤ 2 ^ e.re.valBits)
    (hcnt_src : e.re.cntBitOff + 2 ^ e.re.radBits * e.re.cntBits ≤ e.srcBitOff)
    (hsrc_tb : e.srcBitOff + stridedSpan e.re.len e.srcBits e.srcStride ≤ tb)
    (hread : ∀ k : Fin e.re.len,
      readBitsAt e.re.streamBase (e.srcBitOff + k.val * e.srcStride) e.srcBits w s₀.mem = codeFn k)
    (hcode_lt : ∀ k : Fin e.re.len, codeFn k < 2 ^ e.re.keyBits)
    (hinj : Function.Injective codeFn) :
    FillAndSortCodesPre w e s₀ ∧
    Memory.FramedTriple w s₀ (fillAndSortCodesProg e) (40 * 2 ^ e.re.radBits + 114 * e.re.len)
      (Set.Ico e.re.streamBase (e.re.streamBase + packedWords tb 1 w)) fun () s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∃ τ : Fin e.re.len → Fin e.re.len,
        StrictMono (fun a => codeFn (τ a)) ∧
        ∀ a : Fin e.re.len,
          readPairAt e.re.streamBase e.re.arrBitOff e.re.keyBits e.re.valBits w s'.mem a.val =
            (codeFn (τ a), (τ a).val)) ∧
      (∀ off wd,
        (off + wd ≤ e.re.arrBitOff ∨ e.re.cntBitOff + 2 ^ e.re.radBits * e.re.cntBits ≤ off) →
        readBitsAt e.re.streamBase off wd w s'.mem =
          readBitsAt e.re.streamBase off wd w s₀.mem) := by
  have hat := hrv.arr_le_tmp
  have htc := hrv.tmp_le_cnt
  obtain ⟨hf_pre, hf_ft⟩ := fillCodePairs_spec hrv hwf₀ hsb_w hlen_v (by omega)
    (fun k hk => by
      rw [stridedSpan, ite_eq_right (by omega : e.re.len ≠ 0)] at hsrc_tb
      stride_omega) hread hcode_lt
  obtain ⟨⟨⟩, s₁, -, hs₁, hf_eq, -, hfr₁, hwf₁, hpack, hout₁⟩ := hf_ft.exists_eq
  obtain ⟨hr_pre, hr_ft⟩ := pairRadixSort_spec (hrv.of_frontier hfr₁.symm.le) hwf₁
    (fun i => (codeFn i, i.val)) hpack
  obtain ⟨⟨⟩, s₂, -, -, hr_eq, -, hfr₂, hwf₂, ⟨τ, hmem, hsort⟩, hout₂⟩ := hr_ft.exists_eq
  clear hf_ft hr_ft
  refine ⟨⟨hf_pre, hs₁.symm ▸ hr_pre⟩, ?_⟩
  unfold fillAndSortCodesProg
  framed_walk
  refine ⟨hfr₂.trans hfr₁, hwf₂, ⟨τ, fun a b hab => ?_, hmem⟩,
    fun o wd hd => (hout₂ o wd hd).trans (hout₁ o wd (by omega))⟩
  exact lt_of_le_of_ne (hsort a b hab.le) fun heq => hab.ne (τ.injective (hinj heq))

/-! ## Section 2: Canonical Pass-2 Workspace Geometry and Active-Code Bounds -/

variable {U V n R p_min q_min p_max q_max : ℕ}

private structure Pass2WorkGeom (P : TreeSchedule) (w lvl0 len : ℕ) : Prop where
  qB_pos : 1 ≤ P.idBits lvl0 / 4
  four_qB_le_w : 4 * (P.idBits lvl0 / 4) ≤ w
  pb_pos : 1 ≤ ptrBitsOf P
  pb_le_w : ptrBitsOf P ≤ w
  len_lt_pb : len < 2 ^ ptrBitsOf P
  new_end_le_tmp : workRadixArrOffOf P + len * (3 * (P.idBits lvl0 / 4) + P.idBits lvl0 / 4) +
    len * (3 * (P.idBits lvl0 / 4) + P.idBits lvl0 / 4) ≤ workRadixTmpOffOf P
  tmp_end_le_cnt : workRadixTmpOffOf P +
    len * (3 * (P.idBits lvl0 / 4) + P.idBits lvl0 / 4) ≤ workRadixCntOffOf P
  cnt_end_le_items : workRadixCntOffOf P + 2 ^ (P.idBits lvl0 / 4) * ptrBitsOf P ≤
    workSubtreeItemsOffOf P
  old_span_le_bc : workSubtreeItemsOffOf P + 4 * descFieldBits P +
    stridedSpan len (descFieldBits P) (6 * descFieldBits P + 1) ≤ workBucketCntOffOf P
  next_end_le_pref : workBucketCntOffOf P + len * ptrBitsOf P ≤ workRootPrefOffOf P
  prev_end_le_ext : workRootOverflowCntOffOf P + len * ptrBitsOf P ≤ workRootOverflowSlotsOffOf P
  done_end_le_fbo : workRKeysOffOf P + len ≤ forestBitOffOf P
  fits_three_len : Fits w (3 * len)
  fits_six : Fits w 6
  fits_newOff : Fits w (workRadixArrOffOf P + len * (3 * (P.idBits lvl0 / 4) + P.idBits lvl0 / 4))
  fits_oldSrc : Fits w (workSubtreeItemsOffOf P + 4 * descFieldBits P)

private theorem canonical_pass2_workGeom {w lvl0 len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (h1 : 1 ≤ lvl0) (hℓ₀ : lvl0 ≤ (canonicalSchedule h).depth)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    Pass2WorkGeom (canonicalSchedule h) w lvl0 len := by
  set P := canonicalSchedule h
  set qB := P.idBits lvl0 / 4
  set fb := descFieldBits P
  have ctx := canonical_preForest_ctx h hU
  have hfb1 : 1 ≤ fb := ctx.fb_pos
  have hfbw : fb ≤ w := ctx.fb_le_w
  have hst_fit : Fits w (6 * fb + 1) := ctx.fits_stride
  have hfit_fbo : Fits w (forestBitOffOf P) := ctx.fit_fbo
  have hbc_fbo : workBucketCntOffOf P ≤ forestBitOffOf P := ctx.bc_le_fbo
  obtain ⟨hpb1, hpbw⟩ := canonical_ptrBits_bounds h hU
  have hd_lt := (canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀).depth_succ_lt
  have hq_pos : 1 ≤ qB := Nat.pos_of_ne_zero fun h0 => by
    change P.depth + 1 < 2 ^ qB at hd_lt
    rw [h0, pow_zero] at hd_lt
    omega
  have hid_fb : P.idBits lvl0 ≤ fb := (canonical_idBits_le_descFieldBits h h1 hℓ₀).2
  have hid_1 : P.idBits lvl0 ≤ P.idBits 1 := idBits_anti_of_le P le_rfl h1 hℓ₀
  have h4q : 3 * qB + qB ≤ P.idBits 1 := by omega
  have htwo : len * (3 * qB + qB) + len * (3 * qB + qB) ≤
      workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) := by
    rw [Nat.mul_add (workMaxSubtreeItems P)]
    exact Nat.add_le_add (Nat.mul_le_mul hlen h4q)
      (Nat.mul_le_mul hlen (h4q.trans (canonical_idBits_one_le_ptrBits h)))
  have hne : workRadixArrOffOf P + len * (3 * qB + qB) + len * (3 * qB + qB) ≤
      workRadixTmpOffOf P := (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left htwo _)
  have htc : workRadixTmpOffOf P + len * (3 * qB + qB) ≤ workRadixCntOffOf P :=
    Nat.add_le_add_left ((Nat.le_add_right _ _).trans htwo) _
  have hq_rad : qB ≤ maxRadBitsOf P := by
    dsimp only [maxRadBitsOf]
    omega
  have hci : workRadixCntOffOf P + 2 ^ qB * ptrBitsOf P ≤ workSubtreeItemsOffOf P :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos hq_rad)) _
  have hwm2 : 2 * workMaxSubtreeItems P ≤ P.numNodes 1 :=
    canonical_two_mul_workMax_le_numNodes_one h
  have hlen_n1 : len ≤ P.numNodes 1 := by omega
  have hlen_b : workSubtreeItemsOffOf P + len * (6 * fb + 1) ≤ workBucketCntOffOf P :=
    workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hlen
  have h1_b : workSubtreeItemsOffOf P + (6 * fb + 1) ≤ workBucketCntOffOf P := by
    simpa only [Nat.one_mul] using workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P ctx.wm_pos
  have h3m : 3 * len ≤ len * (6 * fb + 1) :=
    (Nat.mul_comm 3 len).le.trans (Nat.mul_le_mul_left len (by omega))
  have h4qw : 4 * qB ≤ w := by omega
  have hno : Fits w (workRadixArrOffOf P + len * (3 * qB + qB)) := by fits
  have hos : Fits w (workSubtreeItemsOffOf P + 4 * fb) := by fits
  refine ⟨hq_pos, h4qw, hpb1, hpbw,
    hlen.trans_lt (canonical_workMax_lt_two_pow_ptrBits h), hne, htc, hci, ?_,
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (hlen.trans (Nat.le_max_right _ _))) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen_n1) _,
    Nat.add_le_add_left (hlen_n1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _,
    by fits, by fits, hno, hos⟩
  change workSubtreeItemsOffOf P + 4 * fb + stridedSpan len fb (6 * fb + 1) ≤ workBucketCntOffOf P
  dsimp only [stridedSpan]
  split_ifs with h0
  · omega
  · stride_omega

private theorem Pass2WorkGeom.radix_valid {P : TreeSchedule} {w lvl0 len sb arrOff : ℕ}
    {s : Memory.State} (hg : Pass2WorkGeom P w lvl0 len) (hfit : Fits w (forestBitOffOf P))
    (hbc : workBucketCntOffOf P ≤ forestBitOffOf P)
    (harr : arrOff + len * (3 * (P.idBits lvl0 / 4) + P.idBits lvl0 / 4) ≤ workRadixTmpOffOf P)
    (hfr : sb + packedWords (forestBitOffOf P) 1 w ≤ s.frontier) :
    let qB := P.idBits lvl0 / 4
    PairRadixValid w (forestBitOffOf P)
      ⟨w, sb, len, 3 * qB, qB, qB, ptrBitsOf P, arrOff, workRadixTmpOffOf P, workRadixCntOffOf P⟩
      s := by
  have h4 := hg.four_qB_le_w
  have hci := hg.cnt_end_le_items
  have hsp := hg.old_span_le_bc
  refine ⟨rfl, ?_, ?_, ?_, hg.pb_pos, hg.pb_le_w, hg.len_lt_pb,
    harr, hg.tmp_end_le_cnt, ?_, hfit, hfr⟩ <;> dsimp only <;> omega

private theorem Pass2WorkGeom.new_span_le_bc {P : TreeSchedule} {w lvl0 len : ℕ}
    (hg : Pass2WorkGeom P w lvl0 len) :
    workSubtreeItemsOffOf P + descFieldBits P +
      stridedSpan len (descFieldBits P) (6 * descFieldBits P + 1) ≤ workBucketCntOffOf P :=
  (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) _) _).trans hg.old_span_le_bc

private theorem canonicalActiveCode_lt_and_pos {lvl0 count1 extLen code : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ lvl0) (hℓ₀ : lvl0 ≤ (canonicalSchedule h).depth)
    (hcnt1 : count1 ≤ (canonicalSchedule h).tableCap 1)
    (hext : extLen ≤ 2 * (canonicalSchedule h).delta lvl0 + 2)
    (hc : CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits lvl0 / 4)
      lvl0 count1 extLen code) :
    let qB := (canonicalSchedule h).idBits lvl0 / 4
    code < 2 ^ (3 * qB) ∧ 1 ≤ slotCodeLevel qB code := by
  intro qB
  obtain ⟨hd1, hsc, htc, hln, h2d, -⟩ := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  have hd1' : (canonicalSchedule h).depth + 1 < 2 ^ qB := hd1
  have hpack : ∀ {ℓ r s}, 1 ≤ ℓ → ℓ < 2 ^ qB → r < 2 ^ qB → s < 2 ^ qB →
      packSlotCode qB ℓ r s < 2 ^ (3 * qB) ∧ 1 ≤ slotCodeLevel qB (packSlotCode qB ℓ r s) := by
    intro ℓ r s hℓ1 hℓq hrq hsq
    obtain ⟨-, -, hlv⟩ := slotCode_packSlotCode (ℓ := ℓ) hrq hsq
    exact ⟨packSlotCode_lt hℓq hrq hsq, hlv.symm ▸ hℓ1⟩
  have h0q : 0 < 2 ^ qB := Nat.two_pow_pos qB
  have hd2 : 2 ≤ (canonicalSchedule h).depth := (canonicalSchedule h).two_le_depth
  rcases hc with ⟨hl1, s, hs, rfl⟩ | ⟨ℓ, r, s, h2, h0, hlt, hr, hs, rfl⟩ |
      ⟨r, s, hr, hs, rfl⟩ | ⟨-, idx, hidx, rfl⟩
  · exact hpack le_rfl (by omega) h0q
      ((hs.trans_le hcnt1).trans (htc 1 (by omega) hd2))
  · exact hpack (by omega) (by omega) (hr.trans (hsc ℓ h0 hlt.le)) (hs.trans (htc ℓ h0 hlt))
  · exact hpack (by omega) (by omega) (hr.trans (hsc _ hℓ₀ le_rfl)) (hs.trans hln)
  · exact hpack (by omega) hd1' h0q ((hidx.trans_le hext).trans h2d)

private theorem read_strided_itemField (buf : ItemBufEnv) (off k : ℕ) (mem : ℕ → ℕ) :
    readBitsAt buf.streamBase (buf.itemsBitOff + off + k * buf.stride) buf.fieldBits buf.w mem =
      readBitsAt buf.streamBase (itemSlotBitOff buf k + off) buf.fieldBits buf.w mem := by
  rw [itemSlotBitOff, Nat.add_right_comm]

/-! ## Section 3: Pre-Forest Slot-Code Sort and Conflict-Pointer Merge -/

/-- Thirteen-word runtime environment for `pass2SortMergeProg`. -/
structure Pass2SortMergeEnv where
  /-- Five pre-forest workspace bit offsets (`5` words). -/
  work : Pass2WorkOffs
  /-- Packed subtree-item buffer descriptor (`5` words). -/
  buf : ItemBufEnv
  /-- Number of items `len` in the buffer prefix. -/
  len : ℕ
  /-- Slot-code component and radix-digit bit width `qB = idBits lvl0 / 4`. -/
  qB : ℕ
  /-- Pointer and radix-counter bit width `ptrBitsOf P`. -/
  ptrBits : ℕ
  deriving DecidableEq

/-- Faithful `13`-word register encoding of `Pass2SortMergeEnv`. -/
word_enc_structure encPass2SortMergeEnv : Pass2SortMergeEnv where
  work : encPass2WorkOffs, buf : encItemBufEnv,
  len : wordWords, qB : wordWords, ptrBits : wordWords

instance : WordEncoding Pass2SortMergeEnv := ⟨13, encPass2SortMergeEnv⟩

/-- Canonical `Pass2SortMergeEnv` for `len` items at subtree root level `lvl0`. -/
@[expose] def canonicalPass2SortMergeEnv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base lvl0 len : ℕ) : Pass2SortMergeEnv where
  work := Pass2WorkOffs.ofLayout (canonicalTreeLayout h w base)
  buf := canonicalItemBuf h w base
  len := len
  qB := (canonicalSchedule h).idBits lvl0 / 4
  ptrBits := ptrBitsOf (canonicalSchedule h)

private abbrev Pass2SortMergeEnv.sortEnv (e : Pass2SortMergeEnv) (srcOff arrOff : ℕ) :
    FillCodeSortEnv :=
  ⟨srcOff, e.buf.fieldBits, e.buf.stride,
    ⟨e.buf.w, e.buf.streamBase, e.len, 3 * e.qB, e.qB, e.qB, e.ptrBits,
      arrOff, e.work.tmpOff, e.work.cntOff⟩⟩

private abbrev Pass2SortMergeEnv.mergeEnv (e : Pass2SortMergeEnv) : NextPrevMergeEnv :=
  ⟨e.buf.w, e.buf.streamBase, e.len, 3 * e.qB, e.qB, e.ptrBits, e.work.arrOff,
    e.work.arrOff + e.len * (3 * e.qB + e.qB), e.work.nextOff, e.work.prevOff⟩

/-- Sort old slot codes (item field `f4`) and new slot codes (item field `f1`) back to back inside
`e.work.arrOff`, then merge them into `1`-based `next` and `prev` conflict-pointer arrays at
`e.work.nextOff` and `e.work.prevOff`. -/
def pass2SortMergeProg (e : Pass2SortMergeEnv) : Memory.Prog Unit := do
  let kB := 3 * e.qB
  let newOff := e.work.arrOff + e.len * (kB + e.qB)
  fillAndSortCodesProg
    { srcBitOff := e.buf.itemsBitOff + 4 * e.buf.fieldBits
      srcBits := e.buf.fieldBits
      srcStride := e.buf.stride
      re := ⟨e.buf.w, e.buf.streamBase, e.len, kB, e.qB, e.qB, e.ptrBits,
        e.work.arrOff, e.work.tmpOff, e.work.cntOff⟩ }
  fillAndSortCodesProg
    { srcBitOff := e.buf.itemsBitOff + e.buf.fieldBits
      srcBits := e.buf.fieldBits
      srcStride := e.buf.stride
      re := ⟨e.buf.w, e.buf.streamBase, e.len, kB, e.qB, e.qB, e.ptrBits,
        newOff, e.work.tmpOff, e.work.cntOff⟩ }
  buildNextPrevMergeProg
    { w := e.buf.w, streamBase := e.buf.streamBase, len := e.len, keyBits := kB,
      idxBits := e.qB, ptrBits := e.ptrBits, oldSortBitOff := e.work.arrOff,
      newSortBitOff := newOff, nextBitOff := e.work.nextOff, prevBitOff := e.work.prevOff }

private def Pass2SortMergePreBody (w : ℕ) (e : Pass2SortMergeEnv) (s : Memory.State) : Prop :=
  let se₀ := e.sortEnv (e.buf.itemsBitOff + 4 * e.buf.fieldBits) e.work.arrOff
  let se₁ := e.sortEnv (e.buf.itemsBitOff + e.buf.fieldBits)
    (e.work.arrOff + e.len * (3 * e.qB + e.qB))
  let s₁ := (Memory.spec 0).clientState s (fillAndSortCodesProg se₀)
  let s₂ := (Memory.spec 0).clientState s₁ (fillAndSortCodesProg se₁)
  Fits w 4 ∧ Fits w (4 * e.qB) ∧ Fits w (e.work.arrOff + e.len * (3 * e.qB + e.qB)) ∧
    Fits w (e.buf.itemsBitOff + 4 * e.buf.fieldBits) ∧
    FillAndSortCodesPre w se₀ s ∧ FillAndSortCodesPre w se₁ s₁ ∧ NextPrevMergePre w e.mergeEnv s₂

/-- Non-exposed safety domain for `pass2SortMergeProg`, discharged by
`pass2SortMerge_canonical_spec`. -/
def Pass2SortMergePre (w : ℕ) (e : Pass2SortMergeEnv) (s : Memory.State) : Prop :=
  Pass2SortMergePreBody w e s

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` certificate (`work = 0`) for
`pass2SortMergeProg`. -/
theorem realizesBounded_pass2SortMerge :
    RealizesBounded .exact pass2SortMergeProg WordEncoding.encode WordEncoding.encode
      Pass2SortMergePre (fun _ _ => 0) := by
  realize [realizesBounded_fillAndSortCodes, realizesBounded_buildNextPrevMerge]
  all_goals
    obtain ⟨h4, h4q, hno, hos, hold, hnew, hmerge⟩ := h
    first | exact hold | exact hnew | exact hmerge | fits

/-- `CoreRegion` footprint of `pass2SortMergeProg`: the three radix-sort scratch regions together
with `bucketCnt` (`next`) and `rootOverflowCnt` (`prev`). -/
@[expose] def pass2SortMergeFootprint : StoreFootprint CoreRegion :=
  StoreFootprint.only {.workRadixArr, .workRadixTmp, .workRadixCnt, .bucketCnt, .rootOverflowCnt}

/-- Postcondition record of `pass2SortMerge_canonical_spec`: preserves frontier and
well-formedness, populates `1`-based `next` and `prev` conflict pointers at `workBucketCntOffOf P`
and `workRootOverflowCntOffOf P`, and modifies only `pass2SortMergeFootprint` in `coreLayout`. -/
structure Pass2SortMergePost (h : ValidRegime U V n R p_min q_min p_max q_max) (w base len : ℕ)
    (oldCode newCode : Fin len → ℕ) (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Matching slot codes `newCode i = oldCode j` record `next[i] = j + 1` and
  `prev[j] = i + 1`. -/
  match_eq :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    ∀ i j : Fin len, newCode i = oldCode j →
      readBitsAt sb (workBucketCntOffOf P + i.val * ptrBitsOf P) (ptrBitsOf P) w s'.mem =
        j.val + 1 ∧
      readBitsAt sb (workRootOverflowCntOffOf P + j.val * ptrBitsOf P) (ptrBitsOf P) w s'.mem =
        i.val + 1
  /-- Items whose `newCode` matches no `oldCode` record `next[i] = 0`. -/
  next_zero :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    ∀ i : Fin len, (∀ j : Fin len, newCode i ≠ oldCode j) →
      readBitsAt sb (workBucketCntOffOf P + i.val * ptrBitsOf P) (ptrBitsOf P) w s'.mem = 0
  /-- Items whose `oldCode` matches no `newCode` record `prev[j] = 0`. -/
  prev_zero :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    ∀ j : Fin len, (∀ i : Fin len, newCode i ≠ oldCode j) →
      readBitsAt sb (workRootOverflowCntOffOf P + j.val * ptrBitsOf P) (ptrBitsOf P) w s'.mem = 0
  /-- Every `CoreRegion` bit outside `pass2SortMergeFootprint` is preserved under
  `s₀.frontier`. -/
  frame :
    ModifiesStore pass2SortMergeFootprint
      ((coreLayout h w base).get (ofMemStore w s₀.frontier s₀.mem))
      ((coreLayout h w base).get (ofMemStore w s₀.frontier s'.mem))

/-- Canonical pre-forest safety precondition and `Memory.FramedTriple`
(`cost ≤ 80 * 2 ^ qB + 268 * len`) for `pass2SortMergeProg` under `U ≤ 2 ^ w` alone. -/
theorem pass2SortMerge_canonical_spec {w base lvl0 len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {oldCode newCode : Fin len → ℕ} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hwf₀ : Memory.WellFormed w s₀)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier)
    (h1 : 1 ≤ lvl0) (hℓ₀ : lvl0 ≤ (canonicalSchedule h).depth)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hlen_qb : len ≤ 2 ^ ((canonicalSchedule h).idBits lvl0 / 4))
    (hold_eq : ∀ k : Fin len,
      (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f4 = oldCode k)
    (hnew_eq : ∀ k : Fin len,
      (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f1 = newCode k)
    (hold_lt : ∀ k : Fin len, oldCode k < 2 ^ (3 * ((canonicalSchedule h).idBits lvl0 / 4)))
    (hnew_lt : ∀ k : Fin len, newCode k < 2 ^ (3 * ((canonicalSchedule h).idBits lvl0 / 4)))
    (hold_inj : Function.Injective oldCode) (hnew_inj : Function.Injective newCode) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    let e := canonicalPass2SortMergeEnv h w base lvl0 len
    Pass2SortMergePre w e s₀ ∧
      Memory.FramedTriple w s₀ (pass2SortMergeProg e)
        (80 * 2 ^ (P.idBits lvl0 / 4) + 268 * len)
        (Set.Ico sb (sb + packedWords (forestBitOffOf P) 1 w))
        fun () s' => Pass2SortMergePost h w base len oldCode newCode s₀ s' := by
  intro P sb e
  set qB := P.idBits lvl0 / 4
  have ctx := canonical_preForest_ctx h hU
  have hg : Pass2WorkGeom P w lvl0 len := canonical_pass2_workGeom h hU h1 hℓ₀ hlen
  have ⟨hq1, h4qw, hpb1, hpbw, hlp, hne, htc, hci, hsp, hnx, hpr, hdf, _, h6, hnf, hof⟩ := hg
  have hc {i j} := coreStreamCut_mono (i := i) (j := j) h
  have hpp : workRootPrefOffOf P ≤ workRootOverflowCntOffOf P := hc (by decide : 18 ≤ 20)
  have her : workRootOverflowSlotsOffOf P ≤ workRKeysOffOf P := hc (by decide : 21 ≤ 22)
  obtain ⟨hp0, hft0⟩ := fillAndSortCodes_spec
    (e := e.sortEnv (e.buf.itemsBitOff + 4 * e.buf.fieldBits) e.work.arrOff)
    (hg.radix_valid ctx.fit_fbo ctx.bc_le_fbo ((Nat.le_add_right _ _).trans hne) hfr) hwf₀
    ctx.fb_pos ctx.fb_le_w hlen_qb (hci.trans (Nat.le_add_right _ _)) (hsp.trans ctx.bc_le_fbo)
    (fun k => (read_strided_itemField e.buf _ k.val s₀.mem).trans (hold_eq k)) hold_lt hold_inj
  obtain ⟨⟨⟩, s₁, -, hs₁, heq0, hmod0, hfr₁, hwf₁, ⟨τ₀, hso, hm0⟩, ho0⟩ := hft0.exists_eq
  obtain ⟨hp1, hft1⟩ := fillAndSortCodes_spec (e := e.sortEnv (e.buf.itemsBitOff + e.buf.fieldBits)
      (e.work.arrOff + e.len * (3 * e.qB + e.qB)))
    (hg.radix_valid ctx.fit_fbo ctx.bc_le_fbo hne (hfr₁.symm ▸ hfr)) hwf₁ ctx.fb_pos ctx.fb_le_w
    hlen_qb (hci.trans (Nat.le_add_right _ _)) (hg.new_span_le_bc.trans ctx.bc_le_fbo)
    (fun k => (read_strided_itemField e.buf _ k.val s₁.mem).trans ((ho0 _ _ (Or.inr (hci.trans
      ((Nat.le_add_right (workSubtreeItemsOffOf P) _).trans (Nat.le_add_right _ _))))).trans
      (hnew_eq k))) hnew_lt hnew_inj
  obtain ⟨⟨⟩, s₂, -, hs₂, heq1, hmod1, hfr₂, hwf₂, ⟨τ₁, hsn, hm1⟩, ho1⟩ := hft1.exists_eq
  have hml : NextPrevMergeLayout w (forestBitOffOf P) ⟨w, sb, len, 3 * qB, qB, ptrBitsOf P,
      workRadixArrOffOf P, workRadixArrOffOf P + len * (3 * qB + qB), workBucketCntOffOf P,
      workRootOverflowCntOffOf P⟩ s₂ := by
    refine ⟨rfl, ?_, hq1, ?_, hpb1, hpbw, hlp, ?_, ?_, ?_, ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_,
      Or.inr ?_, Or.inl ?_, ctx.fit_fbo, (hfr₂.trans hfr₁).symm ▸ hfr⟩ <;> dsimp only [qB] <;> omega
  obtain ⟨hp2, hft2⟩ := buildNextPrevMerge_spec (e := e.mergeEnv) hwf₂ hml hso hsn
    (fun _ => rfl) (fun _ => rfl) (fun a => by
      have ha : a.val < len := a.isLt
      have hhi : workRadixArrOffOf P + a.val * (3 * qB + qB) + (3 * qB + qB) ≤
          workRadixArrOffOf P + len * (3 * qB + qB) := by stride_omega
      exact ⟨(ho1 _ _ (Or.inl ((Nat.add_le_add_left (Nat.le_add_right _ qB) _).trans hhi))).trans
          (congrArg Prod.fst (hm0 a)),
        (ho1 _ _ (Or.inl ((Nat.add_assoc _ _ _).le.trans hhi))).trans (congrArg Prod.snd (hm0 a))⟩)
    (fun b => ⟨congrArg Prod.fst (hm1 b), congrArg Prod.snd (hm1 b)⟩)
  obtain ⟨⟨⟩, s₃, -, -, heq2, hmod2, hfr₃, hwf₃, hmat, hnz, hpz, ho2⟩ := hft2.exists_eq
  clear hft0 hft1 hft2
  refine ⟨⟨by fits, h4qw.trans_lt Nat.lt_two_pow_self, hnf, hof,
    hp0, hs₁.symm ▸ hp1, hs₁.symm ▸ hs₂.symm ▸ hp2⟩, ?_⟩
  unfold pass2SortMergeProg
  dsimp only [Pass2SortMergeEnv.sortEnv, Pass2SortMergeEnv.mergeEnv, e, canonicalPass2SortMergeEnv,
    Pass2WorkOffs.ofLayout, canonicalTreeLayout, P, qB] at heq0 heq1 heq2 ⊢
  framed_walk
  refine ⟨hfr₃.trans (hfr₂.trans hfr₁), hwf₃, hmat, hnz, hpz,
    coreModifies_of_stream_bits (base := base) h pass2SortMergeFootprint
      (hmod0.trans (hmod1.trans hmod2)) le_rfl fun o _ hout => ?_⟩
  have hr (r : CoreRegion) (hm : 0 ∈ pass2SortMergeFootprint.bits r) :=
    hout r le_rfl le_rfl fun _ _ _ => hm
  have hrad : o + 1 ≤ workRadixArrOffOf P ∨ workSubtreeItemsOffOf P ≤ o :=
    (hr .workRadixArr (Or.inl rfl)).imp_right fun ht =>
      (hr .workRadixCnt (Or.inr (Or.inr (Or.inl rfl)))).resolve_left (Nat.not_lt_of_ge
        ((hr .workRadixTmp (Or.inr (Or.inl rfl))).resolve_left (Nat.not_lt_of_ge ht)))
  exact (ho2 o 1
    ((hr .bucketCnt (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).imp_right hnx.trans)
    ((hr .rootOverflowCnt (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).imp_right hpr.trans)).trans
    ((ho1 o 1 (hrad.imp (·.trans (Nat.le_add_right _ _)) hci.trans)).trans
      (ho0 o 1 (hrad.imp_right hci.trans)))

/-! ## Section 4: Active Pass-2 Low-Value Relocation -/

/-- Thirty-six-word input record for `pass2RelocateProg`, carrying only the `TreeLayout` fields
needed to decode slot codes, build conflict pointers, and relocate `valLowBitsOf h`-bit payloads
(omitting `univ` and `valBound` so callers need only `U ≤ 2 ^ w` and `V ≤ 2 ^ w`). -/
structure Pass2RelocateInput where
  /-- Compact `SlotDecodeCfg` builder input (`27` words). -/
  decIn : BuildSlotDecodeInput
  /-- Five sort-and-merge workspace bit offsets (`5` words). -/
  work : Pass2WorkOffs
  /-- Starting bit offset of the packed subtree-item buffer (`workSubtreeItemsOffOf`). -/
  itemsBitOff : ℕ
  /-- Starting bit offset of the `len`-bit `done` bitmap (`workRKeysOffOf`). -/
  doneOff : ℕ
  /-- Number of items `len` to relocate. -/
  len : ℕ
  /-- Fresh-insert low-value payload `< 2 ^ valLowBitsOf h` for `oldCode = 0`. -/
  freshValLow : ℕ
  deriving DecidableEq

/-- Faithful `36`-word register encoding of `Pass2RelocateInput`. -/
word_enc_structure encPass2RelocateInput : Pass2RelocateInput where
  decIn : encBuildSlotDecodeInput, work : encPass2WorkOffs,
  itemsBitOff : wordWords, doneOff : wordWords, len : wordWords, freshValLow : wordWords

instance : WordEncoding Pass2RelocateInput := ⟨36, encPass2RelocateInput⟩

/-- Project the `36`-word `Pass2RelocateInput` from `tl`. -/
@[expose] def Pass2RelocateInput.ofLayout (tl : TreeLayout)
    (lvl0 rootU1 subRoot len freshValLow : ℕ) : Pass2RelocateInput where
  decIn := BuildSlotDecodeInput.ofLayout tl lvl0 rootU1 subRoot
  work := Pass2WorkOffs.ofLayout tl
  itemsBitOff := tl.wl.workSubtreeItemsOff
  doneOff := tl.wl.workRKeysOff
  len := len
  freshValLow := freshValLow

private abbrev Pass2RelocateInput.sortMergeEnv (inp : Pass2RelocateInput) (dec : SlotDecodeCfg) :
    Pass2SortMergeEnv :=
  ⟨inp.work, ⟨inp.decIn.fe.w, inp.decIn.fe.streamBase, inp.itemsBitOff, inp.decIn.descFieldBits,
    6 * inp.decIn.descFieldBits + 1⟩, inp.len, dec.shiftBits, dec.pool.ptrBits⟩

private abbrev Pass2RelocateInput.valPermEnv (inp : Pass2RelocateInput) (dec : SlotDecodeCfg)
    (lv : ℕ) : ValPermEnv :=
  ⟨inp.len, lv, inp.decIn.descFieldBits, 6 * inp.decIn.descFieldBits + 1,
    inp.itemsBitOff + 4 * inp.decIn.descFieldBits, inp.itemsBitOff + inp.decIn.descFieldBits,
    dec.pool.ptrBits, inp.work.nextOff, inp.work.prevOff, inp.doneOff, inp.freshValLow, dec⟩

/-- Active Pass-2 low-value relocation: assemble `SlotDecodeCfg` via
`buildSlotDecodeCfgGenProg`, sort and merge old/new slot codes via `pass2SortMergeProg`, and
relocate all `inp.len` low-value slices of width `min inp.decIn.fe.valBits inp.decIn.mSp` in place
via `twoPassValPermProg`. -/
def pass2RelocateProg (inp : Pass2RelocateInput) : Memory.Prog Unit := do
  let dec ← buildSlotDecodeCfgGenProg inp.decIn
  let fb := inp.decIn.descFieldBits
  let stride := 6 * fb + 1
  let sm : Pass2SortMergeEnv :=
    { work := inp.work
      buf := ⟨inp.decIn.fe.w, inp.decIn.fe.streamBase, inp.itemsBitOff, fb, stride⟩
      len := inp.len, qB := dec.shiftBits, ptrBits := dec.pool.ptrBits }
  pass2SortMergeProg sm
  if inp.decIn.fe.valBits ≤ inp.decIn.mSp then
    twoPassValPermProg
      { len := inp.len, valLowBits := inp.decIn.fe.valBits, slotBits := fb, codeStride := stride,
        oldCodeBitOff := inp.itemsBitOff + 4 * fb, newCodeBitOff := inp.itemsBitOff + fb,
        ptrBits := dec.pool.ptrBits, nextBitOff := inp.work.nextOff,
        prevBitOff := inp.work.prevOff, doneBitOff := inp.doneOff,
        freshValLow := inp.freshValLow, dec := dec }
  else
    twoPassValPermProg
      { len := inp.len, valLowBits := inp.decIn.mSp, slotBits := fb, codeStride := stride,
        oldCodeBitOff := inp.itemsBitOff + 4 * fb, newCodeBitOff := inp.itemsBitOff + fb,
        ptrBits := dec.pool.ptrBits, nextBitOff := inp.work.nextOff,
        prevBitOff := inp.work.prevOff, doneBitOff := inp.doneOff,
        freshValLow := inp.freshValLow, dec := dec }

private def Pass2RelocatePreBody (w : ℕ) (inp : Pass2RelocateInput) (s : Memory.State) : Prop :=
  let dec := (Memory.spec 0).clientResult s (buildSlotDecodeCfgGenProg inp.decIn)
  let s₁ := (Memory.spec 0).clientState s (buildSlotDecodeCfgGenProg inp.decIn)
  let s₂ := (Memory.spec 0).clientState s₁ (pass2SortMergeProg (inp.sortMergeEnv dec))
  Fits w 6 ∧ Fits w (6 * inp.decIn.descFieldBits + 1) ∧
    Fits w (inp.itemsBitOff + 4 * inp.decIn.descFieldBits) ∧
    BuildSlotDecodeCfgPre w inp.decIn s ∧ Pass2SortMergePre w (inp.sortMergeEnv dec) s₁ ∧
    (inp.decIn.fe.valBits ≤ inp.decIn.mSp →
      TwoPassValPermPre w (inp.valPermEnv dec inp.decIn.fe.valBits) s₂) ∧
    (¬ inp.decIn.fe.valBits ≤ inp.decIn.mSp →
      TwoPassValPermPre w (inp.valPermEnv dec inp.decIn.mSp) s₂)

/-- Non-exposed safety domain for `pass2RelocateProg`, discharged by
`pass2Relocate_canonical_spec`. -/
def Pass2RelocatePre (w : ℕ) (inp : Pass2RelocateInput) (s : Memory.State) : Prop :=
  Pass2RelocatePreBody w inp s

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` certificate (`work = 0`) for
`pass2RelocateProg`. -/
theorem realizesBounded_pass2Relocate :
    RealizesBounded .exact pass2RelocateProg WordEncoding.encode WordEncoding.encode
      Pass2RelocatePre (fun _ _ => 0) := by
  realize [realizesBounded_buildSlotDecodeCfgGen, realizesBounded_pass2SortMerge,
    realizesBounded_twoPassValPerm]
  all_goals
    obtain ⟨h6, hst, hos, hdec, hsm, hvp_le, hvp_gt⟩ := h
    first
    | exact hdec
    | exact hsm
    | exact hvp_le (by omega)
    | exact hvp_gt (by omega)
    | fits

/-- `CoreRegion` footprint of `pass2RelocateProg`: the five `pass2SortMergeFootprint` regions,
`rKeys` (holding the `done` bitmap), and `targetBits` inside `valStore` (indexed relative to
`valPoolBitOff`). -/
@[expose] def pass2Footprint (targetBits : Set ℕ) : StoreFootprint CoreRegion where
  bits
    | .workRadixArr | .workRadixTmp | .workRadixCnt | .bucketCnt | .rootOverflowCnt | .rKeys =>
      Set.univ
    | .valStore => targetBits
    | _ => ∅

/-- Postcondition record of `pass2Relocate_canonical_spec`. -/
structure Pass2RelocatePost (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base lvl0 rootU1 u₀ len freshValLow : ℕ)
    (oldCode newCode : Fin len → ℕ) (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Every item's target slot receives `freshValLow` (when `oldCode i = 0`) or the initial
  `valLowBitsOf h`-bit slice at `oldCode i`'s decoded slot. -/
  relocated :
    let dec := mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    ∀ i : Fin len,
      readBitsAt sb (decodeSlotOff dec s₀.mem (newCode i)) (valLowBitsOf h) w s'.mem =
        if oldCode i = 0 then freshValLow
        else readBitsAt sb (decodeSlotOff dec s₀.mem (oldCode i)) (valLowBitsOf h) w s₀.mem
  /-- Every `CoreRegion` bit outside `pass2Footprint` of the target `valLowBitsOf h`-bit slots
  (indexed relative to `valPoolBitOff`) is preserved under `s₀.frontier`. -/
  frame :
    let dec := mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀
    let vp := (rootPoolEnv (canonicalTreeLayout h w base).fe).valPoolBitOff
    ModifiesStore (pass2Footprint { j | ∃ i : Fin len,
        decodeSlotOff dec s₀.mem (newCode i) ≤ vp + j ∧
          vp + j < decodeSlotOff dec s₀.mem (newCode i) + valLowBitsOf h })
      ((coreLayout h w base).get (ofMemStore w s₀.frontier s₀.mem))
      ((coreLayout h w base).get (ofMemStore w s₀.frontier s'.mem))
  /-- Every bitstream slice inside the canonical external strict-ancestor slot table is
  preserved. -/
  ext_eq :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    ∀ off width, workRootOverflowSlotsOffOf P ≤ off →
      off + width ≤ workRootOverflowSlotsOffOf P +
        workMaxSubtreeItems P * (4 * descFieldBits P) →
      readBitsAt sb off width w s'.mem = readBitsAt sb off width w s₀.mem
  /-- Active slot-code validity and decoded physical offsets are preserved. -/
  decode_eq :
    let dec := mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀
    ∀ code, ValidActiveSlotCode w (layoutTotalBits h) dec s₀.mem code →
      ValidActiveSlotCode w (layoutTotalBits h) dec s'.mem code ∧
        decodeSlotOff dec s'.mem code = decodeSlotOff dec s₀.mem code

private theorem partialInv_encode_eq {len r y : ℕ} {tgt : Fin len → ℕ}
    (hinj : Function.Injective tgt)
    (hmatch : ∀ j : Fin len, y = tgt j → r = j.val + 1)
    (hzero : (∀ j : Fin len, y ≠ tgt j) → r = 0) :
    r = ((finSuccEquiv len).symm (Function.partialInv tgt y)).val := by
  cases hp : Function.partialInv tgt y with
  | some j =>
    rw [finSuccEquiv_symm_some, Fin.val_succ]
    exact hmatch j ((hinj.isPartialInv j y).mp hp).symm
  | none =>
    rw [finSuccEquiv_symm_none, Fin.val_zero]
    exact hzero fun j heq =>
      Option.some_ne_none j (((hinj.isPartialInv j y).mpr heq.symm).symm.trans hp)

private theorem valPool_le_decode {w base lvl0 rootU1 u₀ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (mem : ℕ → ℕ) (code : ℕ) :
    (rootPoolEnv (canonicalTreeLayout h w base).fe).valPoolBitOff ≤
      decodeSlotOff (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀) mem code := by
  obtain ⟨hpay, hlsl, -⟩ := valStore_subregion_le h
  exact valPoolBitOff_le_decodeSlotOff (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀) mem code
    hpay (hpay.trans hlsl)

private theorem cut_le_tb (h : ValidRegime U V n R p_min q_min p_max q_max) (i : ℕ) :
    coreStreamCut h i ≤ layoutTotalBits h :=
  (coreStreamCut_mono h (Nat.le_add_right i 26)).trans (Nat.sub_le _ 1)

private theorem pass2_sortMerge_sub_footprint (tgt : Set ℕ) (r : CoreRegion) :
    pass2SortMergeFootprint.bits r ⊆ (pass2Footprint tgt).bits r := by
  intro _ hr
  simp only [pass2SortMergeFootprint, StoreFootprint.only, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem pass2_read_slot {w base fr b0 idx cap stride d k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {tgt : Set ℕ} {mem mem' : ℕ → ℕ}
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (layoutTotalBits h) 1 w ≤ fr)
    (hmod : ModifiesStore (pass2Footprint tgt)
      ((coreLayout h w base).get (ofMemStore w fr mem))
      ((coreLayout h w base).get (ofMemStore w fr mem')))
    (r : CoreRegion) (hemp : (pass2Footprint tgt).bits r = ∅)
    (hkw : k ≤ w) (hidx : idx < cap) (hdk : d + k ≤ stride)
    (hlo : coreStreamCut h r.toFin.val ≤ b0)
    (hhi : b0 + cap * stride ≤ coreStreamCut h (r.toFin.val + 1)) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase (b0 + idx * stride + d) k w mem' =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase (b0 + idx * stride + d) k w mem := by
  have hslot : b0 + idx * stride + d + k ≤ coreStreamCut h (r.toFin.val + 1) := by stride_omega
  exact readBitsAt_eq_of_coreModifies h r hmod hkw (by omega) hslot
    (hslot.trans (cut_le_tb h _)) hfr fun _ _ hm => Set.notMem_empty _ (hemp ▸ hm)

private theorem pass2_decode_congr {w base lvl0 rootU1 u₀ code : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {tgt : Set ℕ}
    {s₀ : Memory.State} {mem' : ℕ → ℕ}
    (hdl : SlotDecodeLayout w (layoutTotalBits h)
      (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀) s₀)
    (hmod : ModifiesStore (pass2Footprint tgt)
      ((coreLayout h w base).get (ofMemStore w s₀.frontier s₀.mem))
      ((coreLayout h w base).get (ofMemStore w s₀.frontier mem')))
    (hv : ValidActiveSlotCode w (layoutTotalBits h)
      (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀) s₀.mem code) :
    let dec := mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀
    ValidActiveSlotCode w (layoutTotalBits h) dec mem' code ∧
      decodeSlotOff dec mem' code = decodeSlotOff dec s₀.mem code := by
  obtain ⟨hsch, hds⟩ := desc_in_tabs (canonicalSchedule h)
  have hew := canonical_extTab_end_le_workRKeys h
  exact validActiveSlotCode_and_decode_congr
    (fun _ hk => pass2_read_slot (d := 0) hdl.streamEnd_le_frontier hmod .tabs rfl
      hdl.descFieldBits_le hk (Nat.zero_add _).le hsch
      ((congrArg (descBaseOffOf _ + ·) (Nat.mul_assoc _ _ _)).le.trans hds))
    (fun _ hk => pass2_read_slot (d := 0) hdl.streamEnd_le_frontier hmod .rootOverflowSlots rfl
      hdl.descFieldBits_le hk (Nat.zero_add _).le le_rfl
      ((congrArg (workRootOverflowSlotsOffOf _ + ·) (Nat.mul_assoc _ _ _)).le.trans hew))
    (fun _ hidx => pass2_read_slot (d := 0) hdl.streamEnd_le_frontier hmod .rootPoolDir rfl
      hdl.pool_valid.hptr_w hidx (Nat.zero_add _).le le_rfl hdl.pool_valid.hdir_val)
    hdl.rootU1_lt hv

private abbrev canonicalPass2ValPermEnv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base lvl0 rootU1 u₀ len freshValLow : ℕ) : ValPermEnv :=
  let P := canonicalSchedule h
  ⟨len, valLowBitsOf h, descFieldBits P, 6 * descFieldBits P + 1,
    workSubtreeItemsOffOf P + 4 * descFieldBits P, workSubtreeItemsOffOf P + descFieldBits P,
    ptrBitsOf P, workBucketCntOffOf P, workRootOverflowCntOffOf P, workRKeysOffOf P,
    freshValLow, mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀⟩

private theorem Pass2WorkGeom.valPerm_meta_disj
    {w base lvl0 rootU1 u₀ len freshValLow off width : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (hg : Pass2WorkGeom (canonicalSchedule h) w lvl0 len)
    (hoff : workRKeysOffOf (canonicalSchedule h) ≤ off)
    (hpd : BitSliceDisj off width
      (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀).pool.dirBitOff
      (poolDirBits (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀).pool)) :
    ValPermMetaDisj (canonicalPass2ValPermEnv h w base lvl0 rootU1 u₀ len freshValLow)
      off width := by
  have hbc := (coreStreamCut_mono h (by decide : 17 ≤ 22)).trans hoff
  exact ⟨Or.inr (hg.old_span_le_bc.trans hbc), Or.inr (hg.new_span_le_bc.trans hbc),
    Or.inr (hg.next_end_le_pref.trans ((coreStreamCut_mono h (by decide : 18 ≤ 22)).trans hoff)),
    Or.inr (hg.prev_end_le_ext.trans ((coreStreamCut_mono h (by decide : 21 ≤ 22)).trans hoff)),
    Or.inr ((desc_in_tabs _).2.trans ((coreStreamCut_mono h (by decide : 4 ≤ 22)).trans hoff)),
    Or.inr ((canonical_extTab_end_le_workRKeys h).trans hoff), hpd⟩

private theorem pass2_valPerm_setup {w base lvl0 rootU1 u₀ len count1 extLen freshValLow : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {oldCode newCode : Fin len → ℕ} {s₀ s_c : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hdl : SlotDecodeLayout w (layoutTotalBits h)
      (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀) s₀)
    (hg : Pass2WorkGeom (canonicalSchedule h) w lvl0 len)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s₀.mem)
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) counts vals s₀.mem)
    (h1 : 1 ≤ lvl0) (hℓ₀ : lvl0 ≤ (canonicalSchedule h).depth)
    (hu₀ : u₀ < (canonicalSchedule h).numNodes lvl0) (hcnt1 : count1 ≤ counts rootU1)
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀) lvl0 count1 extLen s₀.mem)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hfresh : freshValLow < 2 ^ valLowBitsOf h)
    (hold_eq : ∀ k : Fin len, (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f4 =
      oldCode k)
    (hnew_eq : ∀ k : Fin len, (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f1 =
      newCode k)
    (hold_inj : Function.Injective oldCode) (hnew_inj : Function.Injective newCode)
    (hold_code : ∀ k : Fin len, oldCode k = 0 ∨
      CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits lvl0 / 4)
        lvl0 count1 extLen (oldCode k))
    (hnew_code : ∀ k : Fin len,
      CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits lvl0 / 4)
        lvl0 count1 extLen (newCode k))
    (hsm : Pass2SortMergePost h w base len oldCode newCode s₀ s_c) :
    let dec := mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀
    let ve := canonicalPass2ValPermEnv h w base lvl0 rootU1 u₀ len freshValLow
    let oldOff (i : Fin len) := decodeSlotOff dec s₀.mem (oldCode i)
    let newOff (i : Fin len) := decodeSlotOff dec s₀.mem (newCode i)
    ValPermLayout w (layoutTotalBits h) ve s_c ∧
      ValPerm.ValPermGraph ve oldCode oldOff newOff
        (fun i => Function.partialInv oldCode (newCode i))
        (fun j => Function.partialInv newCode (oldCode j)) ∧
      ValPermMetaLoaded w (layoutTotalBits h) ve oldCode newCode oldOff newOff
        (fun i => Function.partialInv oldCode (newCode i))
        (fun j => Function.partialInv newCode (oldCode j)) s_c.mem ∧
      (∀ i : Fin len, newOff i + valLowBitsOf h < layoutTotalBits h) ∧
      ∀ i : Fin len, readOldSlotVal ve s_c.mem i.val =
        if oldCode i = 0 then freshValLow
        else readBitsAt (canonicalTreeLayout h w base).mm.streamBase
          (oldOff i) (valLowBitsOf h) w s₀.mem := by
  intro dec ve oldOff newOff
  set P := canonicalSchedule h
  have ⟨_, _, hpb1, hpbw, _, _, _, _, hsp, hnx, hpr, hdf, h3l, _, _, _⟩ := hg
  have hsm_m := hsm.frame.mono (pass2_sortMerge_sub_footprint ∅) fun _ hx => hx
  have hvp (c) : dec.pool.valPoolBitOff ≤ decodeSlotOff dec s₀.mem c := valPool_le_decode h _ c
  have hvp_o (c) := hdf.trans ((coreStreamCut_mono h (by decide : 23 ≤ 25)).trans (hvp c))
  have hold_act (j : Fin len) (hnz : slotCodeLevel dec.shiftBits (oldCode j) ≠ 0) :=
    (hold_code j).resolve_left fun hz => hnz (by rw [hz, slotCodeLevel, Nat.zero_div])
  have hdisj {c₁ c₂} := decodeSlotOff_disj_of_canonical_ne (code₁ := c₁) (code₂ := c₂)
    h hdesc hpool h1 hℓ₀ hdl.rootU1_lt hu₀ hcnt1 hext
  have hvb {c} := validActiveSlotCode_and_bounds_of_canonical (code := c)
    h hU hV hdesc hpool h1 hℓ₀ hdl.rootU1_lt hu₀ hcnt1 hext
  have hfld (i : Fin len) (d : ℕ) (hd : d + descFieldBits P ≤ 6 * descFieldBits P + 1) :=
    (read_strided_itemField (canonicalItemBuf h w base) d i.val s_c.mem).trans
      (pass2_read_slot hdl.streamEnd_le_frontier hsm_m .items rfl hdl.descFieldBits_le
        i.isLt hd le_rfl (workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hlen))
  have hold_rd (i : Fin len) : readOldCode ve s_c.mem i.val = oldCode i :=
    (hfld i (4 * descFieldBits P) (by omega)).trans (hold_eq i)
  refine ⟨⟨{ hdl with streamEnd_le_frontier := hsm.frontier_eq.symm ▸ hdl.streamEnd_le_frontier },
      valLowBitsOf_le_w h hV, hfresh, hdl.descFieldBits_pos, hdl.descFieldBits_le, hpb1, hpbw,
      hsp.trans (cut_le_tb h 17), hg.new_span_le_bc.trans (cut_le_tb h 17),
      hnx.trans (cut_le_tb h 18), hpr.trans (cut_le_tb h 21), hdf.trans (cut_le_tb h 23), h3l⟩,
    ⟨hg.valPerm_meta_disj le_rfl (.inl (hdf.trans (coreStreamCut_mono h (by decide : 23 ≤ 24)))),
      fun _ _ => Or.inr (hvp_o _), fun _ => Or.inr (hvp_o _),
      fun _ => hg.valPerm_meta_disj ((Nat.le_add_right _ len).trans (hvp_o _))
        (Or.inr (hdl.pool_valid.hdir_val.trans (hvp _))),
      fun i j hij => hdisj (hnew_code i) (hnew_code j) (hnew_inj.ne hij),
      ⟨fun i j => (hold_inj.isPartialInv j (newCode i)).trans
        (eq_comm.trans (hnew_inj.isPartialInv i (oldCode j)).symm)⟩,
      fun i j hnz hne => hdisj (hnew_code i) (hold_act j hnz) fun heq =>
        hne ((hold_inj.isPartialInv j (newCode i)).mpr heq.symm)⟩,
    ⟨hold_rd, fun i => (hfld i (descFieldBits P) (by omega)).trans (hnew_eq i),
      fun i => partialInv_encode_eq hold_inj (fun j e => (hsm.match_eq i j e).1) (hsm.next_zero i),
      fun j => partialInv_encode_eq hnew_inj (fun i e => (hsm.match_eq i j e.symm).2)
        (fun hn => hsm.prev_zero j fun i he => hn i he.symm),
      fun i hnz => pass2_decode_congr hdl hsm_m (hvb (hold_act i hnz)).1,
      fun i => pass2_decode_congr hdl hsm_m (hvb (hnew_code i)).1⟩,
    fun i => match hvb (hnew_code i) with | ⟨_, _, hlt⟩ => hlt, fun i => ?_⟩
  simp only [readOldSlotVal, hold_rd i]
  rcases hold_code i with hz | hact
  · simp only [hz, slotCodeLevel, Nat.zero_div, ↓reduceIte]
    rfl
  · obtain ⟨hv, -, hlt⟩ := hvb hact
    have hnz : slotCodeLevel ve.dec.shiftBits (oldCode i) ≠ 0 := Nat.ne_of_gt
      (canonicalActiveCode_lt_and_pos h h1 hℓ₀
        (hcnt1.trans (hpool.root_bounds rootU1 hdl.rootU1_lt).1) hext.len_le_delta hact).2
    rw [ite_eq_right hnz, ite_eq_right (fun hz => hnz (by rw [hz, slotCodeLevel, Nat.zero_div])),
      (pass2_decode_congr hdl hsm_m hv).2]
    exact readBitsAt_eq_of_coreModifies h .valStore hsm_m (valLowBitsOf_le_w h hV)
      (hvp _) (Nat.le_sub_one_of_lt hlt) hlt.le hdl.streamEnd_le_frontier fun _ _ hm => hm

/-- Canonical safety precondition and `Memory.FramedTriple`
(`cost ≤ 48 + 80 * 2 ^ qB + 886 * len`) for `pass2RelocateProg` on
`Pass2RelocateInput.ofLayout (canonicalTreeLayout h w base) lvl0 rootU1 u₀ len freshValLow`. -/
theorem pass2Relocate_canonical_spec {w base lvl0 rootU1 u₀ len count1 extLen freshValLow : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {oldCode newCode : Fin len → ℕ} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hwf₀ : Memory.WellFormed w s₀)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s₀.mem)
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) counts vals s₀.mem)
    (h1 : 1 ≤ lvl0) (hℓ₀ : lvl0 ≤ (canonicalSchedule h).depth)
    (hru : rootU1 < (canonicalSchedule h).numNodes 1)
    (hu₀ : u₀ < (canonicalSchedule h).numNodes lvl0) (hcnt1 : count1 ≤ counts rootU1)
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀) lvl0 count1 extLen s₀.mem)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hlen_qb : len ≤ 2 ^ ((canonicalSchedule h).idBits lvl0 / 4))
    (hfresh : freshValLow < 2 ^ valLowBitsOf h)
    (hold_eq : ∀ k : Fin len, (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f4 =
      oldCode k)
    (hnew_eq : ∀ k : Fin len, (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f1 =
      newCode k)
    (hold_inj : Function.Injective oldCode) (hnew_inj : Function.Injective newCode)
    (hold_code : ∀ k : Fin len, oldCode k = 0 ∨
      CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits lvl0 / 4)
        lvl0 count1 extLen (oldCode k))
    (hnew_code : ∀ k : Fin len,
      CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits lvl0 / 4)
        lvl0 count1 extLen (newCode k)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let inp := Pass2RelocateInput.ofLayout tl lvl0 rootU1 u₀ len freshValLow
    Pass2RelocatePre w inp s₀ ∧
      Memory.FramedTriple w s₀ (pass2RelocateProg inp)
        (48 + 80 * 2 ^ (P.idBits lvl0 / 4) + 886 * len)
        (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
        fun () s' => Pass2RelocatePost h w base lvl0 rootU1 u₀ len freshValLow
          oldCode newCode s₀ s' := by
  intro P tl inp
  let dec := mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀
  have hg := canonical_pass2_workGeom h hU h1 hℓ₀ hlen
  have hdl := canonical_slotDecodeLayout (base := base) (u₀ := u₀) h hU hV hfr h1 hℓ₀ hru
  have hlt {c} := fun hc => (canonicalActiveCode_lt_and_pos (code := c) h h1 hℓ₀
    (hcnt1.trans (hpool.root_bounds rootU1 hru).1) hext.len_le_delta hc).1
  obtain ⟨hdp, hdec_ft⟩ := buildSlotDecodeCfg_canonical_spec (rootU1 := rootU1) (u₀ := u₀)
    h hU hV hfr hdesc h1 hℓ₀
  obtain ⟨_, _, hr_dec, hs_dec, -, -, rfl, hsd⟩ := hdec_ft.exists_eq
  obtain ⟨hsm_pre, hsm_ft⟩ := pass2SortMerge_canonical_spec h hU hwf₀
    (canonical_forest_frontier hfr) h1 hℓ₀ hlen hlen_qb hold_eq hnew_eq
    (fun k => (hold_code k).elim (· ▸ Nat.two_pow_pos _) hlt) (fun k => hlt (hnew_code k))
    hold_inj hnew_inj
  obtain ⟨⟨⟩, s_c, -, hs_c, hsm_eq, -, hsm⟩ := hsm_ft.exists_eq
  obtain ⟨hvl, hvg, hmeta, hnew_tb, horig⟩ := pass2_valPerm_setup hU hV hdl hg hdesc hpool h1 hℓ₀
    hu₀ hcnt1 hext hlen hfresh hold_eq hnew_eq hold_inj hnew_inj hold_code hnew_code hsm
  obtain ⟨hvp_pre, hvp_ft⟩ := twoPassValPerm_spec hsm.wf hvl hvg hmeta
  obtain ⟨⟨⟩, s_d, -, -, hvp_eq, hmod_vp, hvp⟩ := hvp_ft.exists_eq
  have hsm_eq' := hsm_eq.frame_mono (UpdateOps.forest_ico_subset_stream h)
  let f := twoPassValPermProg ∘ inp.valPermEnv dec
  have hvp_ite := Eq.ndrec (motive := fun p => Memory.FramedTriple w s_c p (618 * len)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      (fun r t => r = () ∧ t = s_d)) hvp_eq
    (apply_ite f (tl.fe.valBits ≤ tl.sp.memBits) tl.fe.valBits tl.sp.memBits)
  clear hsm_ft hsm_eq hvp_ft hvp_eq
  have hvp_at {lv} (hlv : valLowBitsOf h = lv) := Eq.ndrec
    (motive := fun v => TwoPassValPermPre w (inp.valPermEnv dec v) _) (hs_c.symm ▸ hvp_pre) hlv
  refine ⟨⟨hg.fits_six, (canonical_preForest_ctx h hU).fits_stride, hg.fits_oldSrc, hdp, ?_⟩, ?_⟩
  · dsimp only [inp, Pass2RelocateInput.ofLayout, tl]
    rw [hr_dec, hs_dec.trans hsd]
    exact ⟨hsm_pre, hvp_at ∘ min_eq_left, hvp_at ∘ min_eq_right ∘ le_of_not_ge⟩
  dsimp only [pass2RelocateProg, P]
  framed_walk
  let tgt : Set ℕ := { j | ∃ i, decodeSlotOff dec s₀.mem (newCode i) ≤ dec.pool.valPoolBitOff + j ∧
    dec.pool.valPoolBitOff + j < decodeSlotOff dec s₀.mem (newCode i) + valLowBitsOf h }
  have hvp_mod := coreModifies_of_stream_bits (base := base) h (pass2Footprint tgt) hmod_vp
    hsm.frontier_eq.symm.le fun o _ hout => hvp.frame o 1
      ⟨hout .rKeys le_rfl hg.done_end_le_fbo fun _ _ _ => trivial,
       fun i => hout .valStore (valPool_le_decode h s₀.mem (newCode i))
         (Nat.le_sub_one_of_lt (hnew_tb i)) fun _ h0 h1 => ⟨i, h0, h1⟩⟩
  have hframe := (hsm.frame.mono (pass2_sortMerge_sub_footprint tgt) fun _ x => x).trans hvp_mod
  have hew := canonical_extTab_end_le_workRKeys h
  exact ⟨hvp.frontier_eq.trans hsm.frontier_eq, hvp.wf, fun i => (hvp.relocated i).trans (horig i),
    hframe, fun _ _ hl hh => readBitsAt_eq_of_coreModifies_of_fits h .rootOverflowSlots hframe
      (hwf₀.mem_fits _) (hvp.wf.mem_fits _) hl (hh.trans hew)
      ((hh.trans hew).trans (cut_le_tb h 22)) hdl.streamEnd_le_frontier (fun _ _ hm => hm),
    fun _ => pass2_decode_congr hdl hframe⟩

/-! ## Section 5: Closed Non-Vacuity Witnesses -/

private theorem exists_two_leaf_items_witness :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let qB := P.idBits 2 / 4
      let c₀ := packSlotCode qB P.depth 0 0
      let c₁ := packSlotCode qB P.depth 0 1
      let buf := canonicalItemBuf h w 0
      1 ≤ valLowBitsOf h ∧ 0 + totalSpaceWords h w ≤ s.frontier ∧ Memory.WellFormed w s ∧
      2 ≤ workMaxSubtreeItems P ∧ 2 ≤ 2 ^ qB ∧
      0 < c₀ ∧ c₀ < c₁ ∧
      CanonicalActiveCode P qB 2 0 0 c₀ ∧ CanonicalActiveCode P qB 2 0 0 c₁ ∧
      LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
        tl.dfs.descFieldBits w P.cap s.mem ∧
      readItemTuple buf s.mem 0 = ⟨0, c₀, 0, 0, 0, 0⟩ ∧
      readItemTuple buf s.mem 1 = ⟨0, c₁, 0, 0, c₀, 0⟩ := by
  obtain ⟨L, h, s₀, -, hlv1, hfr₀, hwf₀, hdesc₀, -⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let buf := canonicalItemBuf h w 0
  let qB := P.idBits 2 / 4
  let c₀ := packSlotCode qB P.depth 0 0
  let c₁ := packSlotCode qB P.depth 0 1
  have h12 : 1 ≤ 2 := by decide
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have ctx := canonical_preForest_ctx (w := w) h le_rfl
  have hparts := canonical_slotCode_parts_lt_shiftBits h h12 hd2
  have h6 : 6 ≤ P.nFloor P.depth := (canonicalSchedule_concentrationReady h).six_le_nFloor _ le_rfl
  have h2d : 2 * P.delta P.depth ≤ P.nFloor P.depth :=
    canonicalSchedule_two_mul_delta_le_nFloor h le_rfl
  have hln2 : 2 ≤ leafN P := by
    rw [leafN, TreeSchedule.nLow, ite_eq_right (by omega : P.depth ≠ 0)]
    omega
  have hwm2 : 2 ≤ workMaxSubtreeItems P :=
    (hln2.trans (P.nLow_le_nHigh P.depth)).trans (nHigh_le_workMax P (by omega) le_rfl)
  have h2_qb : 2 ≤ 2 ^ qB := hln2.trans hparts.leafN_lt.le
  have h0q : 0 < 2 ^ qB := Nat.two_pow_pos qB
  have h0fb : 0 < 2 ^ descFieldBits P := Nat.two_pow_pos _
  have hc_lt (k : ℕ) (hk : k < 2) : packSlotCode qB P.depth 0 k < 2 ^ descFieldBits P :=
    canonical_packSlotCode_lt h h12 hd2 (Nat.lt_of_succ_lt hparts.depth_succ_lt) h0q
      (hk.trans_le h2_qb)
  have hbd2 : workSubtreeItemsOffOf P + 2 * (6 * descFieldBits P + 1) ≤ forestBitOffOf P :=
    (workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hwm2).trans ctx.bc_le_fbo
  have hfr_f := canonical_forest_frontier hfr₀
  obtain ⟨-, s₁, -, -, -, -, -, hfr₁, hwf₁, ht0, ho1⟩ :=
    (writeItemTupleGenProg_framedTriple (e := buf) (idx := 0) (t := ⟨0, c₀, 0, 0, 0, 0⟩)
      rfl ctx.fb_le_w rfl ((workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P
        ctx.wm_pos).trans ctx.bc_le_fbo) hwf₀ hfr_f
      ⟨h0fb, hc_lt 0 (by decide), h0fb, h0fb, h0fb, h0fb⟩).exists_eq
  obtain ⟨-, s₂, -, -, -, -, -, hfr₂, hwf₂, ht1, ho2⟩ :=
    (writeItemTupleGenProg_framedTriple (e := buf) (idx := 1) (t := ⟨0, c₁, 0, 0, c₀, 0⟩)
      rfl ctx.fb_le_w rfl hbd2 hwf₁ (hfr₁.symm ▸ hfr_f)
      ⟨h0fb, hc_lt 1 (by decide), h0fb, h0fb, hc_lt 0 (by decide), h0fb⟩).exists_eq
  have hdi := (desc_in_tabs P).2.trans (coreStreamCut_mono h (by decide : 4 ≤ 16))
  have hc0_pos : 0 < c₀ := Nat.lt_of_lt_of_le
    ((Nat.mul_pos (Nat.zero_lt_of_lt hd2) (Nat.two_pow_pos _)).trans_eq
      (Nat.shiftLeft_eq _ _).symm) (Nat.le_add_left _ _)
  have hc01 : c₀ < c₁ := Nat.add_lt_add_right (Nat.add_lt_add_right Nat.zero_lt_one _) _
  have hact (k : ℕ) (hk : k < 2) : CanonicalActiveCode P qB 2 0 0 (packSlotCode qB P.depth 0 k) :=
    Or.inr (Or.inr (Or.inl ⟨0, k, Nat.two_pow_pos _, hk.trans_le hln2, rfl⟩))
  have hd01 : itemDoneBitOff buf 0 ≤ itemSlotBitOff buf 1 := by
    change workSubtreeItemsOffOf P + 0 * (6 * descFieldBits P + 1) + 6 * descFieldBits P ≤
      workSubtreeItemsOffOf P + 1 * (6 * descFieldBits P + 1)
    omega
  refine ⟨L, h, s₂, hlv1, (hfr₂.trans hfr₁).symm ▸ hfr₀, hwf₂, hwm2, h2_qb, hc0_pos, hc01,
    hact 0 (by decide), hact 1 (by decide), hdesc₀.congr fun o _ hh =>
      (ho2 _ _ (Or.inl ((hh.trans hdi).trans (Nat.le_add_right _ _)))).trans
        (ho1 _ _ (Or.inl ((hh.trans hdi).trans (Nat.le_add_right _ _)))),
    (readItemTuple_congr fun _ _ _ hh => ho2 _ _ (Or.inl (hh.trans hd01))).trans ht0, ht1⟩

private theorem fin2_pair_injective {a b : ℕ} (hab : a < b) :
    Function.Injective (fun i : Fin 2 => if i.val = 0 then a else b)
  | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, he => absurd he (Nat.ne_of_lt hab)
  | ⟨1, _⟩, ⟨0, _⟩, he => absurd he (Nat.ne_of_gt hab)

/-- Closed, unconditional witness at `U = 2 ^ w` and `lvl0 = 2` exercising
`realizesBounded_pass2SortMerge` and `pass2SortMerge_canonical_spec` on both the empty `len = 0`
boundary and a `len = 2` overlapping open path (`0 → c₀`, `c₀ → c₁`). -/
private example :
    ∃ (U n w : ℕ) (h : ValidRegime U U n n 1 1 1 1) (s : Memory.State),
      let P := canonicalSchedule h
      let sb := (canonicalTreeLayout h w 0).mm.streamBase
      let pb := ptrBitsOf P
      let e₀ := canonicalPass2SortMergeEnv h w 0 2 0
      let e₂ := canonicalPass2SortMergeEnv h w 0 2 2
      let s' := (Memory.spec 0).clientState s (pass2SortMergeProg e₂)
      RealizesBounded .exact pass2SortMergeProg WordEncoding.encode WordEncoding.encode
        Pass2SortMergePre (fun _ _ => 0) ∧
      Pass2SortMergePre w e₀ s ∧ Pass2SortMergePre w e₂ s ∧
      readBitsAt sb (workBucketCntOffOf P + 0 * pb) pb w s'.mem = 2 ∧
      readBitsAt sb (workRootOverflowCntOffOf P + 1 * pb) pb w s'.mem = 1 ∧
      readBitsAt sb (workBucketCntOffOf P + 1 * pb) pb w s'.mem = 0 ∧
      readBitsAt sb (workRootOverflowCntOffOf P + 0 * pb) pb w s'.mem = 0 := by
  obtain ⟨L, h, s, -, hfr, hwf, hwm2, h2_qb, hc0_pos, hc01, hact0, hact1, -, ht0, ht1⟩ :=
    exists_two_leaf_items_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let qB := P.idBits 2 / 4
  let c₀ := packSlotCode qB P.depth 0 0
  let c₁ := packSlotCode qB P.depth 0 1
  have h12 : 1 ≤ 2 := by decide
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have hfr_f := canonical_forest_frontier hfr
  obtain ⟨hpre0, -⟩ := pass2SortMerge_canonical_spec (len := 0) (oldCode := Fin.elim0)
    (newCode := Fin.elim0) h le_rfl hwf hfr_f h12 hd2 (Nat.zero_le _) (Nat.zero_le _)
    (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)
    (fun k => k.elim0) (fun k => k.elim0)
  let oldC : Fin 2 → ℕ := fun i => if i.val = 0 then 0 else c₀
  let newC : Fin 2 → ℕ := fun i => if i.val = 0 then c₀ else c₁
  have hc0_lt := (canonicalActiveCode_lt_and_pos h h12 hd2 (Nat.zero_le _) (Nat.zero_le _) hact0).1
  have hc1_lt := (canonicalActiveCode_lt_and_pos h h12 hd2 (Nat.zero_le _) (Nat.zero_le _) hact1).1
  obtain ⟨hpre2, hft2⟩ := pass2SortMerge_canonical_spec (oldCode := oldC) (newCode := newC)
    h le_rfl hwf hfr_f h12 hd2 hwm2 h2_qb
    (fun | ⟨0, _⟩ => congrArg ItemTuple.f4 ht0 | ⟨1, _⟩ => congrArg ItemTuple.f4 ht1)
    (fun | ⟨0, _⟩ => congrArg ItemTuple.f1 ht0 | ⟨1, _⟩ => congrArg ItemTuple.f1 ht1)
    (fun | ⟨0, _⟩ => Nat.two_pow_pos _ | ⟨1, _⟩ => hc0_lt)
    (fun | ⟨0, _⟩ => hc0_lt | ⟨1, _⟩ => hc1_lt)
    (fin2_pair_injective hc0_pos) (fin2_pair_injective hc01)
  obtain ⟨⟨⟩, s', -, hs', -, -, hpost⟩ := hft2.exists_eq
  obtain ⟨hm_n, hm_p⟩ := hpost.match_eq ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  exact ⟨2 ^ w, 2 ^ L, w, h, s, realizesBounded_pass2SortMerge, hpre0, hpre2,
    hs'.symm ▸ hm_n, hs'.symm ▸ hm_p,
    hs'.symm ▸ hpost.next_zero ⟨1, by decide⟩
      (fun | ⟨0, _⟩ => Nat.ne_of_gt (hc0_pos.trans hc01) | ⟨1, _⟩ => Nat.ne_of_gt hc01),
    hs'.symm ▸ hpost.prev_zero ⟨0, by decide⟩
      (fun | ⟨0, _⟩ => Nat.ne_of_gt hc0_pos | ⟨1, _⟩ => Nat.ne_of_gt (hc0_pos.trans hc01))⟩

/-- Closed, unconditional witness at `U = V = 2 ^ w` and `lvl0 = 2` (`1 ≤ valLowBitsOf h`)
exercising `realizesBounded_pass2Relocate` and `pass2Relocate_canonical_spec` on a `len = 2`
overlapping open path: a fresh insert (`oldCode = 0`, `freshValLow = 0`) overwrites leaf slot `0`
while leaf slot `0`'s prior value `1` moves into leaf slot `1`. -/
private example :
    ∃ (U n w : ℕ) (h : ValidRegime U U n n 1 1 1 1) (s : Memory.State),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let dec := mkCanonicalSlotDecodeCfg h w 0 2 0 0
      let qB := P.idBits 2 / 4
      let c₀ := packSlotCode qB P.depth 0 0
      let c₁ := packSlotCode qB P.depth 0 1
      let inp := Pass2RelocateInput.ofLayout tl 2 0 0 2 0
      let s' := (Memory.spec 0).clientState s (pass2RelocateProg inp)
      RealizesBounded .exact pass2RelocateProg WordEncoding.encode WordEncoding.encode
        Pass2RelocatePre (fun _ _ => 0) ∧
      Pass2RelocatePre w inp s ∧
      readBitsAt tl.mm.streamBase (decodeSlotOff dec s.mem c₀) (valLowBitsOf h) w s'.mem = 0 ∧
      readBitsAt tl.mm.streamBase (decodeSlotOff dec s.mem c₁) (valLowBitsOf h) w s'.mem = 1 := by
  obtain ⟨L, h, s₂, hlv1, hfr, hwf₂, hwm2, h2_qb, hc0_pos, hc01, hact0, hact1, hdesc₂, ht0, ht1⟩ :=
    exists_two_leaf_items_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  let dec := mkCanonicalSlotDecodeCfg h w 0 2 0 0
  let c₀ := packSlotCode (P.idBits 2 / 4) P.depth 0 0
  let c₁ := packSlotCode (P.idBits 2 / 4) P.depth 0 1
  let off₀ := decodeSlotOff dec s₂.mem c₀
  let s₃ : Memory.State :=
    { s₂ with mem := writeBitsAt tl.mm.streamBase off₀ (valLowBitsOf h) w s₂.mem 1 }
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have ctx := canonical_preForest_ctx (w := w) h le_rfl
  have hrf := canonical_rootForestEnvValid (base := 0) h le_rfl le_rfl hfr
  have hvp_dec : dec.pool.valPoolBitOff ≤ off₀ := valPool_le_decode h s₂.mem c₀
  obtain ⟨⟨⟩, s, -, -, -, -, hfr_s, hwf_s, hpool, -, hinit_eq⟩ :=
    (poolInitDir_framedTriple (s := s₃) hrf.pool
      (hwf₂.writeBitsAt (valLowBitsOf_le_w h le_rfl) 1) hrf.frontier_le).exists_eq
  have hpre_fbo (o wd : ℕ) (hhi : o + wd ≤ forestBitOffOf P) :
      readBitsAt tl.mm.streamBase o wd w s.mem = readBitsAt tl.mm.streamBase o wd w s₂.mem :=
    (hinit_eq o wd (Or.inl (hhi.trans (coreStreamCut_mono h (by decide : 23 ≤ 24))))).trans
      (readBitsAt_writeBitsAt_of_disjoint ctx.w_pos
        (Or.inr (hhi.trans ((coreStreamCut_mono h (by decide : 23 ≤ 25)).trans hvp_dec))) _ _)
  have hdesc := hdesc₂.congr fun o _ hh => hpre_fbo o _ (hh.trans ctx.desc_le_fbo)
  have hbd2 : workSubtreeItemsOffOf P + 2 * (6 * descFieldBits P + 1) ≤ forestBitOffOf P :=
    (workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hwm2).trans ctx.bc_le_fbo
  have hbuf_eq (k : ℕ) (hk : k < 2) := readItemTuple_congr (e := canonicalItemBuf h w 0) (idx := k)
    fun o wd _ hh => hpre_fbo o wd (hh.trans (show workSubtreeItemsOffOf P +
      k * (6 * descFieldBits P + 1) + 6 * descFieldBits P ≤ forestBitOffOf P by stride_omega))
  have ht0' := (hbuf_eq 0 (by decide)).trans ht0
  have ht1' := (hbuf_eq 1 (by decide)).trans ht1
  obtain ⟨hpre, hft⟩ := pass2Relocate_canonical_spec
    (oldCode := fun i : Fin 2 => if i.val = 0 then 0 else c₀)
    (newCode := fun i : Fin 2 => if i.val = 0 then c₀ else c₁)
    h le_rfl le_rfl hwf_s (hfr.trans_eq hfr_s.symm) hdesc hpool
    (by decide) hd2 (P.numNodes_pos 1) (P.numNodes_pos 2) le_rfl
    ⟨Nat.zero_le _, fun _ _ => by omega, fun _ _ => by omega⟩ hwm2 h2_qb (Nat.two_pow_pos _)
    (fun | ⟨0, _⟩ => congrArg ItemTuple.f4 ht0' | ⟨1, _⟩ => congrArg ItemTuple.f4 ht1')
    (fun | ⟨0, _⟩ => congrArg ItemTuple.f1 ht0' | ⟨1, _⟩ => congrArg ItemTuple.f1 ht1')
    (fin2_pair_injective hc0_pos) (fin2_pair_injective hc01)
    (fun | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr hact0) (fun | ⟨0, _⟩ => hact0 | ⟨1, _⟩ => hact1)
  obtain ⟨⟨⟩, s', -, hs', -, -, hpost⟩ := hft.exists_eq
  obtain ⟨-, -, hlv_eq⟩ := slotCode_packSlotCode (qB := P.idBits 2 / 4) (ℓ := P.depth)
    (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hoff_eq : decodeSlotOff dec s.mem c₀ = off₀ := by
    simp only [off₀, decodeSlotOff, show slotCodeLevel dec.shiftBits c₀ = P.depth from hlv_eq,
      show dec.depth = P.depth from rfl, show ¬ P.depth ≤ 1 by omega, Nat.lt_irrefl, ↓reduceIte]
  exact ⟨2 ^ w, 2 ^ L, w, h, s, realizesBounded_pass2Relocate, hpre,
    hs'.symm ▸ hpost.relocated ⟨0, by decide⟩,
    hs'.symm ▸ (hpost.relocated ⟨1, by decide⟩).trans ((ite_eq_right (Nat.ne_of_gt hc0_pos)).trans
      ((congrArg (fun o => readBitsAt tl.mm.streamBase o (valLowBitsOf h) w s.mem) hoff_eq).trans
        ((hinit_eq off₀ _ (Or.inr (hrf.pool.hdir_val.trans hvp_dec))).trans
          (readBitsAt_writeBitsAt_self _ _ _ _ _
            ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right Nat.two_pos hlv1))))))⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
