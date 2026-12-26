/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.WordRAM.Resizable.PageUnperm
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PairStreamProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.RWConfined
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega.Facts
import CslibFrontier.Tactic.ValidProg

/-!
# Bit-Packed Page-Arena Layout, Accessors, and `O(1)` Virtual Translation (`PageArenaBaseProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`, motivated by [Bender, Farach-Colton,
J. Kuszmaul, and W. Kuszmaul, SOSA 2024][BenderFarachColtonKuszmaulKuszmaul2024].
All definitions and theorems in this module are **original** adaptations of the SOSA 2024
page-arena layout and virtual-to-physical translation to bit-packed arrays on the Resizable
Word RAM.

It defines the `word_enc_structure`-encoded `PageArenaLayout` (with parameterized 14-word
scalar header `[hdrBase, hdrBase + 14)`), pure `PageUnpermState` / `PagePairState` extraction,
factored scalar and bit-packed metadata primitives over `BitPackedArrayProg`, and `O(1)`
virtual-to-physical translation (`pageToPhysBoundedProg`, `pageReadVirtBoundedProg`,
`pageWriteVirtBoundedProg`), all certified with `RealizesBounded .exact` (`¬ReadsWidth`),
`Memory.RWConfined`, and `Memory.FramedTriple`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaLayout`,
  `encPageArenaLayout`, `PageArenaLayout.Valid`, `PageArenaLayout.metaSet`,
  `PageArenaLayout.itemSet`, `PageArenaLayout.ownedSet`, `PageArenaLayout.inFrontier`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.extractPagePair`,
  `extractPageUnperm`, `arenaPairAt`, `decodePageJob`, `encodePageJob`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageToPhysBoundedProg`,
  `pageReadVirtBoundedProg`, `pageWriteVirtBoundedProg`, `pageSwapPhysProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.decodePageJob_eq_idle_iff`,
  `extractPageUnperm_congr`, `extractPageUnperm_of_clean`,
  `extractPageUnperm_of_dir`, `extractPageUnperm_of_tail`, `extractPageUnperm_of_job`,
  `extractPageUnperm_of_sideMeta`, `extractPagePair_writePageOf`, `extractPagePair_writeOwner`,
  `extractPagePair_writeTailRes`, `extractPagePair_writeTailOwner`, `arenaPairAt_congr`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageToPhys`,
  `pageToPhysBoundedProg_framedTriple`, `realizesBounded_pageReadVirt`,
  `pageReadVirtBoundedProg_framedTriple`, `realizesBounded_pageWriteVirt`,
  `pageWriteVirtBoundedProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: `PageArenaLayout`, Regions, and Static Validity -/

/-- 12-word layout descriptor for a concurrent two-sided `PageUnpermState` arena. -/
structure PageArenaLayout where
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Quotient bit-width `qBits ≤ w` of the shared physical pair stream. -/
  qBits : ℕ
  /-- Value bit-width `vBits ≤ w` of the shared physical pair stream. -/
  vBits : ℕ
  /-- Entry bit-width `ptrB ≤ w` for packed directory and tail arrays. -/
  ptrB : ℕ
  /-- Page size `pgB` (`32 ≤ pgB`). -/
  pgB : ℕ
  /-- Directory page capacity `maxPages` (`4 ≤ maxPages`). -/
  maxPages : ℕ
  /-- Current physical pair capacity `nCap`. -/
  nCap : ℕ
  /-- Base word address used for `offDir` and `offTail` (and split cursor in `SlotIo`). -/
  metaBase : ℕ
  /-- Base word address of the 14-word scalar header `[hdrBase, hdrBase + 14)`. -/
  hdrBase : ℕ
  /-- Relative word offset from `metaBase` to the packed page directory (`4 * maxPages`). -/
  offDir : ℕ
  /-- Relative word offset from `metaBase` to the packed tail ring directory (`16 * pgB`). -/
  offTail : ℕ
  /-- Base word address of the shared physical `(qBits, vBits)` pair stream. -/
  itemBase : ℕ
  deriving DecidableEq

/-- Faithful 12-word register encoding of `PageArenaLayout`. -/
word_enc_structure encPageArenaLayout : PageArenaLayout where
  w : wordWords, qBits : wordWords, vBits : wordWords, ptrB : wordWords,
  pgB : wordWords, maxPages : wordWords, nCap : wordWords, metaBase : wordWords,
  hdrBase : wordWords, offDir : wordWords, offTail : wordWords, itemBase : wordWords

instance : WordEncoding PageArenaLayout := ⟨12, encPageArenaLayout⟩

namespace PageArenaLayout

/-- Scalar header word interval `[hdrBase, hdrBase + 14)` owned by `L`. -/
@[expose] def hdrSet (L : PageArenaLayout) : Set ℕ :=
  Set.Ico L.hdrBase (L.hdrBase + 14)

/-- Packed page-directory word interval `[metaBase + offDir, ...)` owned by `L`. -/
@[expose] def dirSet (L : PageArenaLayout) : Set ℕ :=
  Set.Ico (L.metaBase + L.offDir)
    (L.metaBase + L.offDir + packedWords (4 * L.maxPages) L.ptrB L.w)

/-- Packed tail-ring word interval `[metaBase + offTail, ...)` owned by `L`. -/
@[expose] def tailSet (L : PageArenaLayout) : Set ℕ :=
  Set.Ico (L.metaBase + L.offTail)
    (L.metaBase + L.offTail + packedWords (16 * L.pgB) L.ptrB L.w)

/-- Metadata word set (scalars, page directory, and tail ring) owned by `L`. -/
@[expose] def metaSet (L : PageArenaLayout) : Set ℕ :=
  L.hdrSet ∪ L.dirSet ∪ L.tailSet

/-- Physical pair-stream word interval `[itemBase, itemBase + packedWords ...)` owned by `L`. -/
@[expose] def itemSet (L : PageArenaLayout) : Set ℕ :=
  Set.Ico L.itemBase (L.itemBase + packedWords L.nCap (L.qBits + L.vBits) L.w)

/-- Combined metadata and pair-stream word set owned by `L`. -/
@[expose] def ownedSet (L : PageArenaLayout) : Set ℕ :=
  L.metaSet ∪ L.itemSet

/-- Frontier upper-bound predicate certifying that every address of `L` lies strictly below
`frontier`. -/
@[expose] def inFrontier (L : PageArenaLayout) (frontier : ℕ) : Prop :=
  L.hdrBase + 14 ≤ frontier ∧
  L.metaBase + L.offDir + packedWords (4 * L.maxPages) L.ptrB L.w ≤ frontier ∧
  L.metaBase + L.offTail + packedWords (16 * L.pgB) L.ptrB L.w ≤ frontier ∧
  L.itemBase + packedWords L.nCap (L.qBits + L.vBits) L.w ≤ frontier

/-- Underlying `PairStreamCfg` for `L`'s physical pair stream. -/
@[expose] def pairCfg (L : PageArenaLayout) : PairStreamCfg where
  itemBase := L.itemBase
  qBits := L.qBits
  vBits := L.vBits
  w := L.w

/-- Named static validity predicate for `PageArenaLayout` at word width `w_mach`. -/
structure Valid (L : PageArenaLayout) (w_mach : ℕ) : Prop where
  /-- Layout word width matches `w_mach`. -/
  hwEq : w_mach = L.w
  /-- Pointer bit-width fits in a machine word. -/
  hptrB : L.ptrB ≤ w_mach
  /-- Quotient bit-width fits in a machine word. -/
  hqBits : L.qBits ≤ w_mach
  /-- Value bit-width fits in a machine word. -/
  hvBits : L.vBits ≤ w_mach
  /-- Page size is at least `32`. -/
  hpgB : 32 ≤ L.pgB
  /-- Tail residue indices fit in `ptrB` bits. -/
  hpgTail : 16 * L.pgB < 2 ^ L.ptrB
  /-- Directory holds at least `4` pages. -/
  hmaxPages : 4 ≤ L.maxPages
  /-- Page directory entry indices fit in `ptrB` bits. -/
  hmaxPagesCap : 4 * L.maxPages < 2 ^ L.ptrB
  /-- Physical pair capacity fits within `(maxPages - 2) * pgB`. -/
  hnCapPages : L.nCap ≤ (L.maxPages - 2) * L.pgB
  /-- Pair capacity fits in a machine word. -/
  hnCapFit : L.nCap < 2 ^ w_mach
  /-- Scalar header is disjoint from the packed page directory. -/
  hdisjHdrDir : Disjoint L.hdrSet L.dirSet
  /-- Scalar header is disjoint from the packed tail ring. -/
  hdisjHdrTail : Disjoint L.hdrSet L.tailSet
  /-- Scalar header is disjoint from the physical pair stream. -/
  hdisjHdrItem : Disjoint L.hdrSet L.itemSet
  /-- Packed page directory lies strictly before the packed tail ring. -/
  hdirTail : L.offDir + packedWords (4 * L.maxPages) L.ptrB L.w ≤ L.offTail
  /-- Packed tail ring lies strictly before the physical pair stream. -/
  htailItem : L.metaBase + L.offTail + packedWords (16 * L.pgB) L.ptrB L.w ≤ L.itemBase

theorem Valid.hw_pos {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) : 0 < w :=
  Nat.pos_of_ne_zero fun hw0 => by
    have h := lt_of_lt_of_le hv.hpgTail (Nat.pow_le_pow_right (by decide) hv.hptrB)
    rw [hw0, Nat.pow_zero] at h
    wram_omega [hv.hpgB]

theorem Valid.pow_ptrB_le {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) :
    2 ^ L.ptrB ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by decide) hv.hptrB

/-- Under `L.Valid w`, `L.pgB` is positive (`32 ≤ L.pgB`). -/
theorem Valid.pgB_pos {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) : 0 < L.pgB :=
  Nat.lt_of_lt_of_le (by decide) hv.hpgB

/-- Directory word-width, bit-width, and page-count bounds implied by `L.Valid w`. -/
theorem Valid.dirBounds {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) :
    0 < w ∧ 4 * L.maxPages < 2 ^ w ∧ L.ptrB ≤ w ∧ 4 ≤ L.maxPages :=
  ⟨hv.hw_pos, lt_of_lt_of_le hv.hmaxPagesCap hv.pow_ptrB_le, hv.hptrB, hv.hmaxPages⟩

/-- Tail-table word-width, bit-width, and page-size bounds implied by `L.Valid w`. -/
theorem Valid.tailBounds {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) :
    0 < w ∧ 16 * L.pgB < 2 ^ w ∧ L.ptrB ≤ w ∧ 32 ≤ L.pgB :=
  ⟨hv.hw_pos, lt_of_lt_of_le hv.hpgTail hv.pow_ptrB_le, hv.hptrB, hv.hpgB⟩

theorem Valid.disjoint_item_meta {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) :
    Disjoint L.itemSet L.metaSet := by
  refine Set.disjoint_left.mpr fun _ ha => ?_
  rintro ((hh | h) | h)
  · exact Set.disjoint_right.mp hv.hdisjHdrItem ha hh
  all_goals
    simp only [itemSet, dirSet, tailSet, Set.mem_Ico] at ha h
    wram_omega [hv.hdirTail, hv.htailItem]

theorem inFrontier.mono {L : PageArenaLayout} {fr₁ fr₂ : ℕ}
    (hf : L.inFrontier fr₁) (hle : fr₁ ≤ fr₂) : L.inFrontier fr₂ := by
  unfold inFrontier at hf ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem inFrontier.mem_owned_lt {L : PageArenaLayout} {fr a : ℕ}
    (hf : L.inFrontier fr) (ha : a ∈ L.ownedSet) : a < fr := by
  obtain ⟨_, _, _, _⟩ := hf
  rcases ha with ((h | h) | h) | h <;> exact lt_of_lt_of_le h.2 (by assumption)

end PageArenaLayout

/-! ## Section 2: `PageJob` Encoding, `extractPageUnperm`, and Congruence -/

/-- Decode `(jobKind, jobSide, jobCur)` scalar words into `PageJob`. -/
@[expose] def decodePageJob (kind sideNat cur : ℕ) : PageJob :=
  let s := decide (sideNat ≠ 0)
  if kind = 1 then .promote s cur
  else if kind = 2 then .demoteSwap s cur
  else if kind = 3 then .demoteBuild s cur
  else .idle

/-- Encode the tag word of `PageJob` (`0 = idle`, `1 = promote`, `2 = demoteSwap`,
`3 = demoteBuild`). -/
@[expose] def encodePageJobKind : PageJob → ℕ
  | .idle => 0
  | .promote _ _ => 1
  | .demoteSwap _ _ => 2
  | .demoteBuild _ _ => 3

/-- Encode the side bit of `PageJob`. -/
@[expose] def encodePageJobSide : PageJob → ℕ
  | .idle => 0
  | .promote s _ | .demoteSwap s _ | .demoteBuild s _ => if s then 1 else 0

/-- Encode the intra-page progress cursor of `PageJob`. -/
@[expose] def encodePageJobCur : PageJob → ℕ
  | .idle => 0
  | .promote _ cur | .demoteSwap _ cur | .demoteBuild _ cur => cur

/-- Encode `PageJob` into canonical `(jobKind, jobSide, jobCur)` words. -/
@[expose] def encodePageJob (j : PageJob) : ℕ × (ℕ × ℕ) :=
  (encodePageJobKind j, (encodePageJobSide j, encodePageJobCur j))

@[simp] theorem decodePageJob_encodePageJob (j : PageJob) :
    decodePageJob (encodePageJobKind j) (encodePageJobSide j) (encodePageJobCur j) = j := by
  cases j with
  | idle => rfl
  | promote s _ | demoteSwap s _ | demoteBuild s _ => cases s <;> rfl

/-- Characterization of when `decodePageJob` decodes to `PageJob.idle`. -/
theorem decodePageJob_eq_idle_iff (kind sideNat cur : ℕ) :
    decodePageJob kind sideNat cur = .idle ↔ kind = 0 ∨ 4 ≤ kind := by
  unfold decodePageJob
  split_ifs <;> simp_all
  omega

/-- Extract `PagePairState` from memory words according to `L`. -/
@[expose] def extractPagePair (L : PageArenaLayout) (mem : ℕ → ℕ) : PagePairState where
  pageSize := mem (L.hdrBase + 2)
  fullPages := fun side => if side then mem (L.hdrBase + 4) else mem (L.hdrBase + 3)
  tailCount := fun side => if side then mem (L.hdrBase + 6) else mem (L.hdrBase + 5)
  tailHead := fun side => if side then mem (L.hdrBase + 8) else mem (L.hdrBase + 7)
  pageOf := fun side vp =>
    if vp < L.maxPages then
      readPacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * vp + Bool.rec 0 1 side)
    else 0
  ownerSide := fun P =>
    if P < L.maxPages then
      decide (readPacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) ≠ 0)
    else false
  ownerVp := fun P =>
    if P < L.maxPages then
      readPacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 3)
    else 0
  tailRes := fun side k =>
    if k < 4 * L.pgB then
      readPacked (L.metaBase + L.offTail) L.ptrB L.w mem (4 * L.pgB * Bool.rec 0 1 side + k)
    else 0
  tailOwnerSide := fun res =>
    if res < 8 * L.pgB then
      decide (readPacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) % 2 = 1)
    else false
  tailOwnerRing := fun res =>
    if res < 8 * L.pgB then
      readPacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) / 2
    else 0
  job := decodePageJob (mem (L.hdrBase + 9)) (mem (L.hdrBase + 10)) (mem (L.hdrBase + 11))

/-- Extract `PageUnpermState` from memory words according to `L`. -/
@[expose] def extractPageUnperm (L : PageArenaLayout) (mem : ℕ → ℕ) : PageUnpermState where
  st := extractPagePair L mem
  cleanPhase := mem (L.hdrBase + 0)
  cleanVp := mem (L.hdrBase + 1)
  cleanOff := mem (L.hdrBase + 12)

/-- Read physical pair `(q, v)` at physical slot `p` in `L`'s shared item stream. -/
@[expose] def arenaPairAt (L : PageArenaLayout) (mem : ℕ → ℕ) (p : ℕ) : ℕ × ℕ :=
  (pairQuotAt L.itemBase L.qBits L.vBits L.w mem p,
   pairValAt L.itemBase L.qBits L.vBits L.w mem p)

private theorem readPacked_writePacked_ite {base k w : ℕ} (hw : 0 < w)
    (mem : ℕ → ℕ) {idx val : ℕ} (hval : val < 2 ^ k) (j : ℕ) :
    readPacked base k w (writePacked base k w mem idx val) j =
      if j = idx then val else readPacked base k w mem j := by
  by_cases h : j = idx
  · subst h
    rw [ite_eq_left rfl, readPacked_writePacked_self base k w mem j hval]
  · rw [ite_eq_right h, readPacked_writePacked_of_ne hw mem h val]

private theorem extractPagePair_dir_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hd : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d) :
    (extractPagePair L m₁).pageOf = (extractPagePair L m₂).pageOf ∧
    (extractPagePair L m₁).ownerSide = (extractPagePair L m₂).ownerSide ∧
    (extractPagePair L m₁).ownerVp = (extractPagePair L m₂).ownerVp := by
  refine ⟨funext₂ fun s _ => ?_, funext fun _ => ?_, funext fun _ => ?_⟩ <;>
    dsimp only [extractPagePair]
  · cases s <;> grind
  all_goals grind

private theorem extractPagePair_tail_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (ht : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t) :
    (extractPagePair L m₁).tailRes = (extractPagePair L m₂).tailRes ∧
    (extractPagePair L m₁).tailOwnerSide = (extractPagePair L m₂).tailOwnerSide ∧
    (extractPagePair L m₁).tailOwnerRing = (extractPagePair L m₂).tailOwnerRing := by
  refine ⟨funext₂ fun s _ => ?_, funext fun _ => ?_, funext fun _ => ?_⟩ <;>
    dsimp only [extractPagePair]
  · cases s <;> grind
  all_goals grind

/-- Update the directory components of `extractPagePair` after writing one `pageOf` slot. -/
theorem extractPagePair_writePageOf {L : PageArenaLayout} (hw : 0 < L.w)
    (mem : ℕ → ℕ) (side : Bool) {vp val : ℕ} (hvp : vp < L.maxPages)
    (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem
      (4 * vp + Bool.rec 0 1 side) val
    (extractPagePair L m').pageOf = (fun s' vp' =>
      if s' = side ∧ vp' = vp then val else (extractPagePair L mem).pageOf s' vp') ∧
    (extractPagePair L m').ownerSide = (extractPagePair L mem).ownerSide ∧
    (extractPagePair L m').ownerVp = (extractPagePair L mem).ownerVp := by
  have hr := readPacked_writePacked_ite (base := L.metaBase + L.offDir) hw mem
    (idx := 4 * vp + Bool.rec 0 1 side) hval
  refine ⟨funext₂ fun s' _ => ?_, funext fun _ => ?_, funext fun _ => ?_⟩ <;>
    simp only [extractPagePair, hr]
  · cases side <;> cases s' <;> grind
  all_goals cases side <;> grind

/-- Update the directory components of `extractPagePair` after writing an owner pair. -/
theorem extractPagePair_writeOwner {L : PageArenaLayout} (hw : 0 < L.w)
    (mem : ℕ → ℕ) {P sb vp : ℕ} (hP : P < L.maxPages) (hsb : sb < 2 ^ L.ptrB)
    (hvp : vp < 2 ^ L.ptrB) :
    let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) sb
    let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * P + 3) vp
    (extractPagePair L m₂).pageOf = (extractPagePair L mem).pageOf ∧
    (extractPagePair L m₂).ownerSide =
      Function.update (extractPagePair L mem).ownerSide P (decide (sb ≠ 0)) ∧
    (extractPagePair L m₂).ownerVp =
      Function.update (extractPagePair L mem).ownerVp P vp := by
  have h1 := readPacked_writePacked_ite (base := L.metaBase + L.offDir) hw mem
    (idx := 4 * P + 2) hsb
  have h2 := readPacked_writePacked_ite (base := L.metaBase + L.offDir) hw
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) sb) (idx := 4 * P + 3) hvp
  refine ⟨funext₂ fun s' _ => ?_, funext fun _ => ?_, funext fun _ => ?_⟩ <;>
    simp only [extractPagePair, h2, h1]
  · cases s' <;> grind
  all_goals grind

/-- Update the tail components of `extractPagePair` after writing one `tailRes` slot. -/
theorem extractPagePair_writeTailRes {L : PageArenaLayout} (hw : 0 < L.w)
    (mem : ℕ → ℕ) (side : Bool) {k val : ℕ} (hk : k < 4 * L.pgB) (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
      (4 * L.pgB * Bool.rec 0 1 side + k) val
    (extractPagePair L m').tailRes = (fun s' k' =>
      if s' = side ∧ k' = k then val else (extractPagePair L mem).tailRes s' k') ∧
    (extractPagePair L m').tailOwnerSide = (extractPagePair L mem).tailOwnerSide ∧
    (extractPagePair L m').tailOwnerRing = (extractPagePair L mem).tailOwnerRing := by
  have hr := readPacked_writePacked_ite (base := L.metaBase + L.offTail) hw mem
    (idx := 4 * L.pgB * Bool.rec 0 1 side + k) hval
  refine ⟨funext₂ fun s' _ => ?_, funext fun _ => ?_, funext fun _ => ?_⟩ <;>
    simp only [extractPagePair, hr]
  · cases side <;> cases s' <;> grind
  all_goals cases side <;> grind

/-- Update the tail components of `extractPagePair` after writing one `tailOwner` slot. -/
theorem extractPagePair_writeTailOwner {L : PageArenaLayout} (hw : 0 < L.w)
    (mem : ℕ → ℕ) (side : Bool) {res k : ℕ} (hres : res < 8 * L.pgB)
    (henc : 2 * k + Bool.rec 0 1 side < 2 ^ L.ptrB) :
    let enc := 2 * k + Bool.rec 0 1 side
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) enc
    (extractPagePair L m').tailRes = (extractPagePair L mem).tailRes ∧
    (extractPagePair L m').tailOwnerSide =
      Function.update (extractPagePair L mem).tailOwnerSide res side ∧
    (extractPagePair L m').tailOwnerRing =
      Function.update (extractPagePair L mem).tailOwnerRing res k := by
  have hr := readPacked_writePacked_ite (base := L.metaBase + L.offTail) hw mem
    (idx := 8 * L.pgB + res) henc
  refine ⟨funext₂ fun s' _ => ?_, funext fun _ => ?_, funext fun _ => ?_⟩ <;>
    simp only [extractPagePair, hr]
  · cases s' <;> grind
  all_goals cases side <;> grind

private theorem extractPageUnperm_of_parts {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    {fp tc th : Bool → ℕ} {po tr : Bool → ℕ → ℕ} {os tos : ℕ → Bool}
    {ov tor : ℕ → ℕ} {jb : PageJob}
    (hc : ∀ k, k ≤ 2 ∨ k = 12 → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hhdr : (extractPagePair L m₁).fullPages = fp ∧
      (extractPagePair L m₁).tailCount = tc ∧ (extractPagePair L m₁).tailHead = th)
    (hdir : (extractPagePair L m₁).pageOf = po ∧
      (extractPagePair L m₁).ownerSide = os ∧ (extractPagePair L m₁).ownerVp = ov)
    (htail : (extractPagePair L m₁).tailRes = tr ∧
      (extractPagePair L m₁).tailOwnerSide = tos ∧ (extractPagePair L m₁).tailOwnerRing = tor)
    (hjb : (extractPagePair L m₁).job = jb) :
    extractPageUnperm L m₁ = ⟨⟨m₂ (L.hdrBase + 2), fp, tc, th, po, os, ov, tr, tos, tor, jb⟩,
      m₂ (L.hdrBase + 0), m₂ (L.hdrBase + 1), m₂ (L.hdrBase + 12)⟩ := by
  obtain ⟨hfp, htc, hth⟩ := hhdr
  obtain ⟨hpo, hos, hov⟩ := hdir
  obtain ⟨htr, htos, htor⟩ := htail
  exact (PageUnpermState.mk.injEq ..).mpr ⟨(PagePairState.mk.injEq ..).mpr
    ⟨hc 2 (by decide), hfp, htc, hth, hpo, hos, hov, htr, htos, htor, hjb⟩,
    hc 0 (by decide), hc 1 (by decide), hc 12 (by decide)⟩

private theorem extractPagePair_hdr_fields_eq {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k, 3 ≤ k → k ≤ 8 → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k)) :
    (extractPagePair L m₁).fullPages = (extractPagePair L m₂).fullPages ∧
    (extractPagePair L m₁).tailCount = (extractPagePair L m₂).tailCount ∧
    (extractPagePair L m₁).tailHead = (extractPagePair L m₂).tailHead := by
  refine ⟨funext fun side => ?_, funext fun side => ?_, funext fun side => ?_⟩ <;>
    cases side <;> exact hh _ (by decide) (by decide)

private theorem extractPagePair_job_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k, 9 ≤ k → k ≤ 11 → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k)) :
    (extractPagePair L m₁).job = (extractPagePair L m₂).job := by
  dsimp only [extractPagePair]
  rw [hh 9 (by decide) (by decide), hh 10 (by decide) (by decide), hh 11 (by decide) (by decide)]

/-- Update the directory components of `extractPageUnperm` when headers and tail reads agree. -/
theorem extractPageUnperm_of_dir {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 13, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    {po : Bool → ℕ → ℕ} {os : ℕ → Bool} {ov : ℕ → ℕ}
    (hdir : (extractPagePair L m₁).pageOf = po ∧
      (extractPagePair L m₁).ownerSide = os ∧ (extractPagePair L m₁).ownerVp = ov)
    (htail : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          pageOf := po, ownerSide := os, ownerVp := ov } } :=
  extractPageUnperm_of_parts (fun k _ => hh k (by omega))
    (extractPagePair_hdr_fields_eq fun k _ _ => hh k (by omega)) hdir
    (extractPagePair_tail_eq_of htail) (extractPagePair_job_eq_of fun k _ _ => hh k (by omega))

/-- Update the tail components of `extractPageUnperm` when headers and directory reads agree. -/
theorem extractPageUnperm_of_tail {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 13, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hdir : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d)
    {tr : Bool → ℕ → ℕ} {tos : ℕ → Bool} {tor : ℕ → ℕ}
    (htail : (extractPagePair L m₁).tailRes = tr ∧
      (extractPagePair L m₁).tailOwnerSide = tos ∧
      (extractPagePair L m₁).tailOwnerRing = tor) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          tailRes := tr, tailOwnerSide := tos, tailOwnerRing := tor } } :=
  extractPageUnperm_of_parts (fun k _ => hh k (by omega))
    (extractPagePair_hdr_fields_eq fun k _ _ => hh k (by omega)) (extractPagePair_dir_eq_of hdir)
    htail (extractPagePair_job_eq_of fun k _ _ => hh k (by omega))

/-- Update the active `job` of `extractPageUnperm` when non-job headers, directory, and tail
reads agree. -/
theorem extractPageUnperm_of_job {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 13, k ≠ 9 → k ≠ 10 → k ≠ 11 → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hdir : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d)
    (htail : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t)
    {jb : PageJob} (hjb : (extractPagePair L m₁).job = jb) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with job := jb } } :=
  extractPageUnperm_of_parts (fun k _ => hh k (by omega) (by omega) (by omega) (by omega))
    (extractPagePair_hdr_fields_eq fun k _ _ => hh k (by omega) (by omega) (by omega) (by omega))
    (extractPagePair_dir_eq_of hdir) (extractPagePair_tail_eq_of htail) hjb

/-- Update the per-side scalar metadata (`fullPages`, `tailCount`, `tailHead`) of
`extractPageUnperm` when non-side headers, directory, and tail reads agree. -/
theorem extractPageUnperm_of_sideMeta {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 13, k < 3 ∨ 8 < k → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hdir : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d)
    (htail : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t)
    {fp tc th : Bool → ℕ}
    (hfp : (extractPagePair L m₁).fullPages = fp)
    (htc : (extractPagePair L m₁).tailCount = tc)
    (hth : (extractPagePair L m₁).tailHead = th) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          fullPages := fp, tailCount := tc, tailHead := th } } :=
  extractPageUnperm_of_parts (fun k _ => hh k (by omega) (by omega)) ⟨hfp, htc, hth⟩
    (extractPagePair_dir_eq_of hdir) (extractPagePair_tail_eq_of htail)
    (extractPagePair_job_eq_of fun k _ _ => hh k (by omega) (by omega))

/-- Update `extractPageUnperm` when only the clean headers (`0, 1, 12`) may differ while headers
`2..11`, `L.dirSet`, and `L.tailSet` agree. -/
theorem extractPageUnperm_of_clean {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ} (hw : 0 < L.w)
    (hh : ∀ k, 2 ≤ k → k ≤ 11 → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hdir : ∀ a ∈ L.dirSet, m₁ a = m₂ a) (htail : ∀ a ∈ L.tailSet, m₁ a = m₂ a) :
    extractPageUnperm L m₁ =
      ⟨extractPagePair L m₂, m₁ (L.hdrBase + 0), m₁ (L.hdrBase + 1), m₁ (L.hdrBase + 12)⟩ := by
  obtain ⟨hfp, htc, hth⟩ := extractPagePair_hdr_fields_eq fun k _ _ => hh k (by omega) (by omega)
  obtain ⟨hpo, hos, hov⟩ := extractPagePair_dir_eq_of (L := L) fun _ h => readPacked_congr hw hdir h
  obtain ⟨htr, htos, htor⟩ :=
    extractPagePair_tail_eq_of (L := L) fun _ h => readPacked_congr hw htail h
  exact congrArg (PageUnpermState.mk · _ _ _) ((PagePairState.mk.injEq ..).mpr
    ⟨hh 2 (by decide) (by decide), hfp, htc, hth, hpo, hos, hov, htr, htos, htor,
      extractPagePair_job_eq_of fun k _ _ => hh k (by omega) (by omega)⟩)

/-- Congruence: `extractPageUnperm L` depends only on memory inside `L.metaSet`. -/
theorem extractPageUnperm_congr {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ} (hw : 0 < L.w)
    (heq : ∀ a ∈ L.metaSet, m₁ a = m₂ a) :
    extractPageUnperm L m₁ = extractPageUnperm L m₂ :=
  extractPageUnperm_of_dir (fun _ _ => heq _ (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
    (extractPagePair_dir_eq_of fun _ h =>
      readPacked_congr hw (fun _ ha => heq _ (Or.inl (Or.inr ha))) h)
    (fun _ h => readPacked_congr hw (fun _ ha => heq _ (Or.inr ha)) h)

/-- Congruence: `arenaPairAt L · p` (`p < L.nCap`) depends only on `L.itemSet`. -/
theorem arenaPairAt_congr {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ} (hw : 0 < L.w)
    (heq : ∀ a ∈ L.itemSet, m₁ a = m₂ a) {p : ℕ} (hp : p < L.nCap) :
    arenaPairAt L m₁ p = arenaPairAt L m₂ p := by
  have hQ := wOffQ_add_one_lt_packedWords (n := L.nCap) (q_bits := L.qBits)
    (v_bits := L.vBits) hw hp
  have hV := wOffV_add_one_lt_packedWords (n := L.nCap) (q_bits := L.qBits)
    (v_bits := L.vBits) hw hp
  have hm (wOff : ℕ) (hwOff : wOff + 1 < packedWords L.nCap (L.qBits + L.vBits) L.w) (bOff k : ℕ) :
      readBitSlice L.itemBase wOff bOff k L.w m₁ = readBitSlice L.itemBase wOff bOff k L.w m₂ :=
    readBitSlice_congr (heq _ ⟨Nat.le_add_right _ _, by omega⟩) (heq _ ⟨by omega, by omega⟩)
  exact Prod.ext (hm _ hQ _ _) (hm _ hV _ _)

theorem extractPageUnperm_of_modifies_disjoint {L : PageArenaLayout} {W : Set ℕ}
    {s t : Memory.State} (hw : 0 < L.w) (hfr : L.inFrontier s.frontier)
    (hdisj : Disjoint W L.metaSet) (hmod : Memory.Modifies W s t) :
    extractPageUnperm L t.mem = extractPageUnperm L s.mem :=
  extractPageUnperm_congr hw fun _ ha =>
    hmod.mem_eq_of_disjoint hdisj (hfr.mem_owned_lt (Or.inl ha)) ha

theorem arenaPairAt_of_modifies_disjoint {L : PageArenaLayout} {W : Set ℕ}
    {s t : Memory.State} (hw : 0 < L.w) (hfr : L.inFrontier s.frontier)
    (hdisj : Disjoint W L.itemSet) (hmod : Memory.Modifies W s t) {p : ℕ} (hp : p < L.nCap) :
    arenaPairAt L t.mem p = arenaPairAt L s.mem p :=
  arenaPairAt_congr hw
    (fun _ ha => hmod.mem_eq_of_disjoint hdisj (hfr.mem_owned_lt (Or.inr ha)) ha) hp

/-! ## Section 3: Factored Scalar & Packed Metadata Accessors (`¬ReadsWidth`) -/

/-- Generic 2-word scalar reader (`Memory.read a₁`, `Memory.read a₂`). -/
@[expose] def pageReadScalarPairProg : ℕ × ℕ → Memory.Prog (ℕ × ℕ)
  | (a₁, a₂) => do
    let x ← Memory.read a₁
    let y ← Memory.read a₂
    pure (x, y)

@[simp] theorem clientResult_pageReadScalarPairProg (a₁ a₂ : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (pageReadScalarPairProg (a₁, a₂)) = (s.mem a₁, s.mem a₂) :=
  rfl

theorem clientState_pageReadScalarPairProg (x : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadScalarPairProg x) = s := by
  rcases x with ⟨_, _⟩
  rfl

@[simp] theorem memoryCost_pageReadScalarPairProg (x : ℕ × ℕ) (s : Memory.State) :
    memoryCost (pageReadScalarPairProg x) s = 2 := by
  rcases x with ⟨a₁, a₂⟩
  prog_cost [pageReadScalarPairProg]

private theorem clientResult_bind_pageReadScalarPairProg {α : Type} (a₁ a₂ : ℕ) (s : Memory.State)
    (k : ℕ × ℕ → Memory.Prog α) :
    (Memory.spec 0).clientResult s (pageReadScalarPairProg (a₁, a₂) >>= k) =
      (Memory.spec 0).clientResult s (k (s.mem a₁, s.mem a₂)) := by
  rw [StateTransitionSpec.clientResult_bind, clientResult_pageReadScalarPairProg,
    clientState_pageReadScalarPairProg]

theorem rwConfined_pageReadScalarPairProg (a₁ a₂ : ℕ) {R : Set ℕ} {s : Memory.State}
    (h₁ : a₁ ∈ R) (h₂ : a₂ ∈ R) :
    Memory.RWConfined R ∅ s (pageReadScalarPairProg (a₁, a₂)) :=
  .read_bind h₁ (.read_bind h₂ (.pure _))

theorem realizesBounded_pageReadScalarPair :
    RealizesBounded .exact pageReadScalarPairProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      (fun _ (a₁, a₂) s => a₁ < s.frontier ∧ a₂ < s.frontier) (fun _ _ => 0) := by
  realize

theorem pageReadScalarPairProg_framedTriple {w a₁ a₂ : ℕ} {s : Memory.State}
    (h₁ : a₁ < s.frontier) (h₂ : a₂ < s.frontier) :
    Memory.FramedTriple w s (pageReadScalarPairProg (a₁, a₂)) 2 ∅
      fun r t => r = (s.mem a₁, s.mem a₂) ∧ t = s := by
  unfold pageReadScalarPairProg
  framed_triple

/-- Generic 3-word scalar writer (`Memory.write a₁ v₁`, `write a₂ v₂`, `write a₃ v₃`). -/
@[expose] def pageWriteScalarTripleProg : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | ((a₁, (a₂, a₃)), (v₁, (v₂, v₃))) => do
    Memory.write a₁ v₁
    Memory.write a₂ v₂
    Memory.write a₃ v₃

@[simp] theorem memoryCost_pageWriteScalarTripleProg
    (x : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (pageWriteScalarTripleProg x) s = 3 := by
  rcases x with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
  prog_cost [pageWriteScalarTripleProg]

theorem rwConfined_pageWriteScalarTripleProg {a₁ a₂ a₃ v₁ v₂ v₃ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (h₁ : a₁ ∈ W) (h₂ : a₂ ∈ W) (h₃ : a₃ ∈ W) :
    Memory.RWConfined R W s (pageWriteScalarTripleProg ((a₁, (a₂, a₃)), (v₁, (v₂, v₃)))) :=
  .write_bind h₁ (.write_bind h₂ (.write h₃))

theorem realizesBounded_pageWriteScalarTriple :
    RealizesBounded .exact pageWriteScalarTripleProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun _ ((a₁, (a₂, a₃)), _) s => a₁ < s.frontier ∧ a₂ < s.frontier ∧ a₃ < s.frontier)
      (fun _ _ => 0) := by
  realize

theorem pageWriteScalarTripleProg_framedTriple {w a₁ a₂ a₃ v₁ v₂ v₃ : ℕ} {S : Set ℕ}
    {s : Memory.State} (h₁ : a₁ < s.frontier) (h₂ : a₂ < s.frontier) (h₃ : a₃ < s.frontier)
    (hv₁ : Fits w v₁) (hv₂ : Fits w v₂) (hv₃ : Fits w v₃)
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (ha₃ : a₃ ∈ S) :
    Memory.FramedTriple w s (pageWriteScalarTripleProg ((a₁, (a₂, a₃)), (v₁, (v₂, v₃)))) 3 S
      fun r t => r = () ∧
        t = ⟨Function.update (Function.update (Function.update s.mem a₁ v₁) a₂ v₂) a₃ v₃,
          s.frontier⟩ := by
  unfold pageWriteScalarTripleProg
  framed_triple

private theorem dirPackedPre_of_valid {L : PageArenaLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hmem : Memory.WellFormed w s)
    (hidx : idx < 4 * L.maxPages) :
    ∃ N, w = L.w ∧ 0 < w ∧ L.ptrB ≤ w ∧ idx < N ∧
      Fits w (L.metaBase + L.offDir + packedWords N L.ptrB w) :=
  ⟨4 * L.maxPages, hv.hwEq, hv.hw_pos, hv.hptrB, hidx,
    (hv.hwEq ▸ hfr.2.1).trans_lt hmem.frontier_fits⟩

private theorem tailPackedPre_of_valid {L : PageArenaLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hmem : Memory.WellFormed w s)
    (hidx : idx < 16 * L.pgB) :
    ∃ N, w = L.w ∧ 0 < w ∧ L.ptrB ≤ w ∧ idx < N ∧
      Fits w (L.metaBase + L.offTail + packedWords N L.ptrB w) :=
  ⟨16 * L.pgB, hv.hwEq, hv.hw_pos, hv.hptrB, hidx,
    (hv.hwEq ▸ hfr.2.2.1).trans_lt hmem.frontier_fits⟩

private theorem framedTriple_of_rwConfined_meta {α : Type} {L : PageArenaLayout}
    {s : Memory.State} {p : Memory.Prog α} {cost : ℕ} {v : α}
    (hfr : L.inFrontier s.frontier) (hrw : Memory.RWConfined L.metaSet ∅ s p)
    (hres : (Memory.spec 0).clientResult s p = v) (hcost : memoryCost p s ≤ cost) :
    Memory.FramedTriple L.w s p cost ∅ fun r t => r = v ∧ t = s := by
  have hvh := rwConfined_readOnly_validHistory (w := L.w) hrw
    fun a ha => hfr.mem_owned_lt (Or.inl ha)
  exact Memory.FramedTriple.of_readOnly hvh hrw.clientState_eq_of_empty hres hcost

/-- Read `pageOf side vp` from the packed `offDir` page directory. -/
@[expose] def pageReadPageOfProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sb, vp)) =>
    if vp < L.maxPages then
      readPackedGenProg (((L.metaBase, L.offDir), (L.ptrB, L.w)),
        4 * vp + if sb = 0 then 0 else 1)
    else
      pure 0

theorem clientState_pageReadPageOfProg (x : PageArenaLayout × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadPageOfProg x) = s := by
  dsimp only [pageReadPageOfProg, readPackedGenProg]
  split_ifs <;> rfl

@[simp] theorem clientResult_pageReadPageOfProg {L : PageArenaLayout} (side : Bool) {vp : ℕ}
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (pageReadPageOfProg (L, (if side then 1 else 0, vp))) =
      (extractPagePair L s.mem).pageOf side vp := by
  dsimp only [pageReadPageOfProg, readPackedGenProg, extractPagePair]
  by_cases hvp : vp < L.maxPages <;> cases side <;> simp only [hvp, ↓reduceIte] <;> rfl

private theorem clientResult_bind_pageReadPageOfProg {α : Type} {L : PageArenaLayout} (side : Bool)
    {vp : ℕ} (s : Memory.State) (k : ℕ → Memory.Prog α) :
    (Memory.spec 0).clientResult s
        (pageReadPageOfProg (L, (if side then 1 else 0, vp)) >>= k) =
      (Memory.spec 0).clientResult s (k ((extractPagePair L s.mem).pageOf side vp)) := by
  rw [StateTransitionSpec.clientResult_bind, clientResult_pageReadPageOfProg,
    clientState_pageReadPageOfProg]

theorem rwConfined_pageReadPageOfProg {L : PageArenaLayout} {sb vp : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadPageOfProg (L, (sb, vp))) :=
  .ite (fun _ => rwConfined_readPackedGen hw (by split_ifs <;> omega) hR) fun _ => .pure _

theorem realizesBounded_pageReadPageOf :
    RealizesBounded .exact pageReadPageOfProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen] cases ⟨L, sb, vp⟩
  all_goals first
    | exact dirPackedPre_of_valid h.1 h.2 hmem (by split_ifs <;> omega)
    | wram_omega [h.1.dirBounds]

/-- `pageReadPageOfProg` issues at most `2` memory operations. -/
theorem memoryCost_pageReadPageOfProg_le (x : PageArenaLayout × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (pageReadPageOfProg x) s ≤ 2 :=
  memoryCost_ite_le (memoryCost_readPackedGen _ _).le (Nat.zero_le _)

theorem pageReadPageOfProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) (side : Bool) {vp : ℕ} :
    Memory.FramedTriple L.w s (pageReadPageOfProg (L, (if side then 1 else 0, vp))) 2 ∅
      fun r t => r = (extractPagePair L s.mem).pageOf side vp ∧ t = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageReadPageOfProg hvL.hw_pos fun _ ha => Or.inl (Or.inr ha))
    (clientResult_pageReadPageOfProg side s) (memoryCost_pageReadPageOfProg_le _ s)

/-- Write `pageOf side vp := val` into the packed `offDir` page directory. -/
@[expose] def pageWritePageOfProg : (PageArenaLayout × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((L, (sb, vp)), val) =>
    if vp < L.maxPages then
      writePackedGenProg ((((L.metaBase, L.offDir), (L.ptrB, L.w)),
        4 * vp + if sb = 0 then 0 else 1), val)
    else
      pure ()

@[simp] theorem memoryCost_pageWritePageOfProg {L : PageArenaLayout} {sb vp val : ℕ}
    {s : Memory.State} (hvp : vp < L.maxPages) :
    memoryCost (pageWritePageOfProg ((L, (sb, vp)), val)) s = 4 := by
  rw [pageWritePageOfProg, ite_eq_left hvp, memoryCost_writePackedGen]

theorem rwConfined_pageWritePageOfProg {L : PageArenaLayout} {sb vp val : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageWritePageOfProg ((L, (sb, vp)), val)) :=
  .ite (fun _ => rwConfined_writePackedGen hw (by split_ifs <;> omega) hR hW) fun _ => .pure _

theorem realizesBounded_pageWritePageOf :
    RealizesBounded .exact pageWritePageOfProg
      (WordEncoding.encode (α := (PageArenaLayout × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen] cases ⟨⟨L, sb, vp⟩, val⟩
  all_goals first
    | exact dirPackedPre_of_valid h.1 h.2 hmem (by split_ifs <;> omega)
    | wram_omega [h.1.dirBounds]

theorem pageWritePageOfProg_framedTriple {L : PageArenaLayout} {sb vp val : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hvp : vp < L.maxPages)
    (hsub : L.dirSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWritePageOfProg ((L, (sb, vp)), val)) 4 S
      fun r t => r = () ∧ t = ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem
        (4 * vp + if sb = 0 then 0 else 1) val, s.frontier⟩ := by
  obtain ⟨_, hdir, _⟩ := hfr
  rw [pageWritePageOfProg, ite_eq_left hvp]
  exact framedTriple_writePackedGen hvL.hw_pos hvL.hptrB (by split_ifs <;> omega) hwf hdir hsub

/-- Read `(ownerSide P, ownerVp P)` of physical page `P` from `offDir`. -/
@[expose] def pageReadOwnerProg : PageArenaLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, P) =>
    if P < L.maxPages then do
      let sRaw ← readPackedGenProg (((L.metaBase, L.offDir), (L.ptrB, L.w)), 4 * P + 2)
      let vRaw ← readPackedGenProg (((L.metaBase, L.offDir), (L.ptrB, L.w)), 4 * P + 3)
      pure (if sRaw = 0 then 0 else 1, vRaw)
    else
      pure (0, 0)

theorem clientState_pageReadOwnerProg (x : PageArenaLayout × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadOwnerProg x) = s := by
  dsimp only [pageReadOwnerProg, readPackedGenProg]
  split_ifs <;> rfl

theorem rwConfined_pageReadOwnerProg {L : PageArenaLayout} {P : ℕ} {R : Set ℕ} {s : Memory.State}
    (hw : 0 < L.w) (hR : L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadOwnerProg (L, P)) :=
  .ite (fun _ => .bind_same (rwConfined_readPackedGen hw (by omega) hR)
    (.bind_same (rwConfined_readPackedGen hw (by omega) hR) (.pure _))) fun _ => .pure _

theorem realizesBounded_pageReadOwner :
    RealizesBounded .exact pageReadOwnerProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen] cases ⟨L, P⟩
  all_goals first | exact dirPackedPre_of_valid h.1 h.2 hmem (by omega) | wram_omega [h.1.dirBounds]

theorem pageReadOwnerProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) {P : ℕ} :
    Memory.FramedTriple L.w s (pageReadOwnerProg (L, P)) 4 ∅
      fun r t => r = (if (extractPagePair L s.mem).ownerSide P then 1 else 0,
        (extractPagePair L s.mem).ownerVp P) ∧ t = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageReadOwnerProg hvL.hw_pos fun _ ha => Or.inl (Or.inr ha))
    (by
      simp only [pageReadOwnerProg, readPackedGenProg, extractPagePair]
      by_cases hP : P < L.maxPages
      · rw [ite_eq_left hP, StateTransitionSpec.clientResult_bind, clientState_readPackedProg,
          clientResult_readPackedProg, StateTransitionSpec.clientResult_bind,
          clientResult_readPackedProg, StateTransitionSpec.clientResult_pure]
        grind
      · rw [ite_eq_right hP, StateTransitionSpec.clientResult_pure]
        simp only [hP, ↓reduceIte, Bool.false_eq_true])
    (memoryCost_ite_le (memoryCost_bind_le (k₂ := 2) (memoryCost_readPackedGen _ _).le fun _ _ =>
      memoryCost_bind_le (k₂ := 0) (memoryCost_readPackedGen _ _).le fun _ _ => le_rfl)
      (Nat.zero_le _))

/-- Write `(ownerSide P, ownerVp P)` of physical page `P` into `offDir`. -/
@[expose] def pageWriteOwnerProg : (PageArenaLayout × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((L, P), (sb, vp)) =>
    if P < L.maxPages then do
      writePackedGenProg ((((L.metaBase, L.offDir), (L.ptrB, L.w)), 4 * P + 2), sb)
      writePackedGenProg ((((L.metaBase, L.offDir), (L.ptrB, L.w)), 4 * P + 3), vp)
    else
      pure ()

theorem rwConfined_pageWriteOwnerProg {L : PageArenaLayout} {P sb vp : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteOwnerProg ((L, P), (sb, vp))) :=
  .ite (fun _ => .bind_same (rwConfined_writePackedGen hw (by omega) hR hW)
    (rwConfined_writePackedGen hw (by omega) hR hW)) fun _ => .pure _

theorem realizesBounded_pageWriteOwner :
    RealizesBounded .exact pageWriteOwnerProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen] cases ⟨⟨L, P⟩, ⟨sb, vp⟩⟩
  all_goals first | exact dirPackedPre_of_valid h.1 h.2 hmem (by omega) | wram_omega [h.1.dirBounds]

theorem pageWriteOwnerProg_framedTriple {L : PageArenaLayout} {P sb vp : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hP : P < L.maxPages) (hsub : L.dirSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteOwnerProg ((L, P), (sb, vp))) 8 S
      fun r t => r = () ∧ t = ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w
        (writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem (4 * P + 2) sb)
        (4 * P + 3) vp, s.frontier⟩ := by
  obtain ⟨_, hdir, _⟩ := hfr
  rw [pageWriteOwnerProg, ite_eq_left hP]
  refine Memory.FramedTriple.call_eq (c₂ := 4) (framedTriple_writePackedGen (idx := 4 * P + 2)
    hvL.hw_pos hvL.hptrB (by omega) hwf hdir hsub) subset_rfl ?_
  exact framedTriple_writePackedGen (idx := 4 * P + 3) hvL.hw_pos hvL.hptrB (by omega)
    (wellFormed_writePacked hvL.hptrB hwf) hdir hsub

/-- Read `tailRes side k` from the packed `offTail` tail ring table. -/
@[expose] def pageReadTailResProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sb, k)) =>
    if k < 4 * L.pgB then
      readPackedGenProg (((L.metaBase, L.offTail), (L.ptrB, L.w)),
        4 * L.pgB * (if sb = 0 then 0 else 1) + k)
    else
      pure 0

theorem clientState_pageReadTailResProg (x : PageArenaLayout × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadTailResProg x) = s := by
  dsimp only [pageReadTailResProg, readPackedGenProg]
  split_ifs <;> rfl

private theorem clientResult_pageReadTailResProg {L : PageArenaLayout} (side : Bool) {k : ℕ}
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (pageReadTailResProg (L, (if side then 1 else 0, k))) =
      (extractPagePair L s.mem).tailRes side k := by
  dsimp only [pageReadTailResProg, readPackedGenProg, extractPagePair]
  by_cases hk : k < 4 * L.pgB <;> cases side <;> simp only [hk, ↓reduceIte] <;> rfl

theorem rwConfined_pageReadTailResProg {L : PageArenaLayout} {sb k : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.tailSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadTailResProg (L, (sb, k))) :=
  .ite (fun _ => rwConfined_readPackedGen hw (by split_ifs <;> omega) hR) fun _ => .pure _

theorem realizesBounded_pageReadTailRes :
    RealizesBounded .exact pageReadTailResProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen] cases ⟨L, sb, k⟩
  all_goals first
    | exact tailPackedPre_of_valid h.1 h.2 hmem (by split_ifs <;> omega)
    | wram_omega [h.1.tailBounds]

private theorem memoryCost_pageReadTailResProg_le (x : PageArenaLayout × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (pageReadTailResProg x) s ≤ 2 :=
  memoryCost_ite_le (memoryCost_readPackedGen _ _).le (Nat.zero_le _)

theorem pageReadTailResProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) (side : Bool) {k : ℕ} :
    Memory.FramedTriple L.w s (pageReadTailResProg (L, (if side then 1 else 0, k))) 2 ∅
      fun r t => r = (extractPagePair L s.mem).tailRes side k ∧ t = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageReadTailResProg hvL.hw_pos fun _ ha => Or.inr ha)
    (clientResult_pageReadTailResProg side s) (memoryCost_pageReadTailResProg_le _ s)

/-- Write `tailRes side k := val` into the packed `offTail` tail ring table. -/
@[expose] def pageWriteTailResProg : (PageArenaLayout × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((L, (sb, k)), val) =>
    if k < 4 * L.pgB then
      writePackedGenProg ((((L.metaBase, L.offTail), (L.ptrB, L.w)),
        4 * L.pgB * (if sb = 0 then 0 else 1) + k), val)
    else
      pure ()

@[simp] theorem memoryCost_pageWriteTailResProg {L : PageArenaLayout} {sb k val : ℕ}
    {s : Memory.State} (hk : k < 4 * L.pgB) :
    memoryCost (pageWriteTailResProg ((L, (sb, k)), val)) s = 4 := by
  rw [pageWriteTailResProg, ite_eq_left hk, memoryCost_writePackedGen]

theorem rwConfined_pageWriteTailResProg {L : PageArenaLayout} {sb k val : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.tailSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteTailResProg ((L, (sb, k)), val)) :=
  .ite (fun _ => rwConfined_writePackedGen hw (by split_ifs <;> omega) hR hW) fun _ => .pure _

theorem realizesBounded_pageWriteTailRes :
    RealizesBounded .exact pageWriteTailResProg
      (WordEncoding.encode (α := (PageArenaLayout × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen] cases ⟨⟨L, sb, k⟩, val⟩
  all_goals first
    | exact tailPackedPre_of_valid h.1 h.2 hmem (by split_ifs <;> omega)
    | wram_omega [h.1.tailBounds]

theorem pageWriteTailResProg_framedTriple {L : PageArenaLayout} {sb k val : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hk : k < 4 * L.pgB) (hsub : L.tailSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteTailResProg ((L, (sb, k)), val)) 4 S
      fun r t => r = () ∧ t = ⟨writePacked (L.metaBase + L.offTail) L.ptrB L.w s.mem
        (4 * L.pgB * (if sb = 0 then 0 else 1) + k) val, s.frontier⟩ := by
  obtain ⟨_, _, htail, _⟩ := hfr
  rw [pageWriteTailResProg, ite_eq_left hk]
  exact framedTriple_writePackedGen hvL.hw_pos hvL.hptrB (by split_ifs <;> omega) hwf htail hsub

/-- Read `(tailOwnerSide res, tailOwnerRing res)` of tail residue `res` from `offTail`. -/
@[expose] def pageReadTailOwnerProg : PageArenaLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, res) =>
    if res < 8 * L.pgB then do
      let v ← readPackedGenProg (((L.metaBase, L.offTail), (L.ptrB, L.w)), 8 * L.pgB + res)
      pure (v % 2, v / 2)
    else
      pure (0, 0)

theorem clientState_pageReadTailOwnerProg (x : PageArenaLayout × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadTailOwnerProg x) = s := by
  dsimp only [pageReadTailOwnerProg, readPackedGenProg]
  split_ifs <;> rfl

theorem rwConfined_pageReadTailOwnerProg {L : PageArenaLayout} {res : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.tailSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadTailOwnerProg (L, res)) :=
  .ite (fun _ => .bind_same (rwConfined_readPackedGen hw (by omega) hR) (.pure _)) fun _ => .pure _

theorem realizesBounded_pageReadTailOwner :
    RealizesBounded .exact pageReadTailOwnerProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen] cases ⟨L, res⟩
  all_goals first
    | exact tailPackedPre_of_valid h.1 h.2 hmem (by omega) | wram_omega [h.1.tailBounds]

theorem clientResult_pageReadTailOwnerProg {L : PageArenaLayout} {res : ℕ}
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (pageReadTailOwnerProg (L, res)) =
      (if (extractPagePair L s.mem).tailOwnerSide res then 1 else 0,
        (extractPagePair L s.mem).tailOwnerRing res) := by
  simp only [pageReadTailOwnerProg, readPackedGenProg, extractPagePair]
  by_cases hres : res < 8 * L.pgB
  · rw [ite_eq_left hres, StateTransitionSpec.clientResult_bind, clientResult_readPackedProg,
      StateTransitionSpec.clientResult_pure]
    grind
  · rw [ite_eq_right hres, StateTransitionSpec.clientResult_pure]
    simp only [hres, ↓reduceIte, Bool.false_eq_true]

theorem pageReadTailOwnerProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) {res : ℕ} :
    Memory.FramedTriple L.w s (pageReadTailOwnerProg (L, res)) 2 ∅
      fun r t => r = (if (extractPagePair L s.mem).tailOwnerSide res then 1 else 0,
        (extractPagePair L s.mem).tailOwnerRing res) ∧ t = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageReadTailOwnerProg hvL.hw_pos fun _ ha => Or.inr ha)
    (clientResult_pageReadTailOwnerProg s) (memoryCost_ite_le
      (memoryCost_bind_le (k₂ := 0) (memoryCost_readPackedGen _ _).le fun _ _ => le_rfl)
      (Nat.zero_le _))

/-- Write `(tailOwnerSide res, tailOwnerRing res)` of tail residue `res` into `offTail`. -/
@[expose] def pageWriteTailOwnerProg : (PageArenaLayout × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((L, res), (sb, k)) =>
    if res < 8 * L.pgB then
      writePackedGenProg ((((L.metaBase, L.offTail), (L.ptrB, L.w)), 8 * L.pgB + res),
        2 * k + if sb = 0 then 0 else 1)
    else
      pure ()

@[simp] theorem memoryCost_pageWriteTailOwnerProg {L : PageArenaLayout} {res sb k : ℕ}
    {s : Memory.State} (hres : res < 8 * L.pgB) :
    memoryCost (pageWriteTailOwnerProg ((L, res), (sb, k))) s = 4 := by
  rw [pageWriteTailOwnerProg, ite_eq_left hres, memoryCost_writePackedGen]

theorem rwConfined_pageWriteTailOwnerProg {L : PageArenaLayout} {res sb k : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.tailSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteTailOwnerProg ((L, res), (sb, k))) :=
  .ite (fun _ => rwConfined_writePackedGen hw (by omega) hR hW) fun _ => .pure _

theorem realizesBounded_pageWriteTailOwner :
    RealizesBounded .exact pageWriteTailOwnerProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), (_, k)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ 2 * k + 1 < 2 ^ w)
      (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen] cases ⟨⟨L, res⟩, ⟨sb, k⟩⟩
  all_goals
    obtain ⟨hv, hfr, _⟩ := h
    first | exact tailPackedPre_of_valid hv hfr hmem (by omega) | wram_omega [hv.tailBounds]

theorem pageWriteTailOwnerProg_framedTriple {L : PageArenaLayout} {res sb k : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hres : res < 8 * L.pgB) (hsub : L.tailSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteTailOwnerProg ((L, res), (sb, k))) 4 S
      fun r t => r = () ∧ t = ⟨writePacked (L.metaBase + L.offTail) L.ptrB L.w s.mem
        (8 * L.pgB + res) (2 * k + if sb = 0 then 0 else 1), s.frontier⟩ := by
  obtain ⟨_, _, htail, _⟩ := hfr
  rw [pageWriteTailOwnerProg, ite_eq_left hres]
  exact framedTriple_writePackedGen hvL.hw_pos hvL.hptrB (by omega) hwf htail hsub

private theorem item_wOffV_add_one_lt {L : PageArenaLayout} {fr p : ℕ} (hw : 0 < L.w)
    (hfr : L.inFrontier fr) (hp : p < L.nCap) :
    L.pairCfg.itemBase + wOffV L.pairCfg.qBits L.pairCfg.vBits L.pairCfg.w p + 1 < fr := by
  have hlt := wOffV_add_one_lt_packedWords (n := L.nCap) (q_bits := L.qBits)
    (v_bits := L.vBits) hw hp
  have := hfr.2.2.2
  dsimp only [PageArenaLayout.pairCfg]
  omega

/-- Swap physical pair slots `p₁` and `p₂` in `L`'s shared `itemBase` pair stream via
`PairStreamProg.swapPairGenProg`. -/
@[expose] def pageSwapPhysProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ < L.nCap ∧ p₂ < L.nCap then swapPairGenProg (L.pairCfg, (p₁, p₂)) else pure ()

theorem rwConfined_pageSwapPhysProg {L : PageArenaLayout} {p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.itemSet ⊆ R) (hW : L.itemSet ⊆ W) :
    Memory.RWConfined R W s (pageSwapPhysProg (L, (p₁, p₂))) :=
  .ite (fun ⟨h₁, h₂⟩ => rwConfined_swapPairGen hw h₁ h₂ hR hW) fun _ => .pure _

theorem realizesBounded_pageSwapPhys :
    RealizesBounded .exact pageSwapPhysProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_swapPairGen] cases ⟨L, p₁, p₂⟩
  obtain ⟨hv, hfr⟩ := h
  exact ⟨hv.hw_pos, hv.hwEq, hv.hqBits, hv.hvBits,
    hv.hwEq ▸ item_wOffV_add_one_lt (hv.hwEq ▸ hv.hw_pos) hfr ‹p₁ < L.nCap›,
    hv.hwEq ▸ item_wOffV_add_one_lt (hv.hwEq ▸ hv.hw_pos) hfr ‹p₂ < L.nCap›⟩

theorem pageSwapPhysProg_framedTriple {L : PageArenaLayout} {p₁ p₂ : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hsub : L.itemSet ⊆ S) :
    Memory.FramedTriple L.w s (pageSwapPhysProg (L, (p₁, p₂))) 24 S
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧
        t = (Memory.spec 0).clientState s (pageSwapPhysProg (L, (p₁, p₂))) := by
  dsimp only [pageSwapPhysProg]
  by_cases hlt : p₁ < L.nCap ∧ p₂ < L.nCap
  · rw [ite_eq_left hlt]
    exact (swapPairGenProg_framedTriple (cfg := L.pairCfg) hwf hvL.hqBits hvL.hvBits hlt.1 hlt.2
      (item_wOffV_add_one_lt hvL.hw_pos hfr hlt.1)
      (item_wOffV_add_one_lt hvL.hw_pos hfr hlt.2)).frame_mono hsub
  · rw [ite_eq_right hlt]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl⟩

theorem arenaPairAt_pageSwapPhysProg {L : PageArenaLayout} (hw : 0 < L.w) (s : Memory.State)
    {p₁ p₂ d : ℕ} (hp₁ : p₁ < L.nCap) (hp₂ : p₂ < L.nCap) :
    arenaPairAt L ((Memory.spec 0).clientState s (pageSwapPhysProg (L, (p₁, p₂)))).mem d =
      ({ p₁ := p₁, p₂ := p₂ } : PhysSwap).apply (arenaPairAt L s.mem) d := by
  have h : arenaPairAt L ((Memory.spec 0).clientState s (swapPairGenProg (L.pairCfg, (p₁, p₂)))).mem
      d = if d = p₁ then arenaPairAt L s.mem p₂ else if d = p₂ then arenaPairAt L s.mem p₁
        else arenaPairAt L s.mem d := swapPairGenProg_pair_eq (cfg := L.pairCfg) hw s p₁ p₂ d
  rw [pageSwapPhysProg, ite_eq_left ⟨hp₁, hp₂⟩, h, PhysSwap.apply]
  split_ifs <;> grind

/-! ## Section 4: `O(1)` Virtual-to-Physical Translation and Virtual Read/Write -/

/-- Translate tail offset `(sb, t)` to `st.tailPhys side t` (`¬ReadsWidth`). -/
@[expose] def pageTailPhysBoundedProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sb, t)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let tc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← Memory.read (L.hdrBase + if sb = 0 then 7 else 8)
    if fp.1 ≤ L.nCap / L.pgB then
      if fp.2 ≤ (L.nCap - fp.1 * L.pgB) / L.pgB then
        let base := (fp.1 + fp.2) * L.pgB
        if tc.1 ≤ L.nCap - base ∧ tc.2 ≤ L.nCap - base - tc.1 ∧ th < 4 * L.pgB ∧ t < 4 * L.pgB
        then do
          let res ← pageReadTailResProg (L, (sb, (th + t) % (4 * L.pgB)))
          if res < 8 * L.pgB then
            let off := (res + 8 * L.pgB - base % (8 * L.pgB)) % (8 * L.pgB)
            if off < tc.1 + tc.2 then pure (base + off) else pure 0
          else pure 0
        else pure 0
      else pure 0
    else pure 0

/-- Any header slot `L.hdrBase + k` (`k < 14`) belongs to any set containing `L.metaSet`. -/
theorem hdr_mem_of_meta_sub {L : PageArenaLayout} {R : Set ℕ} (hR : L.metaSet ⊆ R)
    {k : ℕ} (hk : k < 14) : L.hdrBase + k ∈ R :=
  hR (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))

theorem rwConfined_pageTailPhysBoundedProg {L : PageArenaLayout} {sb t : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageTailPhysBoundedProg (L, (sb, t))) :=
  have hh {k} (hk : k < 14) := hdr_mem_of_meta_sub hR hk
  have hp {i j st} (hi : i < 14) (hj : j < 14) :=
    rwConfined_pageReadScalarPairProg (s := st) _ _ (hh hi) (hh hj)
  .bind_same (hp (by decide) (by decide)) (.bind_same (hp (by decide) (by decide))
    (.read_bind (hh (by split_ifs <;> decide)) (.ite (fun _ => .ite (fun _ => .ite (fun _ =>
      .bind_same (rwConfined_pageReadTailResProg hw fun _ ha => hR (Or.inr ha))
        (.ite (fun _ => .ite (fun _ => .pure _) fun _ => .pure _) fun _ => .pure _))
      fun _ => .pure _) fun _ => .pure _) fun _ => .pure _)))

private theorem hdr_fullPages0_mul_le {L : PageArenaLayout} {w : ℕ} (s : Memory.State)
    (hv : L.Valid w) (h1 : s.mem (L.hdrBase + 3) ≤ L.nCap / L.pgB) :
    s.mem (L.hdrBase + 3) * L.pgB ≤ L.nCap ∧
      s.mem (L.hdrBase + 3) ≤ s.mem (L.hdrBase + 3) * L.pgB :=
  ⟨(Nat.mul_le_mul_right L.pgB h1).trans (Nat.div_mul_le_self L.nCap L.pgB),
   Nat.le_mul_of_pos_right _ hv.pgB_pos⟩

private theorem hdr_fullPages_mul_le {L : PageArenaLayout} {w : ℕ} (s : Memory.State)
    (hv : L.Valid w) (h1 : s.mem (L.hdrBase + 3) ≤ L.nCap / L.pgB)
    (h2 : s.mem (L.hdrBase + 4) ≤ (L.nCap - s.mem (L.hdrBase + 3) * L.pgB) / L.pgB) :
    (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB ≤ L.nCap ∧
      s.mem (L.hdrBase + 3) * L.pgB + s.mem (L.hdrBase + 4) * L.pgB ≤ L.nCap ∧
      s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) ≤ L.nCap ∧
      s.mem (L.hdrBase + 3) ≤ s.mem (L.hdrBase + 3) * L.pgB ∧
      s.mem (L.hdrBase + 4) ≤ s.mem (L.hdrBase + 4) * L.pgB := by
  have hpg := hv.pgB_pos
  obtain ⟨ha, ha_le⟩ := hdr_fullPages0_mul_le s hv h1
  have hb := (Nat.mul_le_mul_right L.pgB h2).trans (Nat.div_mul_le_self _ L.pgB)
  have hsum : s.mem (L.hdrBase + 3) * L.pgB + s.mem (L.hdrBase + 4) * L.pgB ≤ L.nCap :=
    (Nat.add_comm ..) ▸ Nat.add_le_of_le_sub ha hb
  have hab : (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB ≤ L.nCap :=
    (Nat.add_mul ..).symm ▸ hsum
  exact ⟨hab, hsum, (Nat.le_mul_of_pos_right _ hpg).trans hab,
    ha_le, Nat.le_mul_of_pos_right _ hpg⟩

theorem realizesBounded_pageTailPhys :
    RealizesBounded .exact pageTailPhysBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageReadTailRes] cases ⟨L, sb, t⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    try simp only [clientState_pageReadScalarPairProg, clientResult_pageReadScalarPairProg] at *
    first
      | exact hfr
      | wram_omega [hv.tailBounds, hv.hnCapFit, hfr.1, hmem.frontier_fits]
      | wram_omega [hv.tailBounds, hv.hnCapFit, hdr_fullPages0_mul_le s hv (by omega)]
      | wram_omega [hv.tailBounds, hv.hnCapFit, hdr_fullPages_mul_le s hv (by omega) (by omega),
          Nat.mod_lt ((s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB)
            (Nat.mul_pos (by decide : 0 < 8) hv.pgB_pos)]

/-- Resolve the effective physical page during an active `.demoteSwap` job (`¬ReadsWidth`). -/
@[expose] def pageEffPageDemoteProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (pRaw, uOff)) => do
    let jk ← Memory.read (L.hdrBase + 9)
    let ja ← pageReadScalarPairProg (L.hdrBase + 10, L.hdrBase + 11)
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let qj := if ja.1 = 0 then fp.1 else fp.2
    if fp.1 ≤ L.nCap / L.pgB then
      if fp.2 ≤ (L.nCap - fp.1 * L.pgB) / L.pgB then
        if jk = 2 ∧ uOff < ja.2 ∧ 0 < qj then do
          let pDem ← pageReadPageOfProg (L, (if ja.1 = 0 then 0 else 1, qj - 1))
          let pLast := fp.1 + fp.2 - 1
          pure (if pRaw = pDem then pLast else if pRaw = pLast then pDem else pRaw)
        else pure pRaw
      else pure pRaw
    else pure pRaw

private theorem realizesBounded_pageEffPageDemote :
    RealizesBounded .exact pageEffPageDemoteProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageReadPageOf]
    cases ⟨L, pRaw, uOff⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    try simp only [clientState_pageReadScalarPairProg, clientResult_pageReadScalarPairProg] at *
    first
      | exact hfr
      | wram_omega [hv.tailBounds, hv.hnCapFit, hfr.1, hmem.frontier_fits,
          (hwords 12 : pRaw < 2 ^ w), hmem.mem_fits (L.hdrBase + 3),
          hmem.mem_fits (L.hdrBase + 4), hmem.mem_fits (L.hdrBase + 10)]
      | wram_omega [hv.hnCapFit, hdr_fullPages0_mul_le s hv (by omega)]
      | (have hm := hdr_fullPages_mul_le s hv (by omega) (by omega)
         split_ifs at * <;> wram_omega [hv.hnCapFit, hm, (hwords 12 : pRaw < 2 ^ w)])

/-- Resolve the effective physical page under active unpermutation clean phase 2 or
`.demoteSwap` (`¬ReadsWidth`). -/
@[expose] def pageEffPageProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (pRaw, uOff)) => do
    let ph ← Memory.read (L.hdrBase + 0)
    let co ← pageReadScalarPairProg (L.hdrBase + 1, L.hdrBase + 12)
    if ph = 2 ∧ 0 < co.2 then
      if uOff < co.2 then do
        let pCur ← pageReadPageOfProg (L, (1, co.1))
        pure (if pRaw = pCur then co.1 else if pRaw = co.1 then pCur else pRaw)
      else pure pRaw
    else pageEffPageDemoteProg (L, (pRaw, uOff))

private theorem rwConfined_pageEffPageProg {L : PageArenaLayout} {pRaw uOff : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageEffPageProg (L, (pRaw, uOff))) :=
  have hh {k} (hk : k < 14) := hdr_mem_of_meta_sub hR hk
  have hp {i j st} (hi : i < 14) (hj : j < 14) :=
    rwConfined_pageReadScalarPairProg (s := st) _ _ (hh hi) (hh hj)
  have hd : L.dirSet ⊆ R := fun _ ha => hR (Or.inl (Or.inr ha))
  .read_bind (hh (by decide)) (.bind_same (hp (by decide) (by decide))
    (.ite (fun _ => .ite (fun _ => .bind_same (rwConfined_pageReadPageOfProg hw hd) (.pure _))
        fun _ => .pure _)
      fun _ => .read_bind (hh (by decide)) (.bind_same (hp (by decide) (by decide))
        (.bind_same (hp (by decide) (by decide)) (.ite (fun _ => .ite (fun _ => .ite
          (fun _ => .bind_same (rwConfined_pageReadPageOfProg hw hd) (.pure _))
          fun _ => .pure _) fun _ => .pure _) fun _ => .pure _)))))

private theorem realizesBounded_pageEffPage :
    RealizesBounded .exact pageEffPageProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageReadPageOf,
    realizesBounded_pageEffPageDemote] cases ⟨L, pRaw, uOff⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    try simp only [clientState_pageReadScalarPairProg, clientResult_pageReadScalarPairProg] at *
    first | exact hfr | wram_omega [hv.hw_pos, hfr.1, hmem.frontier_fits,
      (hwords 12 : pRaw < 2 ^ w), hmem.mem_fits (L.hdrBase + 1)]

/-- Translate virtual coordinate `(sb, idx)` to `(extractPageUnperm L s.mem).toPhys side idx`
in `O(1)` (`RealizesBounded .exact`, `¬ReadsWidth`). -/
@[expose] def pageToPhysBoundedProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sb, idx)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    if fp.1 ≤ L.nCap / L.pgB then
      if fp.2 ≤ (L.nCap - fp.1 * L.pgB) / L.pgB then
        let qs := if sb = 0 then fp.1 else fp.2
        if idx < qs * L.pgB then do
          let pRaw ← pageReadPageOfProg (L, (sb, idx / L.pgB))
          let effP ← pageEffPageProg (L, (pRaw, idx % L.pgB))
          if effP < fp.1 + fp.2 then pure (effP * L.pgB + idx % L.pgB) else pure 0
        else
          pageTailPhysBoundedProg (L, (sb, idx - qs * L.pgB))
      else pure 0
    else pure 0

theorem rwConfined_pageToPhysBoundedProg {L : PageArenaLayout} {sb idx : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageToPhysBoundedProg (L, (sb, idx))) :=
  .bind_same (rwConfined_pageReadScalarPairProg _ _ (hdr_mem_of_meta_sub hR (by decide))
      (hdr_mem_of_meta_sub hR (by decide)))
    (.ite (fun _ => .ite (fun _ => .ite (fun _ =>
      .bind_same (rwConfined_pageReadPageOfProg hw fun _ ha => hR (Or.inl (Or.inr ha)))
        (.bind_same (rwConfined_pageEffPageProg hw hR) (.ite (fun _ => .pure _) fun _ => .pure _)))
      fun _ => rwConfined_pageTailPhysBoundedProg hw hR) fun _ => .pure _) fun _ => .pure _)

theorem realizesBounded_pageToPhys :
    RealizesBounded .exact pageToPhysBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageReadPageOf,
    realizesBounded_pageEffPage, realizesBounded_pageTailPhys] cases ⟨L, sb, idx⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    try simp only [clientState_pageReadScalarPairProg, clientState_pageReadPageOfProg,
      clientResult_pageReadScalarPairProg] at *
    first
      | exact hfr
      | wram_omega [hv.tailBounds, hv.hnCapFit, hfr.1, hmem.frontier_fits,
          Nat.mod_lt idx hv.pgB_pos, Nat.div_le_self idx L.pgB, (hwords 13 : idx < 2 ^ w),
          hmem.mem_fits (L.hdrBase + 3), hmem.mem_fits (L.hdrBase + 4)]
      | wram_omega [hv.hnCapFit, hdr_fullPages0_mul_le s hv (by omega)]
      | (have hm := hdr_fullPages_mul_le s hv (by omega) (by omega)
         first
           | wram_omega [hv.hnCapFit, hm, (hwords 13 : idx < 2 ^ w)]
           | (split_ifs at * <;> wram_omega [hv.hnCapFit, hm, (hwords 13 : idx < 2 ^ w)])
           | (have hmul := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := L.pgB)
                (by assumption : (Memory.spec 0).clientResult s (pageEffPageProg _) <
                  s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4))
              wram_omega [hv.hnCapFit, hm, hmul, Nat.mod_lt idx hv.pgB_pos]))

private theorem totalPages_mul_pgB_le {L : PageArenaLayout} {mem : ℕ → ℕ}
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    (extractPagePair L mem).totalPages * L.pgB ≤ L.nCap := by
  have := hps ▸ (extractPagePair L mem).totalItems_eq
  omega

theorem totalPages_add_two_le {L : PageArenaLayout} {mem : ℕ → ℕ} (hvL : L.Valid L.w)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    (extractPagePair L mem).totalPages + 2 ≤ L.maxPages := by
  have hdiv := Nat.le_of_mul_le_mul_right ((totalPages_mul_pgB_le hps hti).trans hvL.hnCapPages)
    hvL.pgB_pos
  wram_omega [hvL.hmaxPages, hdiv]

private theorem fullPages_div_bounds {L : PageArenaLayout} {mem : ℕ → ℕ} (hvL : L.Valid L.w)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    mem (L.hdrBase + 3) ≤ L.nCap / L.pgB ∧
    mem (L.hdrBase + 4) ≤ (L.nCap - mem (L.hdrBase + 3) * L.pgB) / L.pgB := by
  have hsum : mem (L.hdrBase + 3) * L.pgB + mem (L.hdrBase + 4) * L.pgB ≤ L.nCap :=
    Nat.add_mul .. ▸ totalPages_mul_pgB_le hps hti
  exact ⟨(Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (le_trans (Nat.le_add_right _ _) hsum),
    (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (Nat.le_sub_of_add_le' hsum)⟩

/-- Exact specification of `pageTailPhysBoundedProg` against
`(extractPagePair L s.mem).tailPhys`. -/
theorem pageTailPhysBoundedProg_eq {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hv : (extractPagePair L s.mem).Valid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {t : ℕ} (ht : t < (extractPagePair L s.mem).tailCount side) :
    (Memory.spec 0).clientResult s (pageTailPhysBoundedProg (L, (if side then 1 else 0, t))) =
      (extractPagePair L s.mem).tailPhys side t := by
  set st := extractPagePair L s.mem
  set base := (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB
  obtain ⟨hq0, hq1⟩ := fullPages_div_bounds hvL hps hti
  have hti_eq : st.totalItems = base + s.mem (L.hdrBase + 5) + s.mem (L.hdrBase + 6) := by
    rw [st.totalItems_eq, hps]
    rfl
  have hring : (st.tailHead side + t) % (4 * L.pgB) = st.ringSlot side t := by
    rw [PagePairState.ringSlot, hps]
  have hth_eq : s.mem (L.hdrBase + if (if side then 1 else 0) = 0 then 7 else 8) =
      st.tailHead side := by cases side <;> rfl
  set off := (st.tailRes side (st.ringSlot side t) + 8 * L.pgB - base % (8 * L.pgB)) % (8 * L.pgB)
  have htp_eq : st.tailPhys side t = base + off := by
    rw [PagePairState.tailPhys, denseOfCirc, hps,
      ite_eq_right (Nat.mul_ne_zero (by decide) hvL.pgB_pos.ne')]
    rfl
  have hlt := hv.tail_lt side t ht
  dsimp only [pageTailPhysBoundedProg]
  rw [clientResult_bind_pageReadScalarPairProg, clientResult_bind_pageReadScalarPairProg,
    clientResult_bind_read, hth_eq, ite_eq_left hq0, ite_eq_left hq1]
  dsimp only
  rw [ite_eq_left ⟨by omega, by omega, hps ▸ hv.tailHead_lt side,
      ht.trans (hps ▸ hv.tailCount_lt side)⟩,
    StateTransitionSpec.clientResult_bind, clientState_pageReadTailResProg,
    clientResult_pageReadTailResProg, hring, ite_eq_left (hps ▸ hv.tailRes_lt side t ht),
    ite_eq_left (show off < s.mem (L.hdrBase + 5) + s.mem (L.hdrBase + 6) by omega),
    StateTransitionSpec.clientResult_pure, htp_eq]

/-- `pageTailPhysBoundedProg` issues at most `7` memory operations. -/
theorem memoryCost_pageTailPhysBoundedProg_le (x : PageArenaLayout × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (pageTailPhysBoundedProg x) s ≤ 7 :=
  memoryCost_bind_le (k₂ := 5) (memoryCost_pageReadScalarPairProg _ _).le fun _ _ =>
    memoryCost_bind_le (k₂ := 3) (memoryCost_pageReadScalarPairProg _ _).le fun _ _ =>
      memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le (memoryCost_ite_le (memoryCost_ite_le
          (memoryCost_bind_le (k₂ := 0) (memoryCost_pageReadTailResProg_le _ _) fun _ _ =>
            memoryCost_ite_le (memoryCost_ite_le le_rfl le_rfl) le_rfl)
          (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)

theorem pageTailPhysBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) (hv : (extractPagePair L s.mem).Valid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {t : ℕ} (ht : t < (extractPagePair L s.mem).tailCount side) :
    Memory.FramedTriple L.w s (pageTailPhysBoundedProg (L, (if side then 1 else 0, t))) 7 ∅
      fun r tr => r = (extractPagePair L s.mem).tailPhys side t ∧ tr = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageTailPhysBoundedProg (hvL.hwEq ▸ hvL.hw_pos) Set.Subset.rfl)
    (pageTailPhysBoundedProg_eq hvL hv hps hti side ht)
    (memoryCost_pageTailPhysBoundedProg_le _ s)

private theorem pageEffPageProg_eq {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hvL : L.Valid L.w) (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {pRaw uOff : ℕ} (hpRaw : pRaw < (extractPagePair L s.mem).totalPages) :
    (Memory.spec 0).clientResult s (pageEffPageProg (L, (pRaw, uOff))) =
      (extractPageUnperm L s.mem).effCleanPage pRaw uOff ∧
    (extractPageUnperm L s.mem).effCleanPage pRaw uOff <
      s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) := by
  set st := extractPagePair L s.mem
  have hswap (sd : Bool) (vp q : ℕ) (hvp : vp < st.fullPages sd) (hq : q < st.totalPages) :
      (if pRaw = st.pageOf sd vp then q else if pRaw = q then st.pageOf sd vp else pRaw) <
        s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) := by
    have := hi.valid.page_lt sd vp hvp
    split_ifs <;> assumption
  dsimp only [pageEffPageProg, PageUnpermState.effCleanPage, extractPageUnperm]
  rw [clientResult_bind_read, clientResult_bind_pageReadScalarPairProg]
  by_cases hc : s.mem (L.hdrBase + 0) = 2 ∧ 0 < s.mem (L.hdrBase + 12)
  · have hvp := (hi.phase2_pos hc.1 hc.2).1
    rw [ite_eq_left hc, ite_eq_left hc]
    by_cases ho : uOff < s.mem (L.hdrBase + 12)
    · rw [ite_eq_left ho, ite_eq_left ho, show (1 : ℕ) = if true then 1 else 0 from rfl,
        clientResult_bind_pageReadPageOfProg true, StateTransitionSpec.clientResult_pure]
      exact ⟨rfl, hswap true _ _ hvp (lt_of_lt_of_le hvp (Nat.le_add_left _ _))⟩
    · rw [ite_eq_right ho, ite_eq_right ho, StateTransitionSpec.clientResult_pure]
      exact ⟨rfl, hpRaw⟩
  · obtain ⟨hq0, hq1⟩ := fullPages_div_bounds hvL hps hti
    rw [ite_eq_right hc, ite_eq_right hc, pageEffPageDemoteProg, clientResult_bind_read,
      clientResult_bind_pageReadScalarPairProg, clientResult_bind_pageReadScalarPairProg,
      ite_eq_left hq0, ite_eq_left hq1, PagePairState.effPage]
    by_cases h2 : s.mem (L.hdrBase + 9) = 2
    · set js := decide (s.mem (L.hdrBase + 10) ≠ 0)
      have hsb : (if s.mem (L.hdrBase + 10) = 0 then 0 else 1) = if js then 1 else 0 := by grind
      have hqj : (if s.mem (L.hdrBase + 10) = 0 then s.mem (L.hdrBase + 3)
          else s.mem (L.hdrBase + 4)) = st.fullPages js := by grind [extractPagePair]
      have hj : st.job = .demoteSwap js (s.mem (L.hdrBase + 11)) := by
        grind [extractPagePair, decodePageJob]
      rw [hj, hqj, hsb]
      dsimp only
      by_cases hjc : uOff < s.mem (L.hdrBase + 11) ∧ 0 < st.fullPages js
      · rw [ite_eq_left ⟨h2, hjc⟩, ite_eq_left hjc, clientResult_bind_pageReadPageOfProg js,
          StateTransitionSpec.clientResult_pure]
        exact ⟨rfl, hswap js (st.fullPages js - 1) (st.totalPages - 1) (by omega) (by omega)⟩
      · rw [ite_eq_right fun h => hjc h.2, ite_eq_right hjc, StateTransitionSpec.clientResult_pure]
        exact ⟨rfl, hpRaw⟩
    · rw [ite_eq_right fun h => h2 h.1, StateTransitionSpec.clientResult_pure]
      simp only [extractPagePair, decodePageJob, h2, ↓reduceIte]
      split_ifs <;> exact ⟨rfl, hpRaw⟩

/-- Exact specification of `pageToPhysBoundedProg` against `(extractPageUnperm L s.mem).toPhys`.
-/
theorem pageToPhysBoundedProg_eq {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hvL : L.Valid L.w) (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {idx : ℕ} (hidx : idx < (extractPagePair L s.mem).virtLen side) :
    (Memory.spec 0).clientResult s (pageToPhysBoundedProg (L, (if side then 1 else 0, idx))) =
      (extractPageUnperm L s.mem).toPhys side idx := by
  set st := extractPagePair L s.mem
  obtain ⟨hq0, hq1⟩ := fullPages_div_bounds hvL hps hti
  have hqs : (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 3)
      else s.mem (L.hdrBase + 4)) = st.fullPages side := by cases side <;> rfl
  dsimp only [pageToPhysBoundedProg, PageUnpermState.toPhys, PagePairState.toPhysWith]
  rw [clientResult_bind_pageReadScalarPairProg, ite_eq_left hq0, ite_eq_left hq1, hqs,
    show (extractPageUnperm L s.mem).st = st from rfl, hps]
  by_cases hlt : idx < st.fullPages side * L.pgB
  · obtain ⟨heff_eq, heff_lt⟩ := pageEffPageProg_eq (pRaw := st.pageOf side (idx / L.pgB))
      (uOff := idx % L.pgB) hvL hi hps hti
      (hi.valid.page_lt side _ ((Nat.div_lt_iff_lt_mul hvL.pgB_pos).mpr hlt))
    rw [ite_eq_left hlt, ite_eq_left hlt, clientResult_bind_pageReadPageOfProg side,
      StateTransitionSpec.clientResult_bind,
      (rwConfined_pageEffPageProg hvL.hw_pos subset_rfl).clientState_eq_of_empty, heff_eq,
      ite_eq_left heff_lt, StateTransitionSpec.clientResult_pure]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    rw [PagePairState.virtLen, hps] at hidx
    exact pageTailPhysBoundedProg_eq hvL hi.valid hps hti side
      (show _ < st.tailCount side by omega)

/-- `pageToPhysBoundedProg` issues at most `14` memory operations. -/
theorem memoryCost_pageToPhysBoundedProg_le (x : PageArenaLayout × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (pageToPhysBoundedProg x) s ≤ 14 := by
  have hpair (y t) := (memoryCost_pageReadScalarPairProg y t).le
  have hrp (y t) := memoryCost_pageReadPageOfProg_le y t
  refine memoryCost_bind_le (k₂ := 12) (hpair _ _) fun _ _ =>
    memoryCost_ite_le (memoryCost_ite_le (memoryCost_ite_le ?_
      (le_trans (memoryCost_pageTailPhysBoundedProg_le _ _) (by decide))) (Nat.zero_le _))
      (Nat.zero_le _)
  refine memoryCost_bind_le (k₂ := 10) (hrp _ _) fun _ _ =>
    memoryCost_bind_le (k₂ := 0) ?_ fun _ _ => memoryCost_ite_le le_rfl le_rfl
  refine memoryCost_read_bind_le fun _ _ =>
    memoryCost_bind_le (k₂ := 7) (hpair _ _) fun _ _ => memoryCost_ite_le
      (memoryCost_ite_le (le_trans (memoryCost_bind_le (k₂ := 0) (hrp _ _) fun _ _ => le_rfl)
        (by decide)) (Nat.zero_le _)) ?_
  exact memoryCost_read_bind_le fun _ _ =>
    memoryCost_bind_le (k₂ := 4) (hpair _ _) fun _ _ =>
      memoryCost_bind_le (k₂ := 2) (hpair _ _) fun _ _ =>
        memoryCost_ite_le (memoryCost_ite_le (memoryCost_ite_le
          (memoryCost_bind_le (k₂ := 0) (hrp _ _) fun _ _ => le_rfl)
          (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)

/-- `Memory.FramedTriple` specification for `pageToPhysBoundedProg` (cost `≤ 14`, read-only
`S = ∅`). -/
theorem pageToPhysBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {idx : ℕ} (hidx : idx < (extractPagePair L s.mem).virtLen side) :
    Memory.FramedTriple L.w s (pageToPhysBoundedProg (L, (if side then 1 else 0, idx))) 14 ∅
      fun r t => r = (extractPageUnperm L s.mem).toPhys side idx ∧ t = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageToPhysBoundedProg (hvL.hwEq ▸ hvL.hw_pos) Set.Subset.rfl)
    (pageToPhysBoundedProg_eq hvL hi hps hti side hidx)
    (memoryCost_pageToPhysBoundedProg_le _ s)

/-- Read `(q, v)` at virtual coordinate `(sb, idx)` in `O(1)` (`RealizesBounded .exact`,
`¬ReadsWidth`). -/
@[expose] def pageReadVirtBoundedProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (L, (sb, idx)) => do
    let p ← pageToPhysBoundedProg (L, (sb, idx))
    if p < L.nCap then readPairGenProg (L.pairCfg, p) else pure (0, 0)

theorem rwConfined_pageReadVirtBoundedProg {L : PageArenaLayout} {sb idx : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadVirtBoundedProg (L, (sb, idx))) :=
  .bind_same (rwConfined_pageToPhysBoundedProg hw fun _ ha => hR (Or.inl ha))
    (.ite (fun hp => rwConfined_readPairGen hw hp fun _ ha => hR (Or.inr ha)) fun _ => .pure _)

private theorem readPairPre_after_toPhys {L : PageArenaLayout} {w sb idx p : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hp : p < L.nCap) :
    ReadPairPre w (L.pairCfg, p)
      ((Memory.spec 0).clientState s (pageToPhysBoundedProg (L, (sb, idx)))) :=
  (rwConfined_pageToPhysBoundedProg (hv.hwEq ▸ hv.hw_pos)
    subset_rfl).clientState_eq_of_empty (w := 0) |>.symm ▸
    ⟨hv.hw_pos, hv.hwEq, hv.hqBits, hv.hvBits,
      hv.hwEq ▸ item_wOffV_add_one_lt (hv.hwEq ▸ hv.hw_pos) hfr hp⟩

theorem realizesBounded_pageReadVirt :
    RealizesBounded .exact pageReadVirtBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageToPhys, realizesBounded_readPairGen] cases ⟨L, sb, idx⟩
  exact readPairPre_after_toPhys h.1 h.2 ‹_›

/-- `Memory.FramedTriple` specification for `pageReadVirtBoundedProg` (cost `≤ 18`, `S = ∅`). -/
theorem pageReadVirtBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {idx : ℕ} (hidx : idx < (extractPagePair L s.mem).virtLen side) :
    Memory.FramedTriple L.w s (pageReadVirtBoundedProg (L, (if side then 1 else 0, idx))) 18 ∅
      fun r t => r = (extractPageUnperm L s.mem).virtAt (arenaPairAt L s.mem) side idx ∧
        t = s := by
  have hp_lt := lt_of_lt_of_le (hi.toPhys_lt hidx) hti
  refine (pageToPhysBoundedProg_framedTriple hvL hfr hi hps hti side hidx).call_eq
    (Set.empty_subset _) (c₂ := 4) ?_
  rw [ite_eq_left hp_lt]
  exact readPairGenProg_framedTriple (cfg := L.pairCfg)
    (item_wOffV_add_one_lt hvL.hw_pos hfr hp_lt)

/-- Write `(q, v)` at virtual coordinate `(sb, idx)` in `O(1)` (`RealizesBounded .exact`,
`¬ReadsWidth`). -/
@[expose] def pageWriteVirtBoundedProg : PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, ((sb, idx), qv)) => do
    let p ← pageToPhysBoundedProg (L, (sb, idx))
    if p < L.nCap then writePairGenProg ((L.pairCfg, p), qv) else pure ()

theorem rwConfined_pageWriteVirtBoundedProg {L : PageArenaLayout} {sb idx q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.itemSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteVirtBoundedProg (L, ((sb, idx), (q, v)))) :=
  .bind_same ((rwConfined_pageToPhysBoundedProg hw fun _ ha => hR (Or.inl ha)).mono
      subset_rfl (Set.empty_subset _))
    (.ite (fun hp => rwConfined_writePairGen hw hp (fun _ ha => hR (Or.inr ha)) hW)
      fun _ => .pure _)

theorem realizesBounded_pageWriteVirt :
    RealizesBounded .exact pageWriteVirtBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageToPhys, realizesBounded_writePairGen] cases ⟨L, ⟨sb, idx⟩, ⟨q, v⟩⟩
  exact readPairPre_after_toPhys h.1 h.2 ‹_›

/-- `Memory.FramedTriple` specification for `pageWriteVirtBoundedProg` (cost `≤ 22`, modifies
at most `L.itemSet`, preserves `extractPageUnperm` and `Memory.WellFormed`). -/
theorem pageWriteVirtBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {idx q v : ℕ} (hidx : idx < (extractPagePair L s.mem).virtLen side)
    (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    Memory.FramedTriple L.w s
      (pageWriteVirtBoundedProg (L, ((if side then 1 else 0, idx), (q, v)))) 22 L.itemSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = extractPageUnperm L s.mem ∧
        ∀ (s₂ : Bool) (idx₂ : ℕ), idx₂ < (extractPagePair L s.mem).virtLen s₂ →
          (extractPageUnperm L t.mem).virtAt (arenaPairAt L t.mem) s₂ idx₂ =
            if s₂ = side ∧ idx₂ = idx then (q, v)
            else (extractPageUnperm L s.mem).virtAt (arenaPairAt L s.mem) s₂ idx₂ := by
  have hp_lt := lt_of_lt_of_le (hi.toPhys_lt hidx) hti
  refine (pageToPhysBoundedProg_framedTriple hvL hfr hi hps hti side hidx).call_eq
    (Set.empty_subset _) (c₂ := 8) ?_
  rw [ite_eq_left hp_lt]
  refine ((writePairGenProg_framedTriple (cfg := L.pairCfg) (n := L.nCap) hwf hvL.hqBits
    hvL.hvBits hp_lt (item_wOffV_add_one_lt hvL.hw_pos hfr hp_lt)).wellFormed hwf).weaken
    subset_rfl fun _ t ⟨⟨hr, ht'⟩, hwft⟩ hm => ?_
  have hu := extractPageUnperm_of_modifies_disjoint hvL.hw_pos hfr hvL.disjoint_item_meta hm
  refine ⟨hr, hwft, ht' ▸ rfl, hu, fun s₂ idx₂ hidx₂ => ?_⟩
  rw [hu, ht']
  by_cases heq : s₂ = side ∧ idx₂ = idx
  · obtain ⟨rfl, rfl⟩ := heq
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact Prod.ext (pairQuotAt_writePair_self hvL.hw_pos s.mem hq)
      (pairValAt_writePair_self s.mem hv_lt)
  · rw [ite_eq_right heq]
    have hp_ne := fun hp => heq (hi.toPhys_inj hidx₂ hidx hp)
    exact Prod.ext (pairQuotAt_writePair_of_ne hvL.hw_pos s.mem hp_ne)
      (pairValAt_writePair_of_ne hvL.hw_pos s.mem hp_ne)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
