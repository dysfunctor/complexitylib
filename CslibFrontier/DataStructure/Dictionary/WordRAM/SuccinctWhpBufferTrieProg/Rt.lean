/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
import CslibFrontier.Tactic.WramOmega

/-!
# Flat `BufRt` Descriptor, `BufRt.Valid`, `BufEpFrame`, and Admissibility Preconditions

Flat 14-word runtime parameter structure `BufRt` with `word_enc_structure` (`encBufRt`),
minimal layout-validity predicate `BufRt.Valid`, memory representation `BufRt.MemRep`, dirty-bucket
tail frame `BufRt.ItemsTailFrame`, operation preconditions (`BufRtReadPre`, `BufRtInsertPre`,
`BufRtCheckSlotPre`, `BufRtClearStepsPre`), and static `SuccinctWhp` bridges (`mkBufRt`,
`BufEpFrame`, `BufReadGenPre`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufRt`, `encBufRt`, `mkBufRt`,
  `BufRt.Valid`, `BufRt.MemRep`, `BufRt.ItemsTailFrame`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufRtReadPre`, `BufRtInsertPre`,
  `BufRtCheckSlotPre`, `BufRtClearStepsPre`, `BufEpFrame`, `BufReadGenPre`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufRt.Valid.four_le_w`, `bChar_lt`,
  `fits_four_maxNodes`, `fits_three_qEp`, `fits_encode`, `child_safe`, `meta_safe`, `items_safe`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.mkBufRt_valid`,
  `bufEpFrame_of_rwConfined`, `BufEpFrame.refl`, `BufEpFrame.trans`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local wram_arith] maxTrieNodesWhp trieChildEntriesWhp

/-- Flat 14-word scalar runtime parameter descriptor for an epoch character-trie buffer. -/
structure BufRt where
  /-- Base memory address of the buffer layout. -/
  base : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Global pointer bit-width `gBits`. -/
  gBits : ℕ
  /-- Character bit-width `bChar`. -/
  bChar : ℕ
  /-- Character alphabet size `2 ^ bChar`. -/
  powBChar : ℕ
  /-- Character mask `2 ^ bChar - 1`. -/
  maskBChar : ℕ
  /-- Constant trie depth `cTab`. -/
  cTab : ℕ
  /-- Epoch item-log capacity `qEp`. -/
  qEp : ℕ
  /-- Maximum trie node capacity `maxNodes`. -/
  maxNodes : ℕ
  /-- Word offset of the child-pointer array. -/
  offChild : ℕ
  /-- Word offset of the per-node metadata array. -/
  offMeta : ℕ
  /-- Word offset of the item-log array. -/
  offItems : ℕ
  /-- Header word offset of `nodeAlloc`. -/
  hdrNA : ℕ
  /-- Header word offset of `itemAlloc`. -/
  hdrIA : ℕ
  deriving DecidableEq

/-- Faithful 14-word register encoding of `BufRt`. -/
word_enc_structure encBufRt : BufRt where
  base : wordWords, w : wordWords, gBits : wordWords, bChar : wordWords,
  powBChar : wordWords, maskBChar : wordWords, cTab : wordWords, qEp : wordWords,
  maxNodes : wordWords, offChild : wordWords, offMeta : wordWords,
  offItems : wordWords, hdrNA : wordWords, hdrIA : wordWords

instance : WordEncoding BufRt := ⟨14, encBufRt⟩

namespace BufRt

variable (rt : BufRt)

/-- Entry count `maxNodes * powBChar` of the child-pointer array. -/
abbrev childEntries := rt.maxNodes * rt.powBChar
/-- Entry count `6 * maxNodes` of the per-node metadata array. -/
@[local wram_arith] abbrev metaEntries := 6 * rt.maxNodes
/-- Entry count `6 * qEp + 6` of the item-log and dirty-buckets array. -/
@[local wram_arith] abbrev itemsEntries := 6 * rt.qEp + 6

/-- Packed read of child `(u, ch)`. -/
abbrev rdChild (m : ℕ → ℕ) (u ch : ℕ) :=
  readPacked (rt.base + rt.offChild) rt.gBits rt.w m (u * rt.powBChar + ch)
/-- Packed read of metadata slot `i`. -/
abbrev rdMeta (m : ℕ → ℕ) (i : ℕ) := readPacked (rt.base + rt.offMeta) rt.gBits rt.w m i
/-- Packed read of item-log slot `i`. -/
abbrev rdItems (m : ℕ → ℕ) (i : ℕ) := readPacked (rt.base + rt.offItems) rt.gBits rt.w m i

/-- Address interval of a `gBits`-bit packed array of length `N` at `rt.base + off`. -/
abbrev seg (off N : ℕ) : Set ℕ :=
  Set.Ico (rt.base + off) (rt.base + off + packedWords N rt.gBits rt.w)

/-- Two-word header address set `{base + hdrNA, base + hdrIA}`. -/
@[expose] def hdrSet : Set ℕ := {rt.base + rt.hdrNA, rt.base + rt.hdrIA}
/-- Address set of the child-pointer array. -/
@[expose] def childSet : Set ℕ := rt.seg rt.offChild rt.childEntries
/-- Address set of the per-node metadata array. -/
@[expose] def metaSet : Set ℕ := rt.seg rt.offMeta rt.metaEntries
/-- Address set of the item-log array. -/
@[expose] def itemsSet : Set ℕ := rt.seg rt.offItems rt.itemsEntries
/-- Disjoint union of all words owned by `rt`. -/
@[expose] def ownedSet : Set ℕ := rt.hdrSet ∪ rt.childSet ∪ rt.metaSet ∪ rt.itemsSet
/-- Exclusive upper bound of the buffer layout in memory. -/
@[expose, local wram_arith] def endAddr :=
  rt.base + rt.offItems + packedWords rt.itemsEntries rt.gBits rt.w
/-- All owned addresses lie below frontier `fr`. -/
@[expose] def inFrontier (fr : ℕ) := rt.endAddr ≤ fr

/-- Minimal layout-validity predicate for an in-place `BufRt` at word width `wM`. -/
structure Valid (wM : ℕ) : Prop where
  /-- Descriptor word width matches `wM`. -/
  hwEq : wM = rt.w
  /-- Pointer bit-width fits in a machine word. -/
  hgBits : rt.gBits ≤ wM
  /-- Character bit-width fits in `gBits`. -/
  hbCharG : rt.bChar ≤ rt.gBits
  /-- Character radix equals `2 ^ bChar`. -/
  hpowBChar : rt.powBChar = 2 ^ rt.bChar
  /-- Character mask equals `2 ^ bChar - 1`. -/
  hmaskBChar : rt.maskBChar = 2 ^ rt.bChar - 1
  /-- At least the root node fits in `maxNodes`. -/
  hmaxNodesPos : 1 ≤ rt.maxNodes
  /-- Every node index fits strictly in `gBits` bits. -/
  hmaxNodesCap : rt.maxNodes < 2 ^ rt.gBits
  /-- Every item slot index and `id + 1` fits in `gBits` bits. -/
  hqEpCap : rt.qEp < 2 ^ rt.gBits
  /-- Total child-table entry count fits in a machine word. -/
  hfitChild : Fits wM rt.childEntries
  /-- The two header offsets are distinct. -/
  hhdrNe : rt.hdrNA ≠ rt.hdrIA
  /-- `hdrNA` precedes the child array. -/
  hhdrNA : rt.hdrNA < rt.offChild
  /-- `hdrIA` precedes the child array. -/
  hhdrIA : rt.hdrIA < rt.offChild
  /-- Child array precedes metadata array without overlap. -/
  hdisjCM : rt.offChild + packedWords rt.childEntries rt.gBits rt.w ≤ rt.offMeta
  /-- Metadata array precedes item-log array without overlap. -/
  hdisjMI : rt.offMeta + packedWords rt.metaEntries rt.gBits rt.w ≤ rt.offItems
  /-- End address fits in a machine word. -/
  hfitEnd : Fits wM rt.endAddr

theorem items_seg_le_end :
    rt.base + rt.offItems + packedWords rt.itemsEntries rt.gBits rt.w ≤ rt.endAddr := by
  wram_omega

namespace Valid

variable {rt} {wM : ℕ}

theorem one_lt_pow_gBits (hv : rt.Valid wM) : 1 < 2 ^ rt.gBits :=
  lt_of_le_of_lt hv.hmaxNodesPos hv.hmaxNodesCap

private theorem gBits_pos (hv : rt.Valid wM) : 1 ≤ rt.gBits := by
  by_contra h
  have hg0 : rt.gBits = 0 := by omega
  have h1 := hv.one_lt_pow_gBits
  simp [hg0] at h1

theorem four_le_w (hv : rt.Valid wM) : 4 ≤ wM := by
  by_contra hlt
  have hw3 : wM ≤ 3 := by omega
  have hg1 := hv.gBits_pos
  have hoff : 2 ≤ rt.offChild := by
    have := hv.hhdrNe
    have := hv.hhdrNA
    have := hv.hhdrIA
    omega
  have hw_pos : 1 ≤ rt.w := by
    by_contra hw0
    have h0 : rt.w = 0 := by omega
    have hwe : wM = 0 := hv.hwEq.trans h0
    have hend : rt.endAddr < 1 := by
      have := hv.hfitEnd
      rw [hwe] at this
      exact this
    have : 2 ≤ rt.endAddr := by
      have := hv.hdisjCM
      have := hv.hdisjMI
      wram_omega
    omega
  have hitem_div : 2 ≤ (rt.itemsEntries * rt.gBits + rt.w - 1) / rt.w := by
    have hnum : 6 ≤ rt.itemsEntries * rt.gBits := by
      have h6 : 6 ≤ rt.itemsEntries := by wram_omega
      exact h6.trans (Nat.le_mul_of_pos_right _ hg1)
    have hrw : rt.w ≤ 3 := hv.hwEq ▸ hw3
    exact (Nat.le_div_iff_mul_le hw_pos).mpr (by omega)
  have hc2 : 2 ≤ packedWords rt.childEntries rt.gBits rt.w :=
    Nat.le_add_left 2 _
  have hm2 : 2 ≤ packedWords rt.metaEntries rt.gBits rt.w :=
    Nat.le_add_left 2 _
  have hi4 : 4 ≤ packedWords rt.itemsEntries rt.gBits rt.w := by
    unfold packedWords
    exact Nat.add_le_add_right hitem_div 2
  have h10 : 10 ≤ rt.endAddr := by
    have := hv.hdisjCM
    have := hv.hdisjMI
    wram_omega
  have hpow : 2 ^ wM ≤ 8 := Nat.pow_le_pow_right (by decide) hw3
  have hfit : rt.endAddr < 2 ^ wM := hv.hfitEnd
  exact absurd (h10.trans_lt (hfit.trans_le hpow)) (by decide)

theorem hw_pos (hv : rt.Valid wM) : 0 < rt.w := by
  have := hv.four_le_w
  have := hv.hwEq
  omega

theorem fits_const (hv : rt.Valid wM) {K : ℕ} (hK : K ≤ 15) : Fits wM K :=
  (by omega : K < 2 ^ 4).trans_le (Nat.pow_le_pow_right (by decide) hv.four_le_w)

theorem bChar_lt (hv : rt.Valid wM) : rt.bChar < wM := by
  have h1 : 2 ^ rt.bChar ≤ rt.childEntries := by
    rw [← hv.hpowBChar]
    exact Nat.le_mul_of_pos_left _ hv.hmaxNodesPos
  have hlt : 2 ^ rt.bChar < 2 ^ wM := h1.trans_lt hv.hfitChild
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt

private theorem div_le_packedWords (N k w : ℕ) (hw : 0 < w) :
    (N * k) / w ≤ packedWords N k w := by
  unfold packedWords
  have h1 : N * k ≤ N * k + w - 1 := by omega
  exact (Nat.div_le_div_right h1).trans (Nat.le_add_right _ 2)

private theorem fits_mul_le_end (hv : rt.Valid wM) {k N : ℕ} (entries : ℕ)
    (hk4 : k ≤ 4) (hN_lt : N < 2 ^ rt.gBits) (hN_le : 6 * N ≤ entries)
    (hent_le : packedWords entries rt.gBits rt.w ≤ rt.endAddr) :
    Fits wM (k * N) := by
  have h4w := hv.four_le_w
  by_cases hcase : rt.gBits + 2 ≤ wM
  · have hlt : 4 * N < 2 ^ (rt.gBits + 2) := by
      rw [Nat.pow_add, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_comm (2 ^ rt.gBits) 4]
      exact Nat.mul_lt_mul_of_pos_left hN_lt (by decide)
    exact (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right N hk4) hlt).trans_le
      (Nat.pow_le_pow_right (by decide) hcase)
  · have hge : wM - 1 ≤ rt.gBits := by omega
    have hw_pos : 0 < rt.w := hv.hw_pos
    have h4w_6g : 4 * rt.w ≤ 6 * rt.gBits := by
      have : wM = rt.w := hv.hwEq
      omega
    have hkw_6g : k * rt.w ≤ 6 * rt.gBits :=
      (Nat.mul_le_mul_right rt.w hk4).trans h4w_6g
    have hmul : k * N * rt.w ≤ entries * rt.gBits := by
      calc k * N * rt.w = N * (k * rt.w) := by ring
        _ ≤ N * (6 * rt.gBits) := Nat.mul_le_mul_left _ hkw_6g
        _ = (6 * N) * rt.gBits := by ring
        _ ≤ entries * rt.gBits := Nat.mul_le_mul_right _ hN_le
    have hdiv : k * N ≤ packedWords entries rt.gBits rt.w :=
      ((Nat.le_div_iff_mul_le hw_pos).mpr hmul).trans
        (div_le_packedWords entries rt.gBits rt.w hw_pos)
    exact hv.hfitEnd.of_le (hdiv.trans hent_le)

theorem hdrNA_lt_end (hv : rt.Valid wM) : rt.base + rt.hdrNA < rt.endAddr := by
  have := hv.hhdrNA
  have := hv.hdisjCM
  have := hv.hdisjMI
  wram_omega

theorem hdrIA_lt_end (hv : rt.Valid wM) : rt.base + rt.hdrIA < rt.endAddr := by
  have := hv.hhdrIA
  have := hv.hdisjCM
  have := hv.hdisjMI
  wram_omega

theorem child_seg_le_end (hv : rt.Valid wM) :
    rt.base + rt.offChild + packedWords rt.childEntries rt.gBits rt.w ≤ rt.endAddr := by
  have := hv.hdisjCM
  have := hv.hdisjMI
  wram_omega

theorem meta_seg_le_end (hv : rt.Valid wM) :
    rt.base + rt.offMeta + packedWords rt.metaEntries rt.gBits rt.w ≤ rt.endAddr := by
  have := hv.hdisjMI
  wram_omega

theorem fits_four_maxNodes (hv : rt.Valid wM) : Fits wM (4 * rt.maxNodes) :=
  hv.fits_mul_le_end rt.metaEntries (by decide) hv.hmaxNodesCap (by wram_omega)
    (by
      have := hv.meta_seg_le_end
      omega)

theorem fits_three_qEp (hv : rt.Valid wM) : Fits wM (3 * rt.qEp) :=
  hv.fits_mul_le_end rt.itemsEntries (by decide) hv.hqEpCap (by wram_omega)
    (by
      have := rt.items_seg_le_end
      omega)

theorem fits_hdrNA (hv : rt.Valid wM) : Fits wM (rt.base + rt.hdrNA) :=
  hv.hfitEnd.of_le hv.hdrNA_lt_end.le

theorem fits_hdrIA (hv : rt.Valid wM) : Fits wM (rt.base + rt.hdrIA) :=
  hv.hfitEnd.of_le hv.hdrIA_lt_end.le

theorem fits_encode (hv : rt.Valid wM) (hcTab : Fits wM rt.cTab) :
    ∀ i, Fits wM (encBufRt rt i) := by
  have hpow : Fits wM rt.powBChar :=
    hv.hfitChild.of_le (Nat.le_mul_of_pos_left _ hv.hmaxNodesPos)
  have hmask : Fits wM rt.maskBChar := by
    apply hpow.of_le
    rw [hv.hpowBChar, hv.hmaskBChar]
    have : 1 ≤ 2 ^ rt.bChar := Nat.one_le_pow _ _ (by decide)
    omega
  refine encBufRt_fits (a := rt)
    (by wram_omega [hv.hfitEnd, rt.items_seg_le_end])
    (hv.hwEq ▸ Nat.lt_two_pow_self)
    (hv.hgBits.trans_lt Nat.lt_two_pow_self)
    (hv.bChar_lt.trans Nat.lt_two_pow_self)
    hpow hmask hcTab
    (by wram_omega [hv.fits_three_qEp])
    (by wram_omega [hv.fits_four_maxNodes])
    (by wram_omega [hv.hfitEnd, hv.child_seg_le_end])
    (by wram_omega [hv.hfitEnd, hv.meta_seg_le_end])
    (by wram_omega [hv.hfitEnd, rt.items_seg_le_end])
    (by wram_omega [hv.hfitEnd, hv.hdrNA_lt_end])
    (by wram_omega [hv.hfitEnd, hv.hdrIA_lt_end])

theorem child_safe (hv : rt.Valid wM) {idx : ℕ} (hidx : idx < rt.childEntries) :
    ∃ N, wM = rt.w ∧ 0 < wM ∧ rt.gBits ≤ wM ∧ idx < N ∧
      Fits wM (rt.base + rt.offChild + packedWords N rt.gBits wM) :=
  ⟨rt.childEntries, hv.hwEq, hv.hwEq ▸ hv.hw_pos, hv.hgBits, hidx,
    hv.hfitEnd.of_le (hv.hwEq ▸ hv.child_seg_le_end)⟩

theorem meta_safe (hv : rt.Valid wM) {idx : ℕ} (hidx : idx < rt.metaEntries) :
    ∃ N, wM = rt.w ∧ 0 < wM ∧ rt.gBits ≤ wM ∧ idx < N ∧
      Fits wM (rt.base + rt.offMeta + packedWords N rt.gBits wM) :=
  ⟨rt.metaEntries, hv.hwEq, hv.hwEq ▸ hv.hw_pos, hv.hgBits, hidx,
    hv.hfitEnd.of_le (hv.hwEq ▸ hv.meta_seg_le_end)⟩

theorem items_safe (hv : rt.Valid wM) {idx : ℕ} (hidx : idx < rt.itemsEntries) :
    ∃ N, wM = rt.w ∧ 0 < wM ∧ rt.gBits ≤ wM ∧ idx < N ∧
      Fits wM (rt.base + rt.offItems + packedWords N rt.gBits wM) :=
  ⟨rt.itemsEntries, hv.hwEq, hv.hwEq ▸ hv.hw_pos, hv.hgBits, hidx,
    hv.hfitEnd.of_le (hv.hwEq ▸ rt.items_seg_le_end)⟩

theorem owned_lt_end (hv : rt.Valid wM) : ∀ a ∈ rt.ownedSet, a < rt.endAddr := by
  intro a ha
  unfold ownedSet hdrSet childSet metaSet itemsSet seg at ha
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha
  have := hv.hdrNA_lt_end
  have := hv.hdrIA_lt_end
  have := hv.child_seg_le_end
  have := hv.meta_seg_le_end
  have := rt.items_seg_le_end
  rcases ha with (((rfl | rfl) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩ <;> omega

end Valid

/-- Representation invariant `rt.MemRep tr m`: memory `m` at `rt` represents `tr : BufTrie`. -/
@[expose] def MemRep (tr : BufTrie) (m : ℕ → ℕ) : Prop :=
  tr.nodeAlloc ≤ rt.maxNodes ∧ tr.itemAlloc ≤ rt.qEp ∧
  m (rt.base + rt.hdrNA) = tr.nodeAlloc ∧ m (rt.base + rt.hdrIA) = tr.itemAlloc ∧
  (∀ u < rt.maxNodes, ∀ ch < rt.powBChar, rt.rdChild m u ch = tr.trieChild u ch) ∧
  (∀ u, 1 ≤ u → u < tr.nodeAlloc →
    rt.rdMeta m (4 * u) = tr.nodeParent u ∧ rt.rdMeta m (4 * u + 1) = tr.nodeChar u) ∧
  (∀ u < tr.nodeAlloc, rt.rdMeta m (4 * u + 2) = tr.nodeLeafItem u ∧
    (tr.nodeLeafItem u ≠ 0 → rt.rdMeta m (4 * u + 3) = tr.nodeActive u)) ∧
  (∀ id < tr.itemAlloc, rt.rdItems m id = tr.itemLeaf id ∧
    rt.rdItems m (rt.qEp + id) = tr.itemBucket id ∧ rt.rdItems m (2 * rt.qEp + id) = tr.itemLoc id)

theorem MemRep.congr {rt : BufRt} {tr : BufTrie} {m₁ m₂ : ℕ → ℕ} (hw : 0 < rt.w)
    (h : ∀ a ∈ rt.ownedSet, m₂ a = m₁ a) (hrep : rt.MemRep tr m₁) : rt.MemRep tr m₂ := by
  obtain ⟨hna, hia, hna_eq, hia_eq, hch, hpar, hlf, hit⟩ := hrep
  have hc : ∀ a, rt.base + rt.offChild ≤ a ∧
      a < rt.base + rt.offChild + packedWords rt.childEntries rt.gBits rt.w → m₂ a = m₁ a :=
    fun a ha => h a (Or.inl (Or.inl (Or.inr ha)))
  have hm : ∀ a, rt.base + rt.offMeta ≤ a ∧
      a < rt.base + rt.offMeta + packedWords rt.metaEntries rt.gBits rt.w → m₂ a = m₁ a :=
    fun a ha => h a (Or.inl (Or.inr ha))
  have hi : ∀ a, rt.base + rt.offItems ≤ a ∧
      a < rt.base + rt.offItems + packedWords rt.itemsEntries rt.gBits rt.w → m₂ a = m₁ a :=
    fun a ha => h a (Or.inr ha)
  dsimp only [BufRt.metaEntries] at hm
  dsimp only [BufRt.itemsEntries] at hi
  refine ⟨hna, hia,
    (h _ (Or.inl (Or.inl (Or.inl (Or.inl rfl))))).trans hna_eq,
    (h _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))).trans hia_eq,
    fun u hu ch hch_lt =>
      (readPacked_congr hw (hidx := mul_add_lt_mul_bound hu hch_lt) hc).trans
        (hch u hu ch hch_lt),
    fun u hu1 hu =>
      ⟨(readPacked_congr hw (hidx := by omega) hm).trans (hpar u hu1 hu).1,
       (readPacked_congr hw (hidx := by omega) hm).trans (hpar u hu1 hu).2⟩,
    fun u hu =>
      ⟨(readPacked_congr hw (hidx := by omega) hm).trans (hlf u hu).1,
       fun hnz => (readPacked_congr hw (hidx := by omega) hm).trans ((hlf u hu).2 hnz)⟩,
    fun id hid =>
      ⟨(readPacked_congr hw (hidx := by omega) hi).trans (hit id hid).1,
       (readPacked_congr hw (hidx := by omega) hi).trans (hit id hid).2.1,
       (readPacked_congr hw (hidx := by omega) hi).trans (hit id hid).2.2⟩⟩

/-- Tail-slice frame for `itemsSet` (`[3 * qEp, 6 * qEp + 6)`, housing `dirtyBuckets` in SOSA). -/
@[expose] def ItemsTailFrame (m₁ m₂ : ℕ → ℕ) : Prop :=
  ∀ idx, 3 * rt.qEp ≤ idx → idx < rt.itemsEntries → rt.rdItems m₂ idx = rt.rdItems m₁ idx

namespace ItemsTailFrame

theorem refl {rt : BufRt} (m : ℕ → ℕ) : rt.ItemsTailFrame m m := fun _ _ _ => rfl

theorem trans {rt : BufRt} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁₂ : rt.ItemsTailFrame m₁ m₂) (h₂₃ : rt.ItemsTailFrame m₂ m₃) :
    rt.ItemsTailFrame m₁ m₃ :=
  fun idx hlo hhi => (h₂₃ idx hlo hhi).trans (h₁₂ idx hlo hhi)

theorem of_disjoint {rt : BufRt} {W : Set ℕ} {m₁ m₂ : ℕ → ℕ} (hw : 0 < rt.w)
    (hdisj : Disjoint W rt.itemsSet) (hm : ∀ a ∉ W, m₂ a = m₁ a) :
    rt.ItemsTailFrame m₁ m₂ :=
  fun _ _ hhi => readPacked_congr hw (hidx := hhi) fun a ⟨hlo, hlt⟩ =>
    hm a (Set.disjoint_right.mp hdisj ⟨hlo, hlt⟩)

end ItemsTailFrame

end BufRt

/-- Precondition for read-only and delete `BufRt` operations. -/
@[expose] def BufRtReadPre (w : ℕ) : BufRt × ℕ → Memory.State → Prop
  | (rt, _), s =>
    rt.Valid w ∧ ∃ tr mapFn, rt.MemRep tr s.mem ∧ ValidBufTrie rt.cTab rt.bChar tr mapFn

/-- Precondition for `bufInsertRtProg`. -/
@[expose] def BufRtInsertPre (w : ℕ) : (BufRt × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((rt, _), _), s => rt.Valid w ∧ ∃ tr mapFn, rt.MemRep tr s.mem ∧
      ValidBufTrie rt.cTab rt.bChar tr mapFn ∧ tr.nodeAlloc + rt.cTab ≤ rt.maxNodes ∧
      tr.itemAlloc < rt.qEp

/-- Precondition for `bufCheckSlotRtProg`. -/
@[expose] def BufRtCheckSlotPre (w : ℕ) : BufRt × ℕ → Memory.State → Prop
  | (rt, _), s => rt.Valid w ∧ s.mem (rt.base + rt.hdrNA) ≤ rt.maxNodes ∧
      s.mem (rt.base + rt.hdrIA) ≤ rt.qEp

/-- Precondition for `bufClearStepsRtProg`. -/
@[expose] def BufRtClearStepsPre (w : ℕ) : BufRt × ℕ → Memory.State → Prop
  | (rt, _), s => rt.Valid w ∧ ∃ tr, rt.MemRep tr s.mem ∧ ClearableBufTrie tr

/-- Pure constructor for `BufRt`. -/
@[expose] def mkBufRt (c U V w n_max base ep : ℕ) : BufRt where
  base := base
  w := w
  gBits := globalPtrBits n_max
  bChar := bCharWhp n_max
  powBChar := 2 ^ bCharWhp n_max
  maskBChar := 2 ^ bCharWhp n_max - 1
  cTab := cTabWhp c
  qEp := qEpochWhp n_max
  maxNodes := maxTrieNodesWhp c n_max
  offChild := if ep = 0 then offTrieChild0 c U V w n_max else offTrieChild1 c U V w n_max
  offMeta := if ep = 0 then offTrieMeta0 c U V w n_max else offTrieMeta1 c U V w n_max
  offItems := if ep = 0 then offTrieItems0 c U V w n_max else offTrieItems1 c U V w n_max
  hdrNA := if ep = 0 then hdrBuf0NodeAlloc else hdrBuf1NodeAlloc
  hdrIA := if ep = 0 then hdrBuf0ItemAlloc else hdrBuf1ItemAlloc

theorem mkBufRt_endAddr_le {c U V w n_max base ep : ℕ} (hep : ep = 0 ∨ ep = 1) :
    (mkBufRt c U V w n_max base ep).endAddr ≤ base + largeSpaceWhp c U V w n_max := by
  have hch := largeOffsetChain c U V w n_max
  rcases hep with rfl | rfl <;>
    (dsimp only [BufRt.endAddr, BufRt.itemsEntries, mkBufRt]
     simp only [↓reduceIte, Nat.one_ne_zero]
     omega)

theorem mkBufRt_valid {c U V w₀ n_max w base ep : ℕ}
    (henv : WhpLargeEnv c U V w₀ n_max w base) (hep : ep = 0 ∨ ep = 1) :
    (mkBufRt c U V w₀ n_max base ep).Valid w := by
  have hth := henv.2.2.2.1
  have hw_eq := henv.2.2.1
  subst hw_eq
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  have hpow_g : n_max < 2 ^ globalPtrBits n_max :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n_max) (Nat.le_pow_clog Nat.one_lt_two (n_max + 1))
  obtain ⟨_, _, _, _, _, hmt_lt, hq_lt, hpow_bc⟩ := large_bounds_lt_n_max hth
  have hbc_le : bCharWhp n_max ≤ globalPtrBits n_max := by
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hpow_bc.trans hpow_g)
    omega
  obtain ⟨_, _, _, htc_le, _, _⟩ := sublinear_table_bits_le hth
  have hg_pos := globalPtrBits_pos_of_large hth
  have htc_n : trieChildEntriesWhp c n_max ≤ n_max :=
    (Nat.le_mul_of_pos_right _ hg_pos).trans htc_le
  have hch := largeOffsetChain c U V w n_max
  dsimp only [trieChildEntriesWhp] at hch
  have hfit_end : Fits w (mkBufRt c U V w n_max base ep).endAddr :=
    henv.fits_largeSpace.of_le (mkBufRt_endAddr_le hep)
  have hmn_pos : 1 ≤ maxTrieNodesWhp c n_max := by wram_omega
  rcases hep with rfl | rfl <;>
    refine ⟨rfl, hgk, hbc_le, rfl, rfl, hmn_pos,
      hmt_lt.trans hpow_g, hq_lt.trans hpow_g, henv.fits_of_le_n_max htc_n, ?_, ?_, ?_, ?_, ?_,
      hfit_end⟩ <;>
    (dsimp only [mkBufRt, BufRt.childEntries, BufRt.metaEntries, hdrBuf0NodeAlloc,
       hdrBuf0ItemAlloc, hdrBuf1NodeAlloc, hdrBuf1ItemAlloc] at *
     simp only [Nat.one_ne_zero, ↓reduceIte]
     omega)

theorem mkBufRt_memRep_iff {base c U V w n_max ep : ℕ} {tr : BufTrie} {m : ℕ → ℕ} :
    BufTrieMemRep base c U V w n_max ep tr m ↔ (mkBufRt c U V w n_max base ep).MemRep tr m :=
  Iff.rfl

/-- Compositional frame invariant for writes confined to buffer `ep ∈ {0, 1}` (preserving all
non-buffer words, the opposite buffer `1 - ep`, and `dirtyBuckets` in `offTrieItems0`). -/
@[expose] def BufEpFrame (base c U V w n_max ep : ℕ) (mem₁ mem₂ : ℕ → ℕ) : Prop :=
  let rt := mkBufRt c U V w n_max base ep
  (∀ a,
    a ≠ base + rt.hdrNA →
    a ≠ base + rt.hdrIA →
    (a < base + rt.offChild ∨
      base + rt.offChild +
        packedWords (trieChildEntriesWhp c n_max) (globalPtrBits n_max) w ≤ a) →
    (a < base + rt.offMeta ∨
      base + rt.offMeta +
        packedWords (6 * maxTrieNodesWhp c n_max) (globalPtrBits n_max) w ≤ a) →
    (a < base + rt.offItems ∨
      base + rt.offItems +
        packedWords (6 * qEpochWhp n_max + 6) (globalPtrBits n_max) w ≤ a) →
    mem₂ a = mem₁ a) ∧
  (∀ idx, 3 * qEpochWhp n_max ≤ idx → idx < 6 * qEpochWhp n_max + 6 →
    readPacked (base + offTrieItems0 c U V w n_max) (globalPtrBits n_max) w mem₂ idx =
      readPacked (base + offTrieItems0 c U V w n_max) (globalPtrBits n_max) w mem₁ idx)

theorem BufEpFrame.refl {base c U V w n_max ep : ℕ} (mem : ℕ → ℕ) :
    BufEpFrame base c U V w n_max ep mem mem :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem BufEpFrame.trans {base c U V w n_max ep : ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁₂ : BufEpFrame base c U V w n_max ep m₁ m₂)
    (h₂₃ : BufEpFrame base c U V w n_max ep m₂ m₃) :
    BufEpFrame base c U V w n_max ep m₁ m₃ :=
  ⟨fun a h1 h2 h3 h4 h5 => (h₂₃.1 a h1 h2 h3 h4 h5).trans (h₁₂.1 a h1 h2 h3 h4 h5),
   fun idx h1 h2 => (h₂₃.2 idx h1 h2).trans (h₁₂.2 idx h1 h2)⟩

theorem bufEpFrame_of_rwConfined {c U V w n_max base ep : ℕ} {α : Type}
    {R W : Set ℕ} {s : Memory.State} {p : Memory.Prog α}
    (hw : 0 < w) (hep : ep = 0 ∨ ep = 1)
    (hrw : Memory.RWConfined R W s p)
    (hW : W ⊆ (mkBufRt c U V w n_max base ep).ownedSet)
    (htail : (mkBufRt c U V w n_max base ep).ItemsTailFrame
      s.mem ((Memory.spec 0).clientState s p).mem) :
    BufEpFrame base c U V w n_max ep s.mem ((Memory.spec 0).clientState s p).mem := by
  set rt := mkBufRt c U V w n_max base ep
  have hnot : ∀ a ∉ rt.ownedSet, ((Memory.spec 0).clientState s p).mem a = s.mem a :=
    fun a ha => hrw.mem_eq_of_not_mem fun haW => ha (hW haW)
  refine ⟨fun a h1 h2 h3 h4 h5 => hnot a ?_, fun idx hlo hhi => ?_⟩
  · unfold BufRt.ownedSet BufRt.hdrSet BufRt.childSet BufRt.metaSet BufRt.itemsSet BufRt.seg
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico]
    dsimp only [rt, mkBufRt, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries] at *
    wram_omega
  · rcases hep with rfl | rfl
    · exact htail idx hlo hhi
    · have hch := largeOffsetChain c U V w n_max
      dsimp only [trieChildEntriesWhp] at hch
      refine readPacked_congr hw (hidx := hhi) fun a ⟨ha1, ha2⟩ => hnot a ?_
      unfold BufRt.ownedSet BufRt.hdrSet BufRt.childSet BufRt.metaSet BufRt.itemsSet BufRt.seg
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico]
      dsimp only [rt, mkBufRt, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries,
        hdrBuf1NodeAlloc, hdrBuf1ItemAlloc]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      omega

/-- Shared read/delete admissibility precondition on `(((cp, base), ep), rKey)`. -/
@[expose] def BufReadGenPre (w : ℕ) :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, base), ep), _), s =>
    ∃ c U V w₀ n_max tr mapFn,
      WhpLargeEnv c U V w₀ n_max w base ∧
      cp = mkWhpCoreParams c U V w₀ n_max ∧
      (ep = 0 ∨ ep = 1) ∧
      BufTrieMemRep base c U V w₀ n_max ep tr s.mem ∧
      ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr mapFn

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
