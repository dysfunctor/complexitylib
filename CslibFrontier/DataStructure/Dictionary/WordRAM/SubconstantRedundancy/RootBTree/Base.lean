/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Bitstream-Backed SWAR B+-Tree Base Operations on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)).
Compiles the bounded-height top-down SWAR B+-tree primitives of
`CslibFrontier.DataStructure.Dictionary.SuccinctWhpSwarBTree` (`hMaxBTree = 42`) inside a unified
bitstream (`BTreeSliceEnv`, `extractBTreeSlice`, `BTreeEnvValid`, `BTreeSliceRep`) into
parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines certified with `Memory.FramedTriple` and
`Realizes .exact`: node I/O (`readBTreeNodeGenProg`, `writeBTreeNodeGenProg`), slice reset
(`btreeResetGenProg`), bounded root-to-leaf descent (`descendToLeafLoopProg`), exact lookup
(`btreeLookupGenProg`), lazy leaf deletion (`btreeDeleteGenProg`), and in-place value update
(`btreeUpdateGenProg`), leaving insertion, proactive splitting, and root-table integration under
`#5349`. Unlike the word-aligned B+-tree nodes of `ResizableSuccinctWhp.LargeBTreeProg` and
`SuccinctWhpSwarProg`, `RootBTree` packs slices and nodes at arbitrary bitstream offset
`sliceBitOff` over `Bitstream.readBitsAt` / `writeBitsAt` for subconstant-redundancy shared root
layouts.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeSliceEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeSliceEnv.writeRegion`
  : 7-word bitstream B+-tree slice descriptor and enclosing write region.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeKeysBits`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeValsBits`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeNodeBits`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeSliceBits`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeNodeOff`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeNodeKeysOff`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeNodeValsOff`:
  bit widths and bit offsets within a bitstream slice.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.extractBTreeNode`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.extractBTreeSlice`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeEnvValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeSliceRep`:
  pure node/slice extraction, parameter and frontier validity structure, and height-bounded
  partial-map representation invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.readBTreeNodeGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.writeBTreeNodeGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeNodePre`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeResetGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeResetPre`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.descendToLeafLoopProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.DescendToLeafLoopPre`:
  node I/O, empty-slice reset, and bounded descent programs and safety domains.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeLookupGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeQueryPre`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeDeleteGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.btreeUpdateGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.BTreeUpdatePre`:
  `O(1)` worst-case lookup, lazy deletion, and value-update programs and preconditions.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.extractBTreeSlice_congr`:
  slice region congruence for arbitrary shared bitstream slices.
* `RootBTree.readBTreeNodeGenProg_framedTriple`, `RootBTree.realizes_readBTreeNodeGen`,
  `RootBTree.writeBTreeNodeGenProg_framedTriple`, `RootBTree.realizes_writeBTreeNodeGen`: framed
  specifications and `Realizes .exact` certificates for bitstream node I/O.
* `RootBTree.btreeResetGenProg_framedTriple`, `RootBTree.realizes_btreeResetGen`,
  `RootBTree.descendToLeafLoopProg_framedTriple`, `RootBTree.realizes_descendToLeafLoop`: reset
  (`cost = 8`) and iterative descent (`cost ≤ 6 * fuel`) framed triples and certificates.
* `RootBTree.btreeLookupGenProg_framedTriple`, `RootBTree.realizes_btreeLookupGen`,
  `RootBTree.btreeDeleteGenProg_framedTriple`, `RootBTree.realizes_btreeDeleteGen`,
  `RootBTree.btreeUpdateGenProg_framedTriple`, `RootBTree.realizes_btreeUpdateGen`: exact lookup
  (`cost ≤ 262`), deletion (`cost ≤ 274`), and value update (`cost ≤ 274`) certificates preserving
  `BTreeSliceRep`.

## Implementation notes

* `BTreeEnvValid.two_fits`, `BTreeEnvValid.keysBits_lt`, `BTreeEnvValid.slice_header_fits`,
  `slice_header_lt_totalBits`, `disjoint_slice_imp_disjoint_node`,
  `nodeValsOff_lt`, `nodeKeysOff_lt`, `nodeOff_lt`, `node_meta_bitAccess`,
  `node_keys_bitAccess`, `node_vals_bitAccess`, `node_field_fits`, and
  `clientState_writeBTreeNodeGenProg_frontier` expose the bitstream geometry, word-fit,
  `BitAccessPre`, and frontier-preservation obligations shared with downstream `RootBTree` modules.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Section 4][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

/-! ## Section 1: Bitstream B+-tree slice layout, extraction, and validity -/

/-- Runtime 7-word descriptor for a bitstream-backed SWAR `BTreeSlice`. -/
structure BTreeSliceEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the enclosing bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of `alloc` (`root` and the slice nodes follow contiguously). -/
  sliceBitOff : ℕ
  /-- Fingerprint bit width `fpBits` (`W_key = fpBits + 2`). -/
  fpBits : ℕ
  /-- Value / child-index lane bit width `W_val`. -/
  valLaneBits : ℕ
  /-- Node metadata bit width `nodeMetaBits` (`4 * tMin ≤ 2 ^ nodeMetaBits`). -/
  nodeMetaBits : ℕ
  /-- Minimum degree parameter `tMin` (`3 ≤ tMin`). -/
  tMin : ℕ
  deriving DecidableEq

/-- Faithful 7-word embedding for `WordEncoding BTreeSliceEnv`. -/
word_enc_structure encBTreeSliceEnv : BTreeSliceEnv where
  w : wordWords, streamBase : wordWords, sliceBitOff : wordWords,
  fpBits : wordWords, valLaneBits : wordWords, nodeMetaBits : wordWords, tMin : wordWords

instance : WordEncoding BTreeSliceEnv := ⟨7, encBTreeSliceEnv⟩

/-- Packed `keysWord` bit width `2 * tMin * (fpBits + 2)` of one `BTreeNode`. -/
@[expose, wram_arith] def btreeKeysBits (e : BTreeSliceEnv) : ℕ :=
  2 * e.tMin * (e.fpBits + 2)

/-- Packed `valsWord` bit width `2 * tMin * valLaneBits` of one `BTreeNode`. -/
@[expose, wram_arith] def btreeValsBits (e : BTreeSliceEnv) : ℕ :=
  2 * e.tMin * e.valLaneBits

/-- Total bit width `nodeMetaBits + btreeKeysBits e + btreeValsBits e` of one `BTreeNode`. -/
@[expose, wram_arith] def btreeNodeBits (e : BTreeSliceEnv) : ℕ :=
  e.nodeMetaBits + btreeKeysBits e + btreeValsBits e

/-- Total bitstream width `2 * valLaneBits + nSlice * btreeNodeBits e` of an `nSlice`-node
`BTreeSlice`. -/
@[expose, wram_arith] def btreeSliceBits (e : BTreeSliceEnv) (nSlice : ℕ) : ℕ :=
  2 * e.valLaneBits + nSlice * btreeNodeBits e

/-- Starting bit offset of node `v` inside `e`. -/
@[expose, wram_arith] def btreeNodeOff (e : BTreeSliceEnv) (v : ℕ) : ℕ :=
  e.sliceBitOff + 2 * e.valLaneBits + v * btreeNodeBits e

/-- Starting bit offset of `keysWord` of node `v` inside `e`. -/
@[expose, wram_arith] def btreeNodeKeysOff (e : BTreeSliceEnv) (v : ℕ) : ℕ :=
  btreeNodeOff e v + e.nodeMetaBits

/-- Starting bit offset of `valsWord` of node `v` inside `e`. -/
@[expose, wram_arith] def btreeNodeValsOff (e : BTreeSliceEnv) (v : ℕ) : ℕ :=
  btreeNodeOff e v + e.nodeMetaBits + btreeKeysBits e

/-- Word region covered by writes into a `totalBits`-bit `packedWords` stream at `e.streamBase`. -/
@[expose, region_simps] def BTreeSliceEnv.writeRegion (e : BTreeSliceEnv) (totalBits : ℕ) :
    Set ℕ :=
  Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 e.w)

/-- Pure extraction of node `v` from memory `mem`. -/
@[expose] def extractBTreeNode (e : BTreeSliceEnv) (mem : ℕ → ℕ) (v : ℕ) : BTreeNode where
  metaWord := readBitsAt e.streamBase (btreeNodeOff e v) e.nodeMetaBits e.w mem
  keysWord := readBitsAt e.streamBase (btreeNodeKeysOff e v) (btreeKeysBits e) e.w mem
  valsWord := readBitsAt e.streamBase (btreeNodeValsOff e v) (btreeValsBits e) e.w mem

/-- Pure extraction of the bounded-capacity (`nSlice`) `BTreeSlice` stored at `e.sliceBitOff`. -/
@[expose] def extractBTreeSlice (e : BTreeSliceEnv) (nSlice : ℕ) (mem : ℕ → ℕ) : BTreeSlice where
  alloc := readBitsAt e.streamBase e.sliceBitOff e.valLaneBits e.w mem
  root := readBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w mem
  nodes := fun v => if v < nSlice then extractBTreeNode e mem v else ⟨0, 0, 0⟩

/-- `extractBTreeSlice` depends only on `readBitsAt` values inside
`[e.sliceBitOff, e.sliceBitOff + btreeSliceBits e nSlice)`. -/
theorem extractBTreeSlice_congr {e : BTreeSliceEnv} {nSlice : ℕ} {mem mem' : ℕ → ℕ}
    (heq : ∀ off width, e.sliceBitOff ≤ off →
      off + width ≤ e.sliceBitOff + btreeSliceBits e nSlice →
      readBitsAt e.streamBase off width e.w mem' =
        readBitsAt e.streamBase off width e.w mem) :
    extractBTreeSlice e nSlice mem' = extractBTreeSlice e nSlice mem := by
  refine BTreeSlice.ext
    (heq e.sliceBitOff e.valLaneBits le_rfl (by
      dsimp only [btreeSliceBits]
      omega))
    (heq (e.sliceBitOff + e.valLaneBits) e.valLaneBits (Nat.le_add_right _ _) (by
      dsimp only [btreeSliceBits]
      omega))
    fun v => ?_
  dsimp only [extractBTreeSlice]
  split_ifs with hv
  · have hmul : v * btreeNodeBits e + btreeNodeBits e ≤ nSlice * btreeNodeBits e := by stride_omega
    dsimp only [extractBTreeNode]
    congr 1
    · exact heq (btreeNodeOff e v) e.nodeMetaBits (by wram_omega) (by wram_omega)
    · exact heq (btreeNodeKeysOff e v) (btreeKeysBits e) (by wram_omega) (by wram_omega)
    · exact heq (btreeNodeValsOff e v) (btreeValsBits e) (by wram_omega) (by wram_omega)
  · rfl

/-- Environment, bit-width, and frontier validity for an `nSlice`-node `BTreeSliceEnv` inside a
`totalBits`-bit `packedWords` stream at word width `w`. -/
structure BTreeEnvValid (w totalBits nSlice : ℕ) (e : BTreeSliceEnv)
    (s : Memory.State) : Prop where
  /-- Enclosing machine word width matches `e.w`. -/
  w_eq : w = e.w
  /-- Minimum degree parameter `tMin` is at least `3`. -/
  tMin_ge : 3 ≤ e.tMin
  /-- Slice node capacity is positive (`1 ≤ nSlice`). -/
  nSlice_pos : 1 ≤ nSlice
  /-- Node metadata field accommodates `4 * tMin` states. -/
  four_tMin_le_pow : 4 * e.tMin ≤ 2 ^ e.nodeMetaBits
  /-- SWAR capacity `2 * tMin` fits in the `(fpBits + 2)`-bit key lane. -/
  two_tMin_lt_pow : 2 * e.tMin < 2 ^ (e.fpBits + 2)
  /-- Slice capacity `nSlice` fits in a `valLaneBits`-bit value/child lane. -/
  nSlice_lt_pow : nSlice < 2 ^ e.valLaneBits
  /-- Metadata width fits in one machine word. -/
  nodeMetaBits_le : e.nodeMetaBits ≤ w
  /-- Double `keysWord` width fits in one machine word for SWAR operations. -/
  two_keysBits_le : 2 * (2 * e.tMin) * (e.fpBits + 2) ≤ w
  /-- Double `valsWord` width fits in one machine word (`2 * tMin` value lanes < `w`). -/
  two_valsBits_lt : 2 * e.tMin * e.valLaneBits < w
  /-- Slice bit range lies inside `[0, totalBits)`. -/
  sliceEnd_le_totalBits : e.sliceBitOff + btreeSliceBits e nSlice ≤ totalBits
  /-- Slice end bit offset fits in a `w`-bit word. -/
  sliceEnd_lt_pow : e.sliceBitOff + btreeSliceBits e nSlice < 2 ^ w
  /-- Padded `packedWords` stream fits below `s.frontier`. -/
  frontier_le : e.streamBase + packedWords totalBits 1 w ≤ s.frontier

namespace BTreeEnvValid

variable {w totalBits nSlice : ℕ} {e : BTreeSliceEnv} {s : Memory.State}

/-- Transport `BTreeEnvValid` along a non-decreasing memory frontier (`s.frontier ≤ t.frontier`). -/
theorem of_frontier (hv : BTreeEnvValid w totalBits nSlice e s) {t : Memory.State}
    (hfr : s.frontier ≤ t.frontier) : BTreeEnvValid w totalBits nSlice e t :=
  { hv with frontier_le := hv.frontier_le.trans hfr }

/-- Positive fingerprint width (`1 ≤ e.fpBits`) derived from `two_tMin_lt_pow` and `tMin_ge`. -/
theorem fpBits_pos (hv : BTreeEnvValid w totalBits nSlice e s) : 1 ≤ e.fpBits := by
  by_contra h0
  have hfp0 : e.fpBits = 0 := by omega
  have h2t := hv.two_tMin_lt_pow
  rw [hfp0] at h2t
  have := hv.tMin_ge
  omega

/-- Positive value/child lane width (`1 ≤ e.valLaneBits`) derived from `nSlice_lt_pow`. -/
theorem valLaneBits_pos (hv : BTreeEnvValid w totalBits nSlice e s) : 1 ≤ e.valLaneBits :=
  Nat.pos_of_ne_zero fun h0 => by
    have hlt := hv.nSlice_lt_pow
    rw [h0, pow_zero] at hlt
    exact absurd hlt (Nat.not_lt.mpr hv.nSlice_pos)

/-- Positive node metadata width (`1 ≤ e.nodeMetaBits`) derived from `four_tMin_le_pow`. -/
theorem nodeMetaBits_pos (hv : BTreeEnvValid w totalBits nSlice e s) : 1 ≤ e.nodeMetaBits :=
  Nat.pos_of_ne_zero fun h0 => by
    have hle := hv.four_tMin_le_pow
    rw [h0, pow_zero] at hle
    have := hv.tMin_ge
    omega

/-- Minimum machine word width (`36 ≤ w`) derived from `two_keysBits_le`, `tMin_ge`, and
`fpBits_pos`. -/
theorem w_ge (hv : BTreeEnvValid w totalBits nSlice e s) : 36 ≤ w := by
  have hfp := hv.fpBits_pos
  have ht := hv.tMin_ge
  exact (Nat.mul_le_mul (by omega : 12 ≤ 2 * (2 * e.tMin))
    (by omega : 3 ≤ e.fpBits + 2)).trans hv.two_keysBits_le

/-- Positive machine word width (`0 < w`). -/
theorem w_pos (hv : BTreeEnvValid w totalBits nSlice e s) : 0 < w :=
  Nat.lt_of_lt_of_le (by decide) hv.w_ge

/-- Packed `keysWord` width fits in `w`. -/
theorem keysBits_le (hv : BTreeEnvValid w totalBits nSlice e s) : btreeKeysBits e ≤ w := by
  dsimp only [btreeKeysBits]
  have ht := hv.tMin_ge
  exact (Nat.mul_le_mul_right _ (by omega : 2 * e.tMin ≤ 2 * (2 * e.tMin))).trans
    hv.two_keysBits_le

/-- Packed `valsWord` width is strictly less than `w`. -/
theorem valsBits_lt (hv : BTreeEnvValid w totalBits nSlice e s) : btreeValsBits e < w :=
  hv.two_valsBits_lt

/-- Value lane width `e.valLaneBits` is strictly less than `w`. -/
theorem valLaneBits_lt (hv : BTreeEnvValid w totalBits nSlice e s) : e.valLaneBits < w := by
  have ht := hv.tMin_ge
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * e.tMin)).trans_lt hv.two_valsBits_lt

/-- Value lane width fits in `w`. -/
theorem valLaneBits_le (hv : BTreeEnvValid w totalBits nSlice e s) : e.valLaneBits ≤ w :=
  hv.valLaneBits_lt.le

/-- Key lane width `e.fpBits + 2` is strictly less than `w`. -/
theorem fpBits_add_two_lt (hv : BTreeEnvValid w totalBits nSlice e s) : e.fpBits + 2 < w := by
  have ht := hv.tMin_ge
  have h2k := hv.two_keysBits_le
  have hmul : 2 * (e.fpBits + 2) ≤ 2 * (2 * e.tMin) * (e.fpBits + 2) := by stride_omega
  omega

/-- Key lane width fits in `w`. -/
theorem fpBits_add_two_le (hv : BTreeEnvValid w totalBits nSlice e s) : e.fpBits + 2 ≤ w :=
  hv.fpBits_add_two_lt.le

/-- `2 * e.tMin < 2 ^ w`. -/
theorem two_tMin_lt (hv : BTreeEnvValid w totalBits nSlice e s) : 2 * e.tMin < 2 ^ w :=
  hv.two_tMin_lt_pow.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.fpBits_add_two_le)

/-- `nSlice < 2 ^ w`. -/
theorem nSlice_lt (hv : BTreeEnvValid w totalBits nSlice e s) : nSlice < 2 ^ w :=
  hv.nSlice_lt_pow.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valLaneBits_le)

/-- `btreeNodeBits e < 2 ^ w`. -/
theorem nodeBits_lt (hv : BTreeEnvValid w totalBits nSlice e s) : btreeNodeBits e < 2 ^ w := by
  have hnb_le : btreeNodeBits e ≤ btreeSliceBits e nSlice := by
    dsimp only [btreeSliceBits]
    exact (Nat.le_mul_of_pos_left _ hv.nSlice_pos).trans (Nat.le_add_left _ _)
  exact lt_of_le_of_lt (hnb_le.trans (Nat.le_add_left _ _)) hv.sliceEnd_lt_pow

/-- Constant height bound `hMaxBTree` fits in a `w`-bit word. -/
theorem hMaxBTree_lt (hv : BTreeEnvValid w totalBits nSlice e s) : hMaxBTree < 2 ^ w :=
  (hMaxBTree_eq ▸ by decide : hMaxBTree < 2 ^ 36).trans_le
    (Nat.pow_le_pow_right Nat.two_pos hv.w_ge)

/-- Constant `2` fits in a `w`-bit word. -/
theorem two_fits (hv : BTreeEnvValid w totalBits nSlice e s) : Fits w 2 :=
  (by decide : 2 < 2 ^ 36).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.w_ge)

/-- `btreeKeysBits e < w`. -/
theorem keysBits_lt (hv : BTreeEnvValid w totalBits nSlice e s) : btreeKeysBits e < w := by
  have h2k : 2 * btreeKeysBits e ≤ w :=
    (le_of_eq (Nat.mul_assoc 2 (2 * e.tMin) (e.fpBits + 2)).symm).trans hv.two_keysBits_le
  have ht := hv.tMin_ge
  have hkb : 0 < btreeKeysBits e := by
    dsimp only [btreeKeysBits]
    stride_omega
  omega

/-- Slice header bit offsets `e.sliceBitOff + e.valLaneBits` and
`e.sliceBitOff + 2 * e.valLaneBits` fit in a `w`-bit word. -/
theorem slice_header_fits (hv : BTreeEnvValid w totalBits nSlice e s) :
    Fits w (e.sliceBitOff + e.valLaneBits) ∧ Fits w (e.sliceBitOff + 2 * e.valLaneBits) := by
  have hvl := hv.valLaneBits_pos
  have h2 : Fits w (e.sliceBitOff + 2 * e.valLaneBits) := by
    have hle : e.sliceBitOff + 2 * e.valLaneBits ≤ e.sliceBitOff + btreeSliceBits e nSlice := by
      wram_omega
    exact hle.trans_lt hv.sliceEnd_lt_pow
  exact ⟨(by omega : e.sliceBitOff + e.valLaneBits < _).trans h2, h2⟩

end BTreeEnvValid

/-- Height-bounded representation invariant equating a slice `sl = extractBTreeSlice e nSlice mem`
within capacity `nSlice` to a partial map `mapFn : ℕ → Option ℕ`. -/
@[expose] def BTreeSliceRep (e : BTreeSliceEnv) (nSlice : ℕ) (sl : BTreeSlice)
    (mapFn : ℕ → Option ℕ) : Prop :=
  sl.alloc ≤ nSlice ∧
  ((sl.alloc = 0 ∧ mapFn = fun _ => none) ∨
    (1 ≤ sl.alloc ∧ ∃ T : BTreeTree,
      T.rootIdx = sl.root ∧
      T.height < hMaxBTree ∧
      ValidSubtree true e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes
        0 (2 ^ e.fpBits - 1) mapFn T))

/-! ## Section 2: Node I/O (`readBTreeNodeGenProg`, `writeBTreeNodeGenProg`) and reset -/

/-- Parameter-free `Memory.Prog` reading `BTreeNode` at index `v` inside `e`. -/
def readBTreeNodeGenProg : BTreeSliceEnv × ℕ → Memory.Prog BTreeNode
  | (e, v) => do
    let off0 := btreeNodeOff e v
    let m ← readBitsAtGenProg ⟨e.streamBase, off0, e.nodeMetaBits, e.w⟩
    let k ← readBitsAtGenProg ⟨e.streamBase, off0 + e.nodeMetaBits, btreeKeysBits e, e.w⟩
    let val ← readBitsAtGenProg
      ⟨e.streamBase, off0 + e.nodeMetaBits + btreeKeysBits e, btreeValsBits e, e.w⟩
    pure ⟨m, k, val⟩

/-- Shared precondition for `readBTreeNodeGenProg` and `writeBTreeNodeGenProg` (`d = (e, v)`). -/
@[expose] def BTreeNodePre (w : ℕ) : BTreeSliceEnv × ℕ → Memory.State → Prop
  | (e, v), s => ∃ totalBits nSlice, BTreeEnvValid w totalBits nSlice e s ∧ v < nSlice

private theorem nodeValsOff_end_le {nSlice v : ℕ} (e : BTreeSliceEnv) (hv_lt : v < nSlice) :
    btreeNodeValsOff e v + btreeValsBits e ≤ e.sliceBitOff + btreeSliceBits e nSlice := by
  have hmul : v * btreeNodeBits e + btreeNodeBits e ≤ nSlice * btreeNodeBits e := by stride_omega
  wram_omega

/-- Bit intervals disjoint from `[e.sliceBitOff, e.sliceBitOff + btreeSliceBits e nSlice)` are
disjoint from node `v`'s bit interval whenever `v < nSlice`. -/
theorem disjoint_slice_imp_disjoint_node {nSlice v off width : ℕ} {e : BTreeSliceEnv}
    (hv_lt : v < nSlice)
    (hdisj : off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) :
    off + width ≤ btreeNodeOff e v ∨ btreeNodeOff e v + btreeNodeBits e ≤ off := by
  have hnd := nodeValsOff_end_le e hv_lt
  wram_omega

/-- Bit offset `btreeNodeValsOff e v` is strictly below `totalBits` whenever `v < nSlice`. -/
theorem nodeValsOff_lt {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice) :
    btreeNodeValsOff e v < totalBits := by
  have hvs := nodeValsOff_end_le e hv_lt
  have ht := hv.tMin_ge
  have hvl := hv.valLaneBits_pos
  have hvb : 0 < btreeValsBits e := by
    dsimp only [btreeValsBits]
    stride_omega
  have hbd := hv.sliceEnd_le_totalBits
  omega

/-- Header fields `alloc` and `root` sit strictly before `totalBits` under `BTreeEnvValid`. -/
theorem slice_header_lt_totalBits {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) :
    e.sliceBitOff + 2 * e.valLaneBits < totalBits := by
  have hn := hv.nSlice_pos
  have ht := hv.tMin_ge
  have hvl := hv.valLaneBits_pos
  have hbd := hv.sliceEnd_le_totalBits
  have hnb_pos : 0 < nSlice * btreeNodeBits e := by
    dsimp only [btreeNodeBits, btreeKeysBits, btreeValsBits]
    stride_omega
  wram_omega

/-- Bit offset `btreeNodeKeysOff e v` is strictly below `totalBits` whenever `v < nSlice`. -/
theorem nodeKeysOff_lt {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice) :
    btreeNodeKeysOff e v < totalBits :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (nodeValsOff_lt hv hv_lt)

/-- Bit offset `btreeNodeOff e v` is strictly below `totalBits` whenever `v < nSlice`. -/
theorem nodeOff_lt {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice) :
    btreeNodeOff e v < totalBits :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (nodeKeysOff_lt hv hv_lt)

/-- `BitAccessPre` obligation for reading node `v`'s `metaWord`. -/
theorem node_meta_bitAccess {totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s s' : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s) (hv_lt : v < nSlice)
    (hfr : s'.frontier = s.frontier) :
    BitAccessPre e.w ⟨e.streamBase, btreeNodeOff e v, e.nodeMetaBits, e.w⟩ s' :=
  ⟨totalBits, rfl, hv.w_pos, hv.nodeMetaBits_le, nodeOff_lt hv hv_lt, hfr ▸ hv.frontier_le⟩

/-- `BitAccessPre` obligation for reading node `v`'s `keysWord`. -/
theorem node_keys_bitAccess {totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s s' : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s) (hv_lt : v < nSlice)
    (hfr : s'.frontier = s.frontier) :
    BitAccessPre e.w ⟨e.streamBase, btreeNodeOff e v + e.nodeMetaBits, btreeKeysBits e, e.w⟩ s' :=
  ⟨totalBits, rfl, hv.w_pos, hv.keysBits_le, nodeKeysOff_lt hv hv_lt, hfr ▸ hv.frontier_le⟩

/-- `BitAccessPre` obligation for reading node `v`'s `valsWord`. -/
theorem node_vals_bitAccess {totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s s' : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s) (hv_lt : v < nSlice)
    (hfr : s'.frontier = s.frontier) :
    BitAccessPre e.w
      ⟨e.streamBase, btreeNodeOff e v + e.nodeMetaBits + btreeKeysBits e, btreeValsBits e, e.w⟩
      s' :=
  ⟨totalBits, rfl, hv.w_pos, hv.valsBits_lt.le, nodeValsOff_lt hv hv_lt, hfr ▸ hv.frontier_le⟩

/-- Any offset at or below the end of node `v` fits in an `e.w`-bit word. -/
theorem node_field_fits {totalBits nSlice v : ℕ} {e : BTreeSliceEnv} {s : Memory.State}
    (hv : BTreeEnvValid e.w totalBits nSlice e s) (hv_lt : v < nSlice) {x : ℕ}
    (hx : x ≤ btreeNodeValsOff e v + btreeValsBits e) : Fits e.w x :=
  (hx.trans (nodeValsOff_end_le e hv_lt)).trans_lt hv.sliceEnd_lt_pow

/-- Exact read-only `Memory.FramedTriple` specification of `readBTreeNodeGenProg`. -/
theorem readBTreeNodeGenProg_framedTriple {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice) :
    Memory.FramedTriple w s (readBTreeNodeGenProg (e, v)) 6 ∅ fun r t =>
      r = extractBTreeNode e s.mem v ∧ t = s := by
  rcases hv.w_eq with rfl
  have hm := readBitsAtGenProg_framedTriple (s := s) (totalBits := totalBits)
    (a := ⟨e.streamBase, btreeNodeOff e v, e.nodeMetaBits, e.w⟩) rfl hv.w_pos
    (nodeOff_lt hv hv_lt) hv.frontier_le
  have hk := readBitsAtGenProg_framedTriple (s := s) (totalBits := totalBits)
    (a := ⟨e.streamBase, btreeNodeKeysOff e v, btreeKeysBits e, e.w⟩) rfl hv.w_pos
    (nodeKeysOff_lt hv hv_lt) hv.frontier_le
  have hv_rd := readBitsAtGenProg_framedTriple (s := s) (totalBits := totalBits)
    (a := ⟨e.streamBase, btreeNodeValsOff e v, btreeValsBits e, e.w⟩) rfl hv.w_pos
    (nodeValsOff_lt hv hv_lt) hv.frontier_le
  dsimp only [btreeNodeKeysOff, btreeNodeValsOff] at hk hv_rd
  unfold readBTreeNodeGenProg
  dsimp only
  framed_triple

/-- Uniform `Realizes .exact` certificate for `readBTreeNodeGenProg`. -/
theorem realizes_readBTreeNodeGen :
    Realizes .exact readBTreeNodeGenProg encode encode BTreeNodePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨e, v⟩
    obtain ⟨totalBits, nSlice, hv, hv_lt⟩ := h
    rcases hv.w_eq with rfl
    have h2t_w : Fits e.w (2 * e.tMin) := hv.two_tMin_lt
    have hfp2_w : Fits e.w (e.fpBits + 2) := hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self
    try rw [clientState_readBitsAtGenProg] at *
    try rw [clientState_readBitsAtGenProg] at *
    dsimp only at *
    first
    | exact node_meta_bitAccess hv hv_lt rfl | exact node_keys_bitAccess hv hv_lt rfl
    | exact node_vals_bitAccess hv hv_lt rfl | exact Fits.of_le h2t_w (by omega)
    | exact Fits.of_le hfp2_w (by omega)
    | exact node_field_fits hv hv_lt (by
        dsimp only [btreeNodeValsOff, btreeNodeOff, btreeKeysBits, btreeValsBits]
        omega)

/-- Parameter-free `Memory.Prog` writing `nd : BTreeNode` into node slot `v` of `e`. -/
def writeBTreeNodeGenProg : (BTreeSliceEnv × ℕ) × BTreeNode → Memory.Prog Unit
  | ((e, v), nd) => do
    let off0 := btreeNodeOff e v
    writeBitsAtGenProg (⟨e.streamBase, off0, e.nodeMetaBits, e.w⟩, nd.metaWord)
    writeBitsAtGenProg (⟨e.streamBase, off0 + e.nodeMetaBits, btreeKeysBits e, e.w⟩, nd.keysWord)
    writeBitsAtGenProg
      (⟨e.streamBase, off0 + e.nodeMetaBits + btreeKeysBits e, btreeValsBits e, e.w⟩, nd.valsWord)

/-- `writeBTreeNodeGenProg` leaves `s.frontier` unchanged. -/
theorem clientState_writeBTreeNodeGenProg_frontier (a : (BTreeSliceEnv × ℕ) × BTreeNode)
    (s : Memory.State) :
    ((Memory.spec 0).clientState s (writeBTreeNodeGenProg a)).frontier = s.frontier := by
  rcases a with ⟨⟨e, v⟩, nd⟩
  dsimp only [writeBTreeNodeGenProg]
  rw [StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg,
    StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg,
    clientState_writeBitsAtGenProg]

private def writeBTreeNodeMem (e : BTreeSliceEnv) (mem : ℕ → ℕ) (v : ℕ) (nd : BTreeNode) :
    ℕ → ℕ :=
  let m1 := writeBitsAt e.streamBase (btreeNodeOff e v) e.nodeMetaBits e.w mem nd.metaWord
  let m2 := writeBitsAt e.streamBase (btreeNodeKeysOff e v) (btreeKeysBits e) e.w m1 nd.keysWord
  writeBitsAt e.streamBase (btreeNodeValsOff e v) (btreeValsBits e) e.w m2 nd.valsWord

private theorem writeBTreeNodeMem_disjoint {w totalBits nSlice v off width : ℕ}
    {e : BTreeSliceEnv} {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (nd : BTreeNode)
    (hdisj : off + width ≤ btreeNodeOff e v ∨ btreeNodeOff e v + btreeNodeBits e ≤ off) :
    readBitsAt e.streamBase off width w (writeBTreeNodeMem e s.mem v nd) =
      readBitsAt e.streamBase off width w s.mem := by
  have hw_pos := hv.w_pos
  rcases hv.w_eq with rfl
  dsimp only [writeBTreeNodeMem]
  dsimp only [btreeNodeValsOff, btreeNodeKeysOff, btreeNodeOff, btreeNodeBits] at hdisj ⊢
  rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega),
    readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega),
    readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega)]

private theorem writeBTreeNodeMem_eq_extract {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s) (hv_lt : v < nSlice)
    {nd : BTreeNode} (hm : nd.metaWord < 2 ^ e.nodeMetaBits)
    (hk : nd.keysWord < 2 ^ btreeKeysBits e)
    (hva : nd.valsWord < 2 ^ btreeValsBits e) :
    let mem' := writeBTreeNodeMem e s.mem v nd
    extractBTreeSlice e nSlice mem' =
      { extractBTreeSlice e nSlice s.mem with
        nodes := Function.update (extractBTreeSlice e nSlice s.mem).nodes v nd } ∧
    (∀ off width, (off + width ≤ btreeNodeOff e v ∨ btreeNodeOff e v + btreeNodeBits e ≤ off) →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w s.mem) ∧
    (∀ a, a ∉ e.writeRegion totalBits → mem' a = s.mem a) := by
  have hw_pos := hv.w_pos
  have ho0 := nodeOff_lt hv hv_lt
  have ho1 := nodeKeysOff_lt hv hv_lt
  have ho2 := nodeValsOff_lt hv hv_lt
  rcases hv.w_eq with rfl
  have hmem_fr := fun off wid h =>
    writeBTreeNodeMem_disjoint hv (v := v) nd (off := off) (width := wid) h
  refine ⟨BTreeSlice.ext ?_ ?_ fun u => ?_, hmem_fr, fun a ha => ?_⟩
  · exact hmem_fr e.sliceBitOff e.valLaneBits (Or.inl (by
      dsimp only [btreeNodeOff]
      omega))
  · exact hmem_fr (e.sliceBitOff + e.valLaneBits) e.valLaneBits (Or.inl (by
      dsimp only [btreeNodeOff]
      omega))
  · by_cases huv : u = v
    · subst huv
      dsimp only [extractBTreeSlice, extractBTreeNode, writeBTreeNodeMem, btreeNodeValsOff,
        btreeNodeKeysOff, btreeNodeOff]
      rw [ite_eq_left hv_lt, Function.update_self]
      congr 1
      · rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr (by omega)),
          readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr (by omega)),
          readBitsAt_writeBitsAt_self _ _ _ _ _ hm]
      · rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr (by omega)),
          readBitsAt_writeBitsAt_self _ _ _ _ _ hk]
      · exact readBitsAt_writeBitsAt_self _ _ _ _ _ hva
    · dsimp only
      rw [Function.update_of_ne huv]
      dsimp only [extractBTreeSlice]
      split_ifs with hu_lt
      · have hd_uv : btreeNodeOff e v + btreeNodeBits e ≤ btreeNodeOff e u ∨
            btreeNodeOff e u + btreeNodeBits e ≤ btreeNodeOff e v := by
          dsimp only [btreeNodeOff]
          rcases Nat.lt_or_gt_of_ne huv with h | h
          · exact Or.inr (by stride_omega)
          · exact Or.inl (by stride_omega)
        have hnb_eq : btreeNodeBits e = e.nodeMetaBits + btreeKeysBits e + btreeValsBits e := rfl
        dsimp only [extractBTreeNode, btreeNodeKeysOff, btreeNodeValsOff]
        congr 1 <;> exact hmem_fr _ _ (by omega)
      · rfl
  · dsimp only [writeBTreeNodeMem, BTreeSliceEnv.writeRegion, Set.mem_Ico] at ha ⊢
    rw [writeBitsAt_outside hw_pos ho2 _ _ ha, writeBitsAt_outside hw_pos ho1 _ _ ha,
      writeBitsAt_outside hw_pos ho0 _ _ ha]

/-- `Memory.FramedTriple` specification of `writeBTreeNodeGenProg`, preserving all bits outside
node `v` and updating `extractBTreeSlice` at node `v`. -/
theorem writeBTreeNodeGenProg_framedTriple {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s) (hv_lt : v < nSlice)
    {nd : BTreeNode} (hm : nd.metaWord < 2 ^ e.nodeMetaBits)
    (hk : nd.keysWord < 2 ^ btreeKeysBits e)
    (hva : nd.valsWord < 2 ^ btreeValsBits e) :
    Memory.FramedTriple w s (writeBTreeNodeGenProg ((e, v), nd)) 12 (e.writeRegion totalBits)
      fun _ t =>
        Memory.WellFormed w t ∧
        t.frontier = s.frontier ∧
        extractBTreeSlice e nSlice t.mem =
          { extractBTreeSlice e nSlice s.mem with
            nodes := Function.update (extractBTreeSlice e nSlice s.mem).nodes v nd } ∧
        (∀ off width, (off + width ≤ btreeNodeOff e v ∨ btreeNodeOff e v + btreeNodeBits e ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have heq := writeBTreeNodeMem_eq_extract hv hv_lt hm hk hva
  have hnm_w := hv.nodeMetaBits_le
  have hkb_w := hv.keysBits_le
  have hvb_w := hv.valsBits_lt.le
  have hfr := hv.frontier_le
  rcases hv.w_eq with rfl
  have h1 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := btreeNodeOff e v) (width := e.nodeMetaBits)
    (val := nd.metaWord) hnm_w (nodeOff_lt hv hv_lt) hwf hfr
  have hwf1 : Memory.WellFormed e.w
      { mem := writeBitsAt e.streamBase (btreeNodeOff e v) e.nodeMetaBits e.w s.mem nd.metaWord,
        frontier := s.frontier } := hwf.writeBitsAt hnm_w nd.metaWord
  have h2 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := btreeNodeKeysOff e v) (width := btreeKeysBits e)
    (val := nd.keysWord) hkb_w (nodeKeysOff_lt hv hv_lt) hwf1 hfr
  have hwf2 : Memory.WellFormed e.w
      { mem := writeBitsAt e.streamBase (btreeNodeKeysOff e v) (btreeKeysBits e) e.w _ nd.keysWord,
        frontier := s.frontier } := hwf1.writeBitsAt hkb_w nd.keysWord
  have h3 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := btreeNodeValsOff e v) (width := btreeValsBits e)
    (val := nd.valsWord) hvb_w (nodeValsOff_lt hv hv_lt) hwf2 hfr
  have hwf3 : Memory.WellFormed e.w
      { mem := writeBTreeNodeMem e s.mem v nd, frontier := s.frontier } :=
    hwf2.writeBitsAt hvb_w nd.valsWord
  dsimp only [btreeNodeKeysOff, btreeNodeValsOff] at h2 h3
  unfold writeBTreeNodeGenProg BTreeSliceEnv.writeRegion
  dsimp only
  framed_triple

/-- Uniform `Realizes .exact` certificate for `writeBTreeNodeGenProg`. -/
theorem realizes_writeBTreeNodeGen :
    Realizes .exact writeBTreeNodeGenProg encode encode
      (fun w ((e, v), _) s => BTreeNodePre w (e, v) s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨e, v⟩, nd⟩
    obtain ⟨totalBits, nSlice, hv, hv_lt⟩ := h
    dsimp only at hv hv_lt
    rcases hv.w_eq with rfl
    have h2t_w : Fits e.w (2 * e.tMin) := hv.two_tMin_lt
    have hfp2_w : Fits e.w (e.fpBits + 2) := hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self
    have hbd_w : Fits e.w (e.sliceBitOff + btreeSliceBits e nSlice) := hv.sliceEnd_lt_pow
    have hnb_eq : btreeNodeBits e = e.nodeMetaBits + btreeKeysBits e + btreeValsBits e := rfl
    have hmul : v * btreeNodeBits e + btreeNodeBits e ≤ nSlice * btreeNodeBits e := by
      stride_omega
    try rw [clientState_writeBitsAtGenProg] at *
    try rw [clientState_writeBitsAtGenProg] at *
    dsimp only at *
    dsimp only [btreeNodeOff, btreeNodeKeysOff, btreeNodeValsOff, btreeSliceBits] at *
    dsimp only [btreeKeysBits, btreeValsBits] at hnb_eq ⊢
    first
    | exact node_meta_bitAccess hv hv_lt rfl | exact node_keys_bitAccess hv hv_lt rfl
    | exact node_vals_bitAccess hv hv_lt rfl | exact Fits.of_le hbd_w (by omega)
    | exact Fits.of_le h2t_w (by omega) | exact Fits.of_le hfp2_w (by omega)

/-- Reset a `BTreeSlice` to the unallocated empty state (`alloc = 0`, `root = 0`) in `O(1)` time. -/
def btreeResetGenProg : BTreeSliceEnv → Memory.Prog Unit
  | e => do
    writeBitsAtGenProg (⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩, 0)
    writeBitsAtGenProg (⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩, 0)

/-- Precondition for `btreeResetGenProg` at word width `w`. -/
@[expose] def BTreeResetPre (w : ℕ) : BTreeSliceEnv → Memory.State → Prop
  | e, s => ∃ totalBits nSlice, BTreeEnvValid w totalBits nSlice e s

/-- `Memory.FramedTriple` specification of `btreeResetGenProg` establishing an empty valid slice. -/
theorem btreeResetGenProg_framedTriple {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s) :
    Memory.FramedTriple w s (btreeResetGenProg e) 8 (e.writeRegion totalBits) fun _ t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      (extractBTreeSlice e nSlice t.mem).alloc = 0 ∧
      (extractBTreeSlice e nSlice t.mem).root = 0 ∧
      BTreeSliceRep e nSlice (extractBTreeSlice e nSlice t.mem) (fun _ => none) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have hw_pos := hv.w_pos
  have hvl_w := hv.valLaneBits_le
  have hhd := slice_header_lt_totalBits hv
  have hfr := hv.frontier_le
  rcases hv.w_eq with rfl
  have ho0 : e.sliceBitOff < totalBits := by omega
  have ho1 : e.sliceBitOff + e.valLaneBits < totalBits := by omega
  have h1 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := e.sliceBitOff) (width := e.valLaneBits) (val := 0)
    hvl_w ho0 hwf hfr
  have hwf1 := hwf.writeBitsAt (base := e.streamBase) (bitPos := e.sliceBitOff) hvl_w 0
  have h2 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := e.sliceBitOff + e.valLaneBits) (width := e.valLaneBits)
    (val := 0) hvl_w ho1 hwf1 hfr
  have hwf2 := hwf1.writeBitsAt (base := e.streamBase)
    (bitPos := e.sliceBitOff + e.valLaneBits) hvl_w 0
  unfold btreeResetGenProg BTreeSliceEnv.writeRegion
  dsimp only
  framed_triple
  have ha0 : (extractBTreeSlice e nSlice
      (writeBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w
        (writeBitsAt e.streamBase e.sliceBitOff e.valLaneBits e.w s.mem 0) 0)).alloc = 0 := by
    dsimp only [extractBTreeSlice]
    rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr le_rfl),
      readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)]
  have hr0 : (extractBTreeSlice e nSlice
      (writeBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w
        (writeBitsAt e.streamBase e.sliceBitOff e.valLaneBits e.w s.mem 0) 0)).root = 0 := by
    dsimp only [extractBTreeSlice]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)
  have hrep0 : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice
      (writeBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w
        (writeBitsAt e.streamBase e.sliceBitOff e.valLaneBits e.w s.mem 0) 0)) (fun _ => none) :=
    ⟨ha0.symm ▸ Nat.zero_le nSlice, Or.inl ⟨ha0, rfl⟩⟩
  refine ⟨hwf2, rfl, ha0, hr0, hrep0, fun off width hdisj => ?_, fun a ha => ?_⟩
  · dsimp only [btreeSliceBits] at hdisj
    rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega),
      readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega)]
  · dsimp only
    rw [writeBitsAt_outside hw_pos ho1 _ _ ha, writeBitsAt_outside hw_pos ho0 _ _ ha]

/-- Uniform `Realizes .exact` certificate for `btreeResetGenProg`. -/
theorem realizes_btreeResetGen :
    Realizes .exact btreeResetGenProg encode encode BTreeResetPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    obtain ⟨totalBits, nSlice, hv⟩ := h
    have hw_pos := hv.w_pos
    have hvl_w := hv.valLaneBits_le
    have hhd := slice_header_lt_totalBits hv
    have hbd_w := hv.sliceEnd_lt_pow
    have hfr := hv.frontier_le
    rcases hv.w_eq with rfl
    try rw [clientState_writeBitsAtGenProg] at *
    dsimp only [btreeSliceBits] at hbd_w
    dsimp only at *
    have ho0 : d.sliceBitOff < totalBits := by omega
    have ho1 : d.sliceBitOff + d.valLaneBits < totalBits := by omega
    first
    | exact ⟨totalBits, rfl, hw_pos, hvl_w, ho0, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hvl_w, ho1, hfr⟩
    | exact Fits.of_le hbd_w (by omega)

/-! ## Section 3: Iterative bounded root-to-leaf descent (`descendToLeafLoopProg`) -/

private def descendToLeafStepGenProg : BTreeSliceEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (e, (cur, q)) => do
    let metaWord ← readBitsAtGenProg ⟨e.streamBase, btreeNodeOff e cur, e.nodeMetaBits, e.w⟩
    if metaWord % 2 = 1 then
      pure (cur, q)
    else do
      let cnt ← pure (metaWord / 2)
      let keysWord ← readBitsAtGenProg
        ⟨e.streamBase, btreeNodeKeysOff e cur, btreeKeysBits e, e.w⟩
      let valsWord ← readBitsAtGenProg
        ⟨e.streamBase, btreeNodeValsOff e cur, btreeValsBits e, e.w⟩
      let r ← swarRankScalarProg ((e.fpBits, e.tMin), ((cnt, q), keysWord))
      let nxt ← laneGetGenProg ((e.valLaneBits, valsWord), r)
      pure (nxt, q)

private def DescendToLeafStepPre (w : ℕ) : BTreeSliceEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (cur, q)), s =>
    ∃ totalBits nSlice,
      BTreeEnvValid w totalBits nSlice e s ∧
      cur < nSlice ∧
      q < 2 ^ e.fpBits ∧
      let nd := extractBTreeNode e s.mem cur
      (nd.metaWord % 2 ≠ 1 →
        let cnt := metaCount nd.metaWord
        cnt < 2 * e.tMin ∧
        nd.keysWord < 2 ^ (cnt * (e.fpBits + 2)) ∧
        ∀ j < cnt, laneGet (e.fpBits + 2) nd.keysWord j < 2 ^ e.fpBits)

private theorem realizes_descendToLeafStepGen :
    Realizes .exact descendToLeafStepGenProg encode encode DescendToLeafStepPre (fun _ _ => 0) := by
  have hr := realizes_readBitsAtGen
  have hsr := realizesBounded_swarRankScalar.toRealizes
  have hlg := realizesBounded_laneGetGen.toRealizes
  realize
  all_goals
    clear hwords
    rcases d with ⟨e, cur, q⟩
    obtain ⟨totalBits, nSlice, hv, hcur_ns, hq_lt, hbr⟩ := h
    have hbd_w := hv.sliceEnd_lt_pow
    have hvb_w := hv.valsBits_lt
    have h2k_w := hv.two_keysBits_le
    have h2v_w := hv.two_valsBits_lt
    have ht3 := hv.tMin_ge
    rcases hv.w_eq with rfl
    have hfp2_lt : Fits e.w (e.fpBits + 2) := hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self
    have h2t_lt : Fits e.w (2 * e.tMin) := hv.two_tMin_lt
    have hnb_eq : btreeNodeBits e = e.nodeMetaBits + btreeKeysBits e + btreeValsBits e := rfl
    have hmul : cur * btreeNodeBits e + btreeNodeBits e ≤ nSlice * btreeNodeBits e := by
      stride_omega
    have h2_lt : 2 < 2 ^ e.w :=
      (by decide : 2 < 2 ^ 36).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.w_ge)
    try rw [clientResult_readBitsAtGenProg] at *
    try rw [clientResult_readBitsAtGenProg] at *
    try rw [clientState_readBitsAtGenProg] at *
    try rw [clientState_readBitsAtGenProg] at *
    try rw [clientState_readBitsAtGenProg] at *
    try rw [clientResult_swarRankScalarProg] at *
    dsimp only at *
    dsimp only [extractBTreeNode, metaCount, btreeNodeValsOff, btreeNodeKeysOff, btreeNodeOff,
      btreeSliceBits] at hbr hbd_w ⊢
    dsimp only [btreeKeysBits, btreeValsBits] at hnb_eq hvb_w ⊢
    rw [show 2 * (2 * e.tMin) = 4 * e.tMin from by omega] at h2k_w
    first
    | exact (by decide : (2 : ℕ) ≠ 0) | exact h2_lt
    | exact Nat.lt_of_le_of_lt (by omega : 1 ≤ _) h2_lt
    | exact Fits.of_le hfp2_lt (by omega)
    | exact Fits.of_le h2t_lt (by omega) | exact Fits.of_le hbd_w (by omega)
    | exact hq_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    | exact node_meta_bitAccess hv hcur_ns rfl | exact node_keys_bitAccess hv hcur_ns rfl
    | exact node_vals_bitAccess hv hcur_ns rfl
    | (obtain ⟨hbr1, hbr2, hbr3⟩ := hbr hc
       first
       | exact (by omega : 2 ≤ e.tMin) | exact h2k_w
       | exact hbr1 | exact hbr2 | exact hbr3 | exact hv.valLaneBits_lt
       | exact Fits.of_le (hvb_w.trans Nat.lt_two_pow_self)
           (Nat.mul_le_mul_right _ ((swarRank_le_cnt _ _ _ _ _).trans_lt hbr1).le))

/-- Iterative root-to-leaf descent loop (`((e, (cur₀, q)), fuel) ↦ (leafIdx, q)`). -/
def descendToLeafLoopProg : (BTreeSliceEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((e, st₀), fuel) => iterate descendToLeafStepGenProg e fuel st₀

/-- Loop safety precondition for `descendToLeafLoopProg` (`d = ((e, st₀), fuel)`). -/
def DescendToLeafLoopPre (w : ℕ) : (BTreeSliceEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, st₀), fuel), s =>
    iterationSafe descendToLeafStepGenProg DescendToLeafStepPre w e fuel st₀ s

/-- Uniform `Realizes .exact` certificate for `descendToLeafLoopProg`. -/
theorem realizes_descendToLeafLoop :
    Realizes .exact descendToLeafLoopProg encode encode DescendToLeafLoopPre (fun _ _ => 0) :=
  Realizes.iterate₀ encode encode realizes_descendToLeafStepGen fun ⟨e, cur, q⟩ s => by
    dsimp only [descendToLeafStepGenProg]
    rw [memoryCost_bind', clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg,
      memoryCost_readBitsAtGenProg]
    omega

private theorem descendToLeafStep_ft {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ} {T : BTreeTree} {isR : Bool} {lo hi : ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (halloc_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hq_lo : lo ≤ q) (hq_hi : q ≤ hi) (hhi : hi < 2 ^ e.fpBits)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes lo hi mapFn T) :
    let sl := extractBTreeSlice e nSlice s.mem
    DescendToLeafStepPre w (e, (T.rootIdx, q)) s ∧
    Memory.FramedTriple w s (descendToLeafStepGenProg (e, (T.rootIdx, q))) 6 ∅ fun res t =>
      t = s ∧
      res.2 = q ∧
      (∀ f, descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes (f + 1) T.rootIdx q =
        descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes f res.1 q) ∧
      ∃ (isR' : Bool) (lo' hi' : ℕ) (T' : BTreeTree),
        res.1 = T'.rootIdx ∧ lo' ≤ q ∧ q ≤ hi' ∧ hi' < 2 ^ e.fpBits ∧
        ValidSubtree isR' e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes lo' hi' mapFn T' := by
  intro sl
  have hcur_ns : T.rootIdx < nSlice :=
    (hT.leafCount_le_card_nodeSet.1 T.rootIdx T.rootIdx_mem_nodeSet).trans_le halloc_le
  have hnd_eq : sl.nodes T.rootIdx = extractBTreeNode e s.mem T.rootIdx := ite_eq_left hcur_ns
  have ht3 := hv.tMin_ge
  rcases hv.w_eq with rfl
  have hrd (off wid : ℕ) (ho : off < totalBits) := readBitsAtGenProg_framedTriple rfl
    hv.w_pos ho hv.frontier_le (a := ⟨e.streamBase, off, wid, e.w⟩)
  cases T with
  | leaf idx cnt =>
    have hmod1 : (extractBTreeNode e s.mem idx).metaWord % 2 = 1 :=
      (hnd_eq ▸ hT.2.1) ▸ (by omega : (1 + 2 * cnt) % 2 = 1)
    refine ⟨⟨totalBits, nSlice, hv, hcur_ns, hq_hi.trans_lt hhi, fun hne => absurd hmod1 hne⟩, ?_⟩
    unfold descendToLeafStepGenProg
    refine (hrd (btreeNodeOff e idx) e.nodeMetaBits (nodeOff_lt hv hcur_ns)).seq
      (c₂ := 4) Set.Subset.rfl ?_
    rw [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg]
    split_ifs with hif
    · framed_triple
      exact ⟨rfl, rfl, fun f => by cases f <;> simp only [sl, BTreeTree.rootIdx,
        descendToLeaf, hT.2.1, metaIsLeaf_mkNodeMeta, ↓reduceIte],
        isR, lo, hi, .leaf idx cnt, rfl, hq_lo, hq_hi, hhi, hT⟩
    · exact absurd hmod1 hif
  | branch idx cnt cs =>
    dsimp only [sl, BTreeTree.rootIdx] at hnd_eq
    have ⟨_, hmeta, _, _, hkw_lt, _, _, hhi_last, hmono, _, _, _, hcs⟩ := hT
    have hmod0 : (extractBTreeNode e s.mem idx).metaWord % 2 ≠ 1 := by
      simp only [hnd_eq ▸ hmeta, mkNodeMeta, Bool.false_eq_true, ↓reduceIte]
      omega
    obtain ⟨hr_le, hclo_q, hq_chi, _⟩ :=
      branch_child_routing (by omega) hv.two_tMin_lt_pow hT hhi hq_lo hq_hi
    let r_fin : Fin (cnt + 1) := ⟨swarRank e.fpBits (2 * e.tMin) cnt q
      ((extractBTreeSlice e nSlice s.mem).nodes idx).keysWord, Nat.lt_succ_of_le hr_le⟩
    refine ⟨⟨totalBits, nSlice, hv, hcur_ns, hq_hi.trans_lt hhi, fun _ => ?_⟩, ?_⟩
    · dsimp only [sl, BTreeTree.rootIdx]
      rw [← hnd_eq, hmeta, metaCount_mkNodeMeta]
      exact ⟨by omega, hkw_lt, fun j hj => (eq_or_lt_of_le (by omega : j ≤ cnt - 1)).elim
        (· ▸ hhi_last.trans hhi)
        fun h => ((hmono j (cnt - 1) h (by omega)).trans hhi_last).trans hhi⟩
    have hrd1 := hrd (btreeNodeKeysOff e idx) (btreeKeysBits e) (nodeKeysOff_lt hv hcur_ns)
    have hrd2 := hrd (btreeNodeValsOff e idx) (btreeValsBits e) (nodeValsOff_lt hv hcur_ns)
    unfold descendToLeafStepGenProg
    refine (hrd (btreeNodeOff e idx) e.nodeMetaBits (nodeOff_lt hv hcur_ns)).seq
      (c₂ := 4) Set.Subset.rfl ?_
    rw [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg]
    split_ifs with hif
    · exact absurd hif hmod0
    · simp only [BTreeTree.rootIdx, swarRankScalarProg_eq_pure, laneGetGenProg_eq_pure, pure_bind]
      framed_triple
      dsimp only
      have hrt_eq := (hcs r_fin).1
      rw [hnd_eq, show (r_fin : ℕ) = swarRank e.fpBits (2 * e.tMin) cnt q _ from rfl, hnd_eq,
        ← (congrArg metaCount (hnd_eq ▸ hmeta)).trans (metaCount_mkNodeMeta false cnt)] at hrt_eq
      refine ⟨rfl, rfl, fun f => by
          simp only [sl, descendToLeaf, hmeta, metaIsLeaf_mkNodeMeta,
            metaCount_mkNodeMeta, Bool.false_eq_true, ↓reduceIte]
          exact congrArg (fun u => descendToLeaf _ _ _ _ f u q) ((hcs r_fin).1.trans hrt_eq.symm),
        false, childLo (e.fpBits + 2) lo (sl.nodes idx).keysWord r_fin.val,
        childHi (e.fpBits + 2) hi cnt (sl.nodes idx).keysWord r_fin.val, cs r_fin, hrt_eq,
        hclo_q, hq_chi, (childHi_le hhi_last.le hmono).trans_lt hhi, (hcs r_fin).2⟩

/-- `Memory.FramedTriple` specification for `descendToLeafLoopProg`. -/
theorem descendToLeafLoopProg_framedTriple {w totalBits nSlice fuel q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ} {T₀ : BTreeTree}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (halloc_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hq_lt : q < 2 ^ e.fpBits)
    (hT : ValidSubtree true e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes 0 (2 ^ e.fpBits - 1) mapFn T₀) :
    let sl := extractBTreeSlice e nSlice s.mem
    let prog := descendToLeafLoopProg ((e, (T₀.rootIdx, q)), fuel)
    DescendToLeafLoopPre w ((e, (T₀.rootIdx, q)), fuel) s ∧
    Memory.FramedTriple w s prog (6 * fuel) ∅ fun res t =>
      t = s ∧
      res = (descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes fuel T₀.rootIdx q, q) := by
  intro sl prog
  dsimp only [prog, descendToLeafLoopProg]
  have hhi : 2 ^ e.fpBits - 1 < 2 ^ e.fpBits := Nat.sub_one_lt (Nat.two_pow_pos _).ne'
  refine Memory.FramedTriple.iterate
    (fun k st t =>
      t = s ∧ st.2 = q ∧
      (∀ f, descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes (k + f) T₀.rootIdx q =
        descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes f st.1 q) ∧
      ∃ (isR : Bool) (lo hi : ℕ) (T : BTreeTree),
        st.1 = T.rootIdx ∧ lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ e.fpBits ∧
        ValidSubtree isR e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes lo hi mapFn T)
    ⟨rfl, rfl, fun f => by rw [Nat.zero_add], true, 0, 2 ^ e.fpBits - 1, T₀, rfl,
      Nat.zero_le q, Nat.le_sub_one_of_lt hq_lt, hhi, hT⟩
    (fun k _ ⟨cur, q'⟩ t ⟨ht_eq, hq_eq, hdesc, isR, lo, hi, T, hcur_rt, hq_lo, hq_hi, hhi_t, hv_T⟩
        _ => by
      subst ht_eq hq_eq hcur_rt
      obtain ⟨hpre, hft⟩ := descendToLeafStep_ft hv halloc_le hq_lo hq_hi hhi_t hv_T
      refine ⟨hpre, hft.mono le_rfl fun res t' ⟨ht', hq', hd', hT'⟩ =>
        ⟨ht', hq', fun f => ?_, hT'⟩⟩
      rw [Nat.add_assoc, Nat.add_comm 1 f, hdesc (f + 1), hd' f])
    fun res t ⟨ht_eq, hq_eq, hdesc, _⟩ _ => by
      have hd0 := hdesc 0
      rw [Nat.add_zero, descendToLeaf] at hd0
      exact ⟨ht_eq, Prod.ext hd0.symm hq_eq⟩

/-! ## Section 4: `O(1)` lookup, lazy deletion, and value update (`btreeLocateHitGenProg`) -/

private structure BTreeLocateHit where
  hitFlag : ℕ
  leafIdx : ℕ
  rank : ℕ
  node : BTreeNode
  deriving DecidableEq

private word_enc_structure encBTreeLocateHit : BTreeLocateHit where
  hitFlag : wordWords, leafIdx : wordWords, rank : wordWords, node : encBTreeNode

private instance : WordEncoding BTreeLocateHit := ⟨6, encBTreeLocateHit⟩

private def btreeLocateHitGenProg : BTreeSliceEnv × ℕ → Memory.Prog BTreeLocateHit
  | (e, q) => do
    let alloc ← readBitsAtGenProg ⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩
    let z0 ← pure 0
    if alloc = z0 then
      pure ⟨0, 0, 0, ⟨0, 0, 0⟩⟩
    else do
      let root ← readBitsAtGenProg
        ⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩
      let desc ← descendToLeafLoopProg ((e, (root, q)), hMaxBTree)
      let nd ← readBTreeNodeGenProg (e, desc.1)
      let cnt ← pure (nd.metaWord / 2)
      let r ← swarRankScalarProg ((e.fpBits, e.tMin), ((cnt, q), nd.keysWord))
      if r < cnt then do
        let kAtR ← laneGetGenProg ((e.fpBits + 2, nd.keysWord), r)
        if kAtR = q then
          pure ⟨1, desc.1, r, nd⟩
        else
          pure ⟨0, desc.1, r, nd⟩
      else
        pure ⟨0, desc.1, r, nd⟩

/-- Shared precondition for `btreeLookupGenProg` and `btreeDeleteGenProg` (`d = (e, q)`). -/
@[expose] def BTreeQueryPre (w : ℕ) : BTreeSliceEnv × ℕ → Memory.State → Prop
  | (e, q), s =>
    ∃ totalBits nSlice mapFn,
      BTreeEnvValid w totalBits nSlice e s ∧
      BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn ∧
      q < 2 ^ e.fpBits

/-- Precondition for `btreeUpdateGenProg` (`d = (e, (q, newVal))`). -/
@[expose] def BTreeUpdatePre (w : ℕ) : BTreeSliceEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (q, newVal)), s =>
    ∃ totalBits nSlice mapFn,
      BTreeEnvValid w totalBits nSlice e s ∧
      BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn ∧
      q < 2 ^ e.fpBits ∧
      newVal < 2 ^ e.valLaneBits

private theorem btreeLocateHit_nonempty_extract {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (halloc_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hpos : 1 ≤ (extractBTreeSlice e nSlice s.mem).alloc)
    (hrt : T.rootIdx = (extractBTreeSlice e nSlice s.mem).root) (hht : T.height < hMaxBTree)
    (hq_lt : q < 2 ^ e.fpBits)
    (hT : ValidSubtree true e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes 0 (2 ^ e.fpBits - 1) mapFn T) :
    let sl := extractBTreeSlice e nSlice s.mem
    let leafIdx := descendToLeaf e.fpBits e.valLaneBits e.tMin sl.nodes hMaxBTree sl.root q
    let nd := extractBTreeNode e s.mem leafIdx
    let cnt := metaCount nd.metaWord
    let r := swarRank e.fpBits (2 * e.tMin) cnt q nd.keysWord
    leafIdx < sl.alloc ∧ leafIdx < nSlice ∧ nd = sl.nodes leafIdx ∧
    nd.metaWord = mkNodeMeta true cnt ∧ cnt ≤ 2 * e.tMin - 1 ∧
    nd.metaWord < 2 ^ e.nodeMetaBits ∧
    nd.keysWord < 2 ^ (cnt * (e.fpBits + 2)) ∧ nd.keysWord < 2 ^ btreeKeysBits e ∧
    nd.valsWord < 2 ^ (cnt * e.valLaneBits) ∧ nd.valsWord < 2 ^ btreeValsBits e ∧
    (∀ j < cnt, laneGet (e.fpBits + 2) nd.keysWord j < 2 ^ e.fpBits) ∧
    (r < cnt ∧ laneGet (e.fpBits + 2) nd.keysWord r = q →
      mapFn q = some (laneGet e.valLaneBits nd.valsWord r)) ∧
    (¬(r < cnt ∧ laneGet (e.fpBits + 2) nd.keysWord r = q) → mapFn q = none) := by
  intro sl leafIdx nd cnt r
  have ht3 := hv.tMin_ge
  have h4t_nm := hv.four_tMin_le_pow
  have h2t_fp := hv.two_tMin_lt_pow
  have hhi : 2 ^ e.fpBits - 1 < 2 ^ e.fpBits := Nat.sub_one_lt (Nat.two_pow_pos _).ne'
  obtain ⟨cntL, loL, hiL, hhiL_le, hv_leaf⟩ :=
    descendToLeaf_leaf (by omega) h2t_fp hT hhi (Nat.zero_le q) (Nat.le_sub_one_of_lt hq_lt) hht.le
  rw [hrt] at hv_leaf
  have hl_alloc : leafIdx < sl.alloc := hv_leaf.1
  have hl_ns : leafIdx < nSlice := hl_alloc.trans_le halloc_le
  have hnd_eq : nd = sl.nodes leafIdx := by
    dsimp only [sl, extractBTreeSlice]
    rw [ite_eq_left hl_ns]
  obtain ⟨hb1, hb2, hb3⟩ :=
    hv_leaf.node_bits_lt (by omega) h4t_nm _ (BTreeTree.rootIdx_mem_nodeSet _)
  dsimp only [BTreeTree.rootIdx] at hb1 hb2 hb3
  have hlk := btreeLookup_eq_of_subtree (by omega) h2t_fp hpos hrt hT hht.le hq_lt
  obtain ⟨-, hmeta, hcnt_le, hkw, hvw, hbounds, _, _⟩ := hv_leaf
  rw [← hnd_eq] at hmeta hbounds hb1 hb2 hb3 hkw hvw
  have hcnt_eq : cnt = cntL := by
    dsimp only [cnt]
    rw [hmeta, metaCount_mkNodeMeta]
  refine ⟨hl_alloc, hl_ns, hnd_eq, hcnt_eq.symm ▸ hmeta, hcnt_eq.symm ▸ hcnt_le,
    hb1, hcnt_eq.symm ▸ hkw, hb2, hcnt_eq.symm ▸ hvw, hb3,
    fun j hj => ((hbounds j (hcnt_eq ▸ hj)).2.trans hhiL_le).trans_lt hhi,
    fun hhit => ?_, fun hmiss => ?_⟩
  · dsimp only [sl, leafIdx] at hnd_eq hhit
    simp only [btreeLookup, Nat.ne_of_gt hpos, ← hnd_eq, cnt, r, hhit.1, hhit.2,
      decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hlk
    exact hlk.symm
  · dsimp only [sl, leafIdx] at hnd_eq hmiss
    simp only [btreeLookup, Nat.ne_of_gt hpos, ↓reduceIte, ← hnd_eq] at hlk
    rw [ite_eq_right (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact hmiss)] at hlk
    exact hlk.symm

private theorem btreeLocateHit_ft {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits) :
    let sl := extractBTreeSlice e nSlice s.mem
    Memory.FramedTriple w s (btreeLocateHitGenProg (e, q)) 262 ∅ fun loc t =>
      t = s ∧
      ((loc.hitFlag = 0 ∧ mapFn q = none ∧
          btreeDelete e.fpBits e.valLaneBits e.tMin sl q = sl ∧
          ∀ newVal, btreeUpdate e.fpBits e.valLaneBits e.tMin sl q newVal = sl) ∨
        (loc.hitFlag = 1 ∧
          loc.leafIdx < sl.alloc ∧
          loc.leafIdx < nSlice ∧
          loc.node = sl.nodes loc.leafIdx ∧
          loc.rank < metaCount loc.node.metaWord ∧
          metaCount loc.node.metaWord ≤ 2 * e.tMin - 1 ∧
          loc.node.metaWord < 2 ^ e.nodeMetaBits ∧
          loc.node.keysWord < 2 ^ (metaCount loc.node.metaWord * (e.fpBits + 2)) ∧
          loc.node.valsWord < 2 ^ (metaCount loc.node.metaWord * e.valLaneBits) ∧
          mapFn q = some (laneGet e.valLaneBits loc.node.valsWord loc.rank) ∧
          btreeDelete e.fpBits e.valLaneBits e.tMin sl q =
            { sl with
              nodes := Function.update sl.nodes loc.leafIdx
                ⟨mkNodeMeta true (metaCount loc.node.metaWord - 1),
                  wordDeleteAt (e.fpBits + 2) loc.rank loc.node.keysWord,
                  wordDeleteAt e.valLaneBits loc.rank loc.node.valsWord⟩ } ∧
          ∀ newVal, btreeUpdate e.fpBits e.valLaneBits e.tMin sl q newVal =
            { sl with
              nodes := Function.update sl.nodes loc.leafIdx
                ⟨loc.node.metaWord, loc.node.keysWord,
                  wordUpdateAt e.valLaneBits loc.rank newVal loc.node.valsWord⟩ })) := by
  intro sl
  have hhd := slice_header_lt_totalBits hv
  rcases hv.w_eq with rfl
  have hrd (off : ℕ) (ho : off < totalBits) := readBitsAtGenProg_framedTriple (s := s)
    (totalBits := totalBits) (a := ⟨e.streamBase, off, e.valLaneBits, e.w⟩) rfl hv.w_pos ho
    hv.frontier_le
  obtain ⟨halloc_le, ⟨ha0, rfl⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
  · unfold btreeLocateHitGenProg
    refine ((hrd e.sliceBitOff (by omega)).seq (c₂ := 0) Set.Subset.rfl ?_).mono
      (by omega) fun _ _ h => h
    rw [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg, pure_bind]
    split_ifs with hif
    · framed_triple
      exact ⟨rfl, Or.inl ⟨rfl, rfl, by simp only [btreeDelete, sl, ha0, ↓reduceIte],
        fun _ => by simp only [btreeUpdate, sl, ha0, ↓reduceIte]⟩⟩
    · exact absurd ha0 hif
  · have hha : sl.alloc ≠ 0 := Nat.ne_of_gt ha_pos
    have ⟨_, hloop⟩ := descendToLeafLoopProg_framedTriple (fuel := hMaxBTree) hv halloc_le hq_lt hT
    obtain ⟨hl_alloc, hl_ns, hnd_eq, _, hcnt_le, hm_lt, hkw_cnt, _, hvw_cnt, _, _,
      hmap_hit, hmap_miss⟩ := btreeLocateHit_nonempty_extract hv halloc_le ha_pos hrt hht hq_lt hT
    have hrd_nd := readBTreeNodeGenProg_framedTriple hv hl_ns
    rw [hrt, hMaxBTree_eq] at hloop
    unfold btreeLocateHitGenProg
    refine (hrd e.sliceBitOff (by omega)).seq (c₂ := 260) Set.Subset.rfl ?_
    rw [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg, pure_bind]
    split_ifs with hif
    · exact absurd hif hha
    · refine (hrd (e.sliceBitOff + e.valLaneBits) (by omega)).seq (c₂ := 258) Set.Subset.rfl ?_
      rw [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg]
      dsimp only
      rw [hMaxBTree_eq] at *
      refine hloop.seq (c₂ := 6) Set.Subset.rfl ?_
      obtain ⟨_, -, _, hdl_st, hdl_res⟩ := framedTriple_iff_realization.mp hloop
      obtain ⟨_, -, _, hnd_res, hnd_st⟩ := framedTriple_iff_realization.mp hrd_nd
      rw [hdl_st, hdl_res]
      refine hrd_nd.seq (c₂ := 0) Set.Subset.rfl ?_
      rw [hnd_st, hnd_res, pure_bind, swarRankScalarProg_eq_pure, pure_bind]
      split_ifs with hrc
      · rw [laneGetGenProg_eq_pure, pure_bind]
        split_ifs with hkq
        · framed_triple
          exact ⟨rfl, Or.inr ⟨rfl, hl_alloc, hl_ns, hnd_eq, hrc, hcnt_le, hm_lt, hkw_cnt, hvw_cnt,
            hmap_hit ⟨hrc, hkq⟩,
            by simp only [btreeDelete, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq, metaCount,
              decide_eq_true hrc, Bool.true_and, beq_iff_eq, hkq],
            fun _ => by simp only [btreeUpdate, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq,
              metaCount, decide_eq_true hrc, Bool.true_and, beq_iff_eq, hkq]⟩⟩
        · framed_triple
          exact ⟨rfl, Or.inl ⟨rfl, hmap_miss fun h => hkq h.2,
            by simp only [btreeDelete, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq, metaCount,
              Bool.and_eq_true, beq_iff_eq, hkq, and_false],
            fun _ => by simp only [btreeUpdate, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq,
              metaCount, Bool.and_eq_true, beq_iff_eq, hkq, and_false]⟩⟩
      · framed_triple
        exact ⟨rfl, Or.inl ⟨rfl, hmap_miss fun h => hrc h.1,
          by simp only [btreeDelete, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq, metaCount,
            decide_eq_false hrc, Bool.false_and, Bool.false_eq_true],
          fun _ => by simp only [btreeUpdate, sl, hMaxBTree_eq, hha, ↓reduceIte, ← hnd_eq,
            metaCount, decide_eq_false hrc, Bool.false_and, Bool.false_eq_true]⟩⟩

private theorem realizes_btreeLocateHitGen :
    Realizes .exact btreeLocateHitGenProg encode encode BTreeQueryPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_descendToLeafLoop, realizes_readBTreeNodeGen,
    realizesBounded_swarRankScalar.toRealizes, realizesBounded_laneGetGen.toRealizes]
  all_goals
    rcases d with ⟨e, q⟩
    obtain ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩ := h
    have h2k_w := hv.two_keysBits_le
    have hhd := slice_header_lt_totalBits hv
    have hbd_w := hv.sliceEnd_lt_pow
    have ht3 := hv.tMin_ge
    rcases hv.w_eq with rfl
    have hw_lt : e.w < 2 ^ e.w := Nat.lt_two_pow_self
    dsimp only [btreeSliceBits] at hbd_w
    try dsimp only
    have ho0 : e.sliceBitOff < totalBits := by omega
    have ho1 : e.sliceBitOff + e.valLaneBits < totalBits := by omega
    simp only [clientResult_readBitsAtGenProg] at *
    repeat rw [clientState_readBitsAtGenProg]
    try rw [clientState_readBitsAtGenProg] at *
    try first
      | exact (by decide : (2 : ℕ) ≠ 0) | exact Fits.of_le hbd_w (by omega)
      | exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le, ho0, hv.frontier_le⟩
      | exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le, ho1, hv.frontier_le⟩
      | exact Fits.of_le hv.hMaxBTree_lt (by omega)
      | exact hq_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
  all_goals
    obtain ⟨halloc_le, ⟨ha0, _⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
    · exact absurd ha0 (by assumption)
    · obtain ⟨_, hl_ns, hnd_eq, _, hcnt_le, _, hkw_cnt, _, _, _, hlanes, _, _⟩ :=
        btreeLocateHit_nonempty_extract hv halloc_le ha_pos hrt hht hq_lt hT
      obtain ⟨hsafe, hloop⟩ := descendToLeafLoopProg_framedTriple (fuel := hMaxBTree)
        hv halloc_le hq_lt hT
      obtain ⟨_, -, _, hdl_st, hdl_res⟩ := framedTriple_iff_realization.mp hloop
      obtain ⟨_, -, _, hnd_res, hnd_st⟩ :=
        framedTriple_iff_realization.mp (readBTreeNodeGenProg_framedTriple hv hl_ns)
      rw [hrt] at hdl_st hdl_res
      try rw [show readBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w s.mem =
        (extractBTreeSlice e nSlice s.mem).root from rfl] at *
      simp only [hdl_st, hdl_res, hnd_st, hnd_res, hnd_eq] at *
      try rw [clientResult_swarRankScalarProg] at *
      have hkb_w := hv.keysBits_le
      have hfp2_lt : Fits e.w (e.fpBits + 2) := hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self
      dsimp only [metaCount, btreeKeysBits] at hcnt_le hkw_cnt hlanes hkb_w
      rw [show 2 * (2 * e.tMin) = 4 * e.tMin from by omega] at h2k_w
      first
      | exact hrt ▸ hsafe | exact ⟨totalBits, nSlice, hv, hl_ns⟩
      | exact (by omega : 2 ≤ e.tMin) | exact h2k_w
      | exact hkw_cnt | exact hlanes
      | exact Fits.of_le hfp2_lt (by omega)
      | (have hmul : 2 * (e.fpBits + 2) ≤ 4 * e.tMin * (e.fpBits + 2) := by stride_omega
         omega)
      | (refine Fits.of_le (hkb_w.trans_lt hw_lt) (Nat.mul_le_mul_right _ ?_)
         exact (swarRank_le_cnt _ _ _ _ _).trans (hcnt_le.trans (Nat.sub_le _ _)))

/-- Parameter-free `O(1)` worst-case lookup program (`(1, val)` on hit, `(0, 0)` on miss). -/
def btreeLookupGenProg : BTreeSliceEnv × ℕ → Memory.Prog (ℕ × ℕ)
  | (e, q) => do
    let loc ← btreeLocateHitGenProg (e, q)
    if loc.hitFlag = 0 then
      pure (0, 0)
    else do
      let val ← laneGetGenProg ((e.valLaneBits, loc.node.valsWord), loc.rank)
      pure (1, val)

/-- Read-only `Memory.FramedTriple` specification of `btreeLookupGenProg` matching `mapFn q`. -/
theorem btreeLookupGenProg_framedTriple {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits) :
    Memory.FramedTriple w s (btreeLookupGenProg (e, q)) 262 ∅ fun res t =>
      t = s ∧ res = match mapFn q with | some v => (1, v) | none => (0, 0) := by
  obtain ⟨loc, t', hloc_res, hloc_st, hloc_eq, _, hloc_post⟩ :=
    (btreeLocateHit_ft hv hrep hq_lt).exists_eq
  unfold btreeLookupGenProg
  refine (hloc_eq.seq (c₂ := 0) Set.Subset.rfl ?_).mono (by omega) fun _ _ h => h
  rw [hloc_res, hloc_st]
  rcases hloc_post with ⟨rfl, ⟨h0, hmap0, _, _⟩ | ⟨h1, _, _, _, _, _, _, _, _, hmap1, _, _⟩⟩
  · rw [ite_eq_left h0, hmap0]
    framed_triple
  · rw [ite_eq_right (by
        rw [h1]
        exact Nat.one_ne_zero), laneGetGenProg_eq_pure, pure_bind, hmap1]
    framed_triple

/-- Uniform `Realizes .exact` certificate for `btreeLookupGenProg`. -/
theorem realizes_btreeLookupGen :
    Realizes .exact btreeLookupGenProg encode encode BTreeQueryPre (fun _ _ => 0) := by
  have hlh := realizes_btreeLocateHitGen
  have hlg := realizesBounded_laneGetGen.toRealizes
  realize
  all_goals
    clear hwords
    rcases d with ⟨e, q⟩
    obtain ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩ := h
    have hvb_w := hv.valsBits_lt
    have hvl_lt := hv.valLaneBits_lt
    have ht3 := hv.tMin_ge
    rcases hv.w_eq with rfl
    have h2_lt : 2 < 2 ^ e.w :=
      (by decide : 2 < 2 ^ 36).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.w_ge)
    obtain ⟨loc, t', hloc_res, hloc_st, -, _, hloc_post⟩ :=
      (btreeLocateHit_ft hv hrep hq_lt).exists_eq
    dsimp only at *
    simp only [hloc_res] at *
    rcases hloc_post with ⟨rfl, ⟨h0, _⟩ | ⟨_, _, _, _, hrc, hcnt_le, _, _, _, _, _, _⟩⟩
    · first
      | exact ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩
      | exact Fits.of_le h2_lt (by omega)
      | exact absurd h0 (by assumption)
    · have hrk_le : loc.rank * e.valLaneBits ≤ 2 * e.tMin * e.valLaneBits := by
        dsimp only [metaCount] at hrc hcnt_le
        exact Nat.mul_le_mul_right _ (by omega)
      first
      | exact ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩
      | exact Fits.of_le h2_lt (by omega)
      | exact hvl_lt
      | exact Fits.of_le (hvb_w.trans Nat.lt_two_pow_self) hrk_le

/-- Parameter-free `O(1)` lazy leaf deletion program (`d = (e, q)`). -/
def btreeDeleteGenProg : BTreeSliceEnv × ℕ → Memory.Prog Unit
  | (e, q) => do
    let loc ← btreeLocateHitGenProg (e, q)
    if loc.hitFlag = 0 then
      pure ()
    else do
      let cnt ← pure (loc.node.metaWord / 2)
      let m' ← pure (1 + 2 * (cnt - 1))
      let k' ← wordDeleteAtGenProg ((e.fpBits + 2, loc.rank), loc.node.keysWord)
      let v' ← wordDeleteAtGenProg ((e.valLaneBits, loc.rank), loc.node.valsWord)
      writeBTreeNodeGenProg ((e, loc.leafIdx), ⟨m', k', v'⟩)

/-- `Memory.FramedTriple` specification of `btreeDeleteGenProg`, exposing the abstract `btreeDelete`
`extractBTreeSlice` equality, updating `mapFn` to `Function.update mapFn q none`, and
preserving `BTreeSliceRep` and disjoint bitstream bits. -/
theorem btreeDeleteGenProg_framedTriple {w totalBits nSlice q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits) :
    Memory.FramedTriple w s (btreeDeleteGenProg (e, q)) 274 (e.writeRegion totalBits) fun _ t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      extractBTreeSlice e nSlice t.mem =
        btreeDelete e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice s.mem) q ∧
      BTreeSliceRep e nSlice (extractBTreeSlice e nSlice t.mem) (Function.update mapFn q none) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have hvl1 := hv.valLaneBits_pos
  have ht3 := hv.tMin_ge
  have h4t_nm := hv.four_tMin_le_pow
  have h2t_fp := hv.two_tMin_lt_pow
  have hew := hv.w_eq
  obtain ⟨loc, t₀, hloc_res, hloc_st, hloc_eq, _, hloc_post⟩ :=
    (btreeLocateHit_ft hv hrep hq_lt).exists_eq
  unfold btreeDeleteGenProg
  rcases hloc_post with ⟨rfl, hmiss | hhit⟩
  · obtain ⟨h0, hmap0, hdel0, _⟩ := hmiss
    refine (hloc_eq.seq (c₂ := 0) (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
    rw [hloc_res, hloc_st, ite_eq_left h0]
    framed_triple
    have hupd0 : Function.update mapFn q none = mapFn :=
      funext fun x => dite (x = q) (fun hx => by
        subst hx
        rw [Function.update_self, hmap0]) fun hx => Function.update_of_ne hx none mapFn
    rw [hupd0]
    exact ⟨hwf, rfl, hdel0.symm, hrep, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨h1, hl_alloc, hl_ns, _, hrc, hcnt_le, _, hkw_cnt, hvw_cnt, _, hdel, _⟩ := hhit
    set cnt := metaCount loc.node.metaWord
    have hm'_lt : 1 + 2 * (cnt - 1) < 2 ^ e.nodeMetaBits := by omega
    have hk'_lt : wordDeleteAt (e.fpBits + 2) loc.rank loc.node.keysWord < 2 ^ btreeKeysBits e := by
      refine (wordDeleteAt_lt (m := cnt - 1) (Nat.le_sub_one_of_lt hrc)
        (by rwa [Nat.sub_add_cancel (by omega)])).trans_le (Nat.pow_le_pow_right Nat.two_pos ?_)
      dsimp only [btreeKeysBits]
      exact Nat.mul_le_mul_right _ (by omega)
    have hv'_lt : wordDeleteAt e.valLaneBits loc.rank loc.node.valsWord < 2 ^ btreeValsBits e := by
      refine (wordDeleteAt_lt (m := cnt - 1) (Nat.le_sub_one_of_lt hrc)
        (by rwa [Nat.sub_add_cancel (by omega)])).trans_le (Nat.pow_le_pow_right Nat.two_pos ?_)
      dsimp only [btreeValsBits]
      exact Nat.mul_le_mul_right _ (by omega)
    have hwr := writeBTreeNodeGenProg_framedTriple hv hwf hl_ns
      (nd := ⟨1 + 2 * (cnt - 1), wordDeleteAt (e.fpBits + 2) loc.rank loc.node.keysWord,
        wordDeleteAt e.valLaneBits loc.rank loc.node.valsWord⟩) hm'_lt hk'_lt hv'_lt
    refine (hloc_eq.seq (c₂ := 12) (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
    rw [hloc_res, hloc_st, ite_eq_right (by
      rw [h1]
      exact Nat.one_ne_zero)]
    simp only [wordDeleteAtGenProg, pure_bind, Nat.one_shiftLeft,
      show loc.node.metaWord / 2 = cnt from rfl]
    refine hwr.mono le_rfl fun _ t ⟨hwf', hfr', hslice, hdisj_nd, hmem'⟩ => ?_
    obtain ⟨halloc_le, ⟨ha0, _⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
    · omega
    · obtain ⟨ha_eq, T', hrt', hht', _, hT'⟩ :=
        btreeDelete_subtree_spec (by omega) h2t_fp ha_pos hrt hT hht.le hq_lt
      have hdel_eq : extractBTreeSlice e nSlice t.mem =
          btreeDelete e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice t₀.mem) q := by
        rw [hslice, show 1 + 2 * (cnt - 1) = mkNodeMeta true (cnt - 1) by
          simp only [mkNodeMeta, ↓reduceIte], ← hdel]
      rw [hdel_eq]
      exact ⟨hwf', hfr', rfl, ⟨ha_eq ▸ halloc_le, Or.inr ⟨ha_eq ▸ ha_pos, T', hrt', hht' ▸ hht,
        hT'⟩⟩, fun _ _ hd => hdisj_nd _ _ (disjoint_slice_imp_disjoint_node hl_ns hd), hmem'⟩

/-- Uniform `Realizes .exact` certificate for `btreeDeleteGenProg`. -/
theorem realizes_btreeDeleteGen :
    Realizes .exact btreeDeleteGenProg encode encode BTreeQueryPre (fun _ _ => 0) := by
  have hlh := realizes_btreeLocateHitGen
  have hwd := realizesBounded_wordDeleteAtGen.toRealizes
  have hwn := realizes_writeBTreeNodeGen
  realize
  all_goals
    clear hwords
    rcases d with ⟨e, q⟩
    obtain ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩ := h
    have hvl1 := hv.valLaneBits_pos
    have ht3 := hv.tMin_ge
    have hnm_w := hv.nodeMetaBits_le
    have h2k_w := hv.two_keysBits_le
    have h2v_w := hv.two_valsBits_lt
    rcases hv.w_eq with rfl
    have h2_lt : 2 < 2 ^ e.w :=
      (by decide : 2 < 2 ^ 36).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.w_ge)
    obtain ⟨loc, t', hloc_res, hloc_st, -, _, hloc_post⟩ :=
      (btreeLocateHit_ft hv hrep hq_lt).exists_eq
    dsimp only at *
    simp only [hloc_res] at *
    rcases hloc_post with
      ⟨rfl, ⟨h0, _⟩ | ⟨_, _, hl_ns, _, hrc, hcnt_le, hm_nd, hkw_cnt, hvw_cnt, _⟩⟩
    · first
      | exact ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩
      | exact Fits.of_le h2_lt (by omega)
      | exact absurd h0 (by assumption)
    · rw [hloc_st] at *
      dsimp only [metaCount] at hrc hcnt_le hkw_cnt hvw_cnt
      have hk_bd : (loc.node.metaWord / 2 - 1 + 1) * (e.fpBits + 2) < e.w := by
        rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt hrc)]
        stride_omega
      have hv_bd : (loc.node.metaWord / 2 - 1 + 1) * e.valLaneBits < e.w := by
        rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt hrc)]
        stride_omega
      have hfp2_lt : Fits e.w (e.fpBits + 2) := hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self
      first
      | exact (by decide : (2 : ℕ) ≠ 0)
      | exact Nat.zero_lt_of_lt hrc
      | exact ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩
      | exact Fits.of_le h2_lt (by omega)
      | exact Fits.of_le hfp2_lt (by omega)
      | exact (by
          have := hm_nd.trans_le (Nat.pow_le_pow_right Nat.two_pos hnm_w)
          omega : 1 + 2 * (loc.node.metaWord / 2 - 1) < 2 ^ e.w)
      | exact ⟨loc.node.metaWord / 2 - 1, by omega, by omega, hk_bd,
          Nat.sub_add_cancel (Nat.zero_lt_of_lt hrc) ▸ hkw_cnt⟩
      | exact ⟨loc.node.metaWord / 2 - 1, hvl1, by omega, hv_bd,
          Nat.sub_add_cancel (Nat.zero_lt_of_lt hrc) ▸ hvw_cnt⟩
      | exact ⟨totalBits, nSlice, hv, hl_ns⟩

/-- Parameter-free `O(1)` in-place leaf value update program (`d = (e, (q, newVal))`). -/
def btreeUpdateGenProg : BTreeSliceEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (q, newVal)) => do
    let loc ← btreeLocateHitGenProg (e, q)
    if loc.hitFlag = 0 then
      pure ()
    else do
      let v' ← wordUpdateAtGenProg (((e.valLaneBits, loc.rank), newVal), loc.node.valsWord)
      writeBTreeNodeGenProg ((e, loc.leafIdx), ⟨loc.node.metaWord, loc.node.keysWord, v'⟩)

/-- `Memory.FramedTriple` specification of `btreeUpdateGenProg`, exposing the abstract `btreeUpdate`
`extractBTreeSlice` equality and preserving `BTreeSliceRep` and disjoint bitstream bits under
in-place conditional update of `mapFn q` to `some newVal`. -/
theorem btreeUpdateGenProg_framedTriple {w totalBits nSlice q newVal : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hq_lt : q < 2 ^ e.fpBits) (hval : newVal < 2 ^ e.valLaneBits) :
    let mapFn' := if (mapFn q).isSome then Function.update mapFn q (some newVal) else mapFn
    Memory.FramedTriple w s (btreeUpdateGenProg (e, (q, newVal))) 274 (e.writeRegion totalBits)
      fun _ t =>
        Memory.WellFormed w t ∧
        t.frontier = s.frontier ∧
        extractBTreeSlice e nSlice t.mem =
          btreeUpdate e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice s.mem) q newVal ∧
        BTreeSliceRep e nSlice (extractBTreeSlice e nSlice t.mem) mapFn' ∧
        (∀ off width,
          (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have ht3 := hv.tMin_ge
  have h2t_fp := hv.two_tMin_lt_pow
  obtain ⟨loc, t₀, hloc_res, hloc_st, hloc_eq, _, hloc_post⟩ :=
    (btreeLocateHit_ft hv hrep hq_lt).exists_eq
  unfold btreeUpdateGenProg
  rcases hloc_post with ⟨rfl, hmiss | hhit⟩
  · obtain ⟨h0, hmap0, _, hupd0⟩ := hmiss
    refine (hloc_eq.seq (c₂ := 0) (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
    rw [hloc_res, hloc_st, ite_eq_left h0]
    framed_triple
    rw [hmap0]
    exact ⟨hwf, rfl, (hupd0 newVal).symm, hrep, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨h1, hl_alloc, hl_ns, hnd_eq, hrc, hcnt_le, hm_nd, hkw_cnt, hvw_cnt, hmap1, _, hupd⟩ :=
      hhit
    obtain ⟨halloc_le, ⟨ha0, _⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
    · omega
    · have hv'_lt : wordUpdateAt e.valLaneBits loc.rank newVal loc.node.valsWord <
          2 ^ btreeValsBits e := by
        refine (wordUpdateAt_lt hrc hval hvw_cnt).trans_le (Nat.pow_le_pow_right Nat.two_pos ?_)
        dsimp only [btreeValsBits]
        exact Nat.mul_le_mul_right _ (by omega)
      have hk_nd : loc.node.keysWord < 2 ^ btreeKeysBits e := by
        dsimp only [btreeKeysBits]
        exact hkw_cnt.trans_le (Nat.pow_le_pow_right Nat.two_pos
          (Nat.mul_le_mul_right _ (by omega)))
      have hwr := writeBTreeNodeGenProg_framedTriple hv hwf hl_ns
        (nd := ⟨loc.node.metaWord, loc.node.keysWord,
          wordUpdateAt e.valLaneBits loc.rank newVal loc.node.valsWord⟩) hm_nd hk_nd hv'_lt
      refine (hloc_eq.seq (c₂ := 12) (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
      rw [hloc_res, hloc_st, ite_eq_right (by
        rw [h1]
        exact Nat.one_ne_zero), wordUpdateAtGenProg_eq_pure, pure_bind]
      refine hwr.mono le_rfl fun _ t ⟨hwf', hfr', hslice, hdisj_nd, hmem'⟩ => ?_
      obtain ⟨ha_eq, T', hrt', hht', _, hT'⟩ :=
        btreeUpdate_subtree_spec (by omega) h2t_fp ha_pos hrt hT hht.le hq_lt hval
      have hupd_eq : extractBTreeSlice e nSlice t.mem =
          btreeUpdate e.fpBits e.valLaneBits e.tMin
            (extractBTreeSlice e nSlice t₀.mem) q newVal :=
        hslice.trans (hupd newVal).symm
      rw [hupd_eq]
      exact ⟨hwf', hfr', rfl, ⟨ha_eq ▸ halloc_le, Or.inr ⟨ha_eq ▸ ha_pos, T', hrt', hht' ▸ hht,
        hT'⟩⟩, fun _ _ hd => hdisj_nd _ _ (disjoint_slice_imp_disjoint_node hl_ns hd), hmem'⟩

/-- Uniform `Realizes .exact` certificate for `btreeUpdateGenProg`. -/
theorem realizes_btreeUpdateGen :
    Realizes .exact btreeUpdateGenProg encode encode BTreeUpdatePre (fun _ _ => 0) := by
  have hlh := realizes_btreeLocateHitGen
  have hwu := realizesBounded_wordUpdateAtGen.toRealizes
  have hwn := realizes_writeBTreeNodeGen
  realize
  all_goals
    clear hwords
    rcases d with ⟨e, q, newVal⟩
    obtain ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt, hval⟩ := h
    have hvl1 := hv.valLaneBits_pos
    have h2v_w := hv.two_valsBits_lt
    rcases hv.w_eq with rfl
    obtain ⟨loc, t', hloc_res, hloc_st, -, _, hloc_post⟩ :=
      (btreeLocateHit_ft hv hrep hq_lt).exists_eq
    dsimp only at *
    simp only [hloc_res] at *
    rcases hloc_post with
      ⟨rfl, ⟨h0, _⟩ | ⟨_, _, hl_ns, _, hrc, hcnt_le, _, _, hvw_cnt, _⟩⟩
    · first
      | exact ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩
      | exact absurd h0 (by assumption)
    · rw [hloc_st] at *
      first
      | exact ⟨totalBits, nSlice, mapFn, hv, hrep, hq_lt⟩
      | exact ⟨metaCount _, hvl1, hrc, by stride_omega, hval, hvw_cnt⟩
      | exact ⟨totalBits, nSlice, hv, hl_ns⟩

private example :
    ∃ (e : BTreeSliceEnv) (s : Memory.State),
      BTreeResetPre 128 e s ∧
      ∃ s',
        Memory.FramedTriple 128 s (btreeResetGenProg e) 8 (e.writeRegion 1500)
          (fun _ t => t = s') ∧
        BTreeQueryPre 128 (e, 3) s' ∧
        Memory.FramedTriple 128 s' (btreeLookupGenProg (e, 3)) 262 ∅
          (fun r t => r = (0, 0) ∧ t = s') := by
  let e : BTreeSliceEnv := ⟨128, 0, 0, 4, 6, 4, 3⟩
  let s : Memory.State := { mem := fun _ => 0, frontier := 30 }
  have hv : BTreeEnvValid 128 1500 4 e s :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  have hwf : Memory.WellFormed 128 s := ⟨by decide, fun _ => Nat.two_pow_pos 128⟩
  obtain ⟨_, t', _, hst, hft, _, hpost⟩ := (btreeResetGenProg_framedTriple hv hwf).exists_eq
  obtain ⟨_, hfr', _, _, hrep', _, _⟩ := hpost
  have hv' : BTreeEnvValid 128 1500 4 e t' := hv.of_frontier hfr'.symm.le
  refine ⟨e, s, ⟨1500, 4, hv⟩, t', hft.mono le_rfl fun _ _ h => h.2,
    ⟨1500, 4, fun _ => none, hv', hrep', by decide⟩,
    (btreeLookupGenProg_framedTriple (q := 3) hv' hrep' (by decide)).mono
      le_rfl fun _ _ h => ⟨h.2, h.1⟩⟩

private abbrev witnessEnv : BTreeSliceEnv := ⟨128, 0, 0, 4, 6, 4, 3⟩

private theorem btree_nonempty_witness :
    ∃ s : Memory.State,
      BTreeEnvValid 128 1500 4 witnessEnv s ∧ Memory.WellFormed 128 s ∧
      BTreeSliceRep witnessEnv 4 (extractBTreeSlice witnessEnv 4 s.mem)
        (fun q => if q = 3 then some 5 else none) := by
  let s0 : Memory.State :=
    { mem := writeBitsAt 0 6 6 128 (writeBitsAt 0 0 6 128 (fun _ => 0) 1) 0, frontier := 30 }
  let s1 : Memory.State :=
    { mem := writeBTreeNodeMem witnessEnv s0.mem 0 ⟨3, 3, 5⟩, frontier := 30 }
  have hwfE : Memory.WellFormed 128 ({ mem := fun _ => 0, frontier := 30 } : Memory.State) :=
    ⟨by decide, fun _ => Nat.two_pow_pos 128⟩
  have hwf0 : Memory.WellFormed 128 s0 :=
    (hwfE.writeBitsAt (base := 0) (bitPos := 0) (by decide : 6 ≤ 128) 1).writeBitsAt
      (base := 0) (bitPos := 6) (by decide : 6 ≤ 128) 0
  have hwf1 : Memory.WellFormed 128 s1 :=
    ((hwf0.writeBitsAt (base := 0) (bitPos := btreeNodeOff witnessEnv 0)
        (by decide : 4 ≤ 128) 3).writeBitsAt
      (base := 0) (bitPos := btreeNodeKeysOff witnessEnv 0)
      (by decide : 36 ≤ 128) 3).writeBitsAt
      (base := 0) (bitPos := btreeNodeValsOff witnessEnv 0) (by decide : 36 ≤ 128) 5
  have hv0 : BTreeEnvValid 128 1500 4 witnessEnv s0 :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  obtain ⟨hslice, -, -⟩ := writeBTreeNodeMem_eq_extract hv0 (by decide : 0 < 4)
    (nd := ⟨3, 3, 5⟩) (by decide) (by decide) (by decide)
  have ha1 : (extractBTreeSlice witnessEnv 4 s1.mem).alloc = 1 := by
    rw [hslice]
    dsimp only [extractBTreeSlice, s0, witnessEnv]
    rw [readBitsAt_writeBitsAt_of_disjoint (by decide : 0 < 128) (Or.inr le_rfl),
      readBitsAt_writeBitsAt_self 0 0 6 128 _ (by decide : 1 < 2 ^ 6)]
  have hr0 : (extractBTreeSlice witnessEnv 4 s1.mem).root = 0 := by
    rw [hslice]
    dsimp only [extractBTreeSlice, s0, witnessEnv]
    exact readBitsAt_writeBitsAt_self 0 6 6 128 _ (by decide : 0 < 2 ^ 6)
  have hnd0 : (extractBTreeSlice witnessEnv 4 s1.mem).nodes 0 = ⟨3, 3, 5⟩ := by
    rw [hslice]
    dsimp only
    rw [Function.update_self]
  refine ⟨s1, hv0.of_frontier le_rfl, hwf1, ha1.symm ▸ by decide, Or.inr ⟨ha1.symm ▸ by decide,
    .leaf 0 1, hr0.symm, hMaxBTree_eq ▸ by decide,
    ha1.symm ▸ by decide, hnd0 ▸ by decide, by decide, hnd0 ▸ by decide, hnd0 ▸ by decide,
    fun j hj => by
      obtain rfl : j = 0 := by omega
      exact hnd0 ▸ (by decide : 0 ≤ laneGet 6 (3 : ℕ) 0 ∧ laneGet 6 (3 : ℕ) 0 ≤ 15),
    fun _ _ _ _ => by omega, fun q _ _ => ?_⟩⟩
  by_cases hq : q = 3
  · refine Or.inl ⟨0, by decide, ?_, ?_⟩
    · exact hq ▸ hnd0 ▸ (by decide : laneGet 6 (3 : ℕ) 0 = 3)
    · simp only [hq, ↓reduceIte]
      rw [hnd0]
      exact (by decide : some (5 : ℕ) = some (laneGet 6 5 0))
  · refine Or.inr ⟨fun r hr => ?_, by simp only [hq, ↓reduceIte]⟩
    obtain rfl : r = 0 := by omega
    rw [hnd0]
    simpa only [show laneGet (witnessEnv.fpBits + 2) 3 0 = 3 from by decide] using Ne.symm hq

private example :
    ∃ (e : BTreeSliceEnv) (s1 s2 s3 : Memory.State),
      BTreeQueryPre 128 (e, 3) s1 ∧
      Memory.FramedTriple 128 s1 (btreeLookupGenProg (e, 3)) 262 ∅
        (fun r t => r = (1, 5) ∧ t = s1) ∧
      BTreeUpdatePre 128 (e, (3, 9)) s1 ∧
      Memory.FramedTriple 128 s1 (btreeUpdateGenProg (e, (3, 9))) 274 (e.writeRegion 1500)
        (fun _ t => t = s2) ∧ s2.mem ≠ s1.mem ∧
      Memory.FramedTriple 128 s2 (btreeLookupGenProg (e, 3)) 262 ∅
        (fun r t => r = (1, 9) ∧ t = s2) ∧
      BTreeQueryPre 128 (e, 3) s2 ∧
      Memory.FramedTriple 128 s2 (btreeDeleteGenProg (e, 3)) 274 (e.writeRegion 1500)
        (fun _ t => t = s3) ∧
      Memory.FramedTriple 128 s3 (btreeLookupGenProg (e, 3)) 262 ∅
        (fun r t => r = (0, 0) ∧ t = s3) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e 4 ≤ off) →
        readBitsAt e.streamBase off width 128 s3.mem =
          readBitsAt e.streamBase off width 128 s1.mem) := by
  obtain ⟨s1, hv1, hwf1, hrep1⟩ := btree_nonempty_witness
  obtain ⟨_, s2, _, _, hupd, _, hwf2, hfr2, -, hrep2, hdisj1, _⟩ :=
    (btreeUpdateGenProg_framedTriple (q := 3) (newVal := 9)
      hv1 hwf1 hrep1 (by decide) (by decide : 9 < 2 ^ 6)).exists_eq
  have hv2 := hv1.of_frontier hfr2.symm.le
  obtain ⟨_, s3, _, _, hdel, _, _, hfr3, -, hrep3, hdisj2, _⟩ :=
    (btreeDeleteGenProg_framedTriple (q := 3) hv2 hwf2 hrep2 (by decide)).exists_eq
  have hv3 := hv2.of_frontier hfr3.symm.le
  have hne : s2.mem ≠ s1.mem := by
    intro hmem
    obtain ⟨_, _, hres1, -, -, _, hpost1⟩ :=
      (btreeLookupGenProg_framedTriple (q := 3) hv1 hrep1 (by decide)).exists_eq
    obtain ⟨_, _, hres2, -, -, _, hpost2⟩ :=
      (btreeLookupGenProg_framedTriple (q := 3) hv2 hrep2 (by decide)).exists_eq
    have hceq := congrArg (fun st => (Memory.spec 0).clientResult st
      (btreeLookupGenProg (witnessEnv, 3))) (Memory.State.ext hmem hfr2)
    rw [hres2, hres1, hpost2.2, hpost1.2] at hceq
    simp only [↓reduceIte, Function.update_self, Option.isSome_some] at hceq
    exact (by decide : (1, 9) ≠ (1, 5)) hceq
  refine ⟨witnessEnv, s1, s2, s3, ⟨1500, 4, _, hv1, hrep1, by decide⟩,
    (btreeLookupGenProg_framedTriple (q := 3) hv1 hrep1 (by decide)).mono
      le_rfl fun _ _ h => ⟨h.2, h.1⟩,
    ⟨1500, 4, _, hv1, hrep1, by decide, by decide⟩, hupd.mono le_rfl fun _ _ h => h.2, hne,
    (btreeLookupGenProg_framedTriple (q := 3) hv2 hrep2 (by decide)).mono le_rfl fun _ _ ⟨ht, hr⟩ =>
      ⟨by simpa only [↓reduceIte, Function.update_self, Option.isSome_some] using hr, ht⟩,
    ⟨1500, 4, _, hv2, hrep2, by decide⟩, hdel.mono le_rfl fun _ _ h => h.2,
    (btreeLookupGenProg_framedTriple (q := 3) hv3 hrep3 (by decide)).mono le_rfl fun _ _ ⟨ht, hr⟩ =>
      ⟨by simpa only [↓reduceIte, Function.update_self, Option.isSome_some] using hr, ht⟩,
    fun off width hd => (hdisj2 off width hd).trans (hdisj1 off width hd)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

end
