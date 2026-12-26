/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Space
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.BitView
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Tactic.StrideOmega

/-!
# Canonical 27-Region `BitLayout` over the Subconstant-Redundancy Block

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5). Packages the canonical word-and-bitstream offset schedule of `Layout.Schedule` and
`Layout.Space` as a single `27`-region `BitLayout Unit CoreRegion` (`coreLayout`) derived from
`BitLayout.ofPrefix` and one monotone cut-point table (`coreStreamCut`), avoiding hand-synced
offset lists and repeated multi-interval framing disjunctions.

For `0 < w`, `coreLayout h w base` partitions `[base * w, (base + totalSpaceWords h w) * w)` in
exact `canonicalTreeLayout` order: the two word-aligned prefix blocks `scratch` and `clmul`,
followed by `24` contiguous bitstream regions starting at
`sb = base + scratchWords P w + clmulWords P w` (`hdr` through `valStore`), and finally `guard`
holding the trailing guard bit plus `packedWords` rounding and `+ 2`-word slack (length
`packedWords (layoutTotalBits h) 1 w * w - (layoutTotalBits h - 1)`). Region `tabs` is read-only
post-initialization and includes initialization-time scratch (`elemTab`, `mmAct`, `mmBuf`,
`dfsScratch`); region `valStore` combines `rootPoolVal`, inner-node `payload`, and `leafSlots` so
slot-code decoding targets a single region.

## Main definitions

* `CoreRegion`, `CoreRegion.toFin`: the `27` canonical memory regions in layout order and their
  injective indexing into `Fin 27`.
* `coreStreamCut`: cumulative bitstream-relative cut points (in bits from `sb`) for indices
  `2 ≤ k ≤ 26`, mapping `k ≤ 2` to `0` and `k ≥ 26` to `layoutTotalBits h - 1`.
* `coreLayout`: `BitLayout Unit CoreRegion` built from `BitLayout.ofPrefix` and `coreStreamCut`.

## Main results

* `desc_in_tabs`, `valStore_subregion_le`: containment of the `LevelDesc` table inside `tabs` and
  ordering of `rootPoolValOff`, `payloadBaseOffOf`, `leafSlotsBaseOffOf`, and
  `layoutTotalBits h - 1` inside `valStore`.
* `coreStreamCut_mono`: monotonicity of `coreStreamCut`.
* `coreLayout_span_stream`: exact offset and length of every bitstream region with
  `2 ≤ r.toFin.val < 26`.
* `coreModifies_of_stream_bits`: lifts flat `Memory.Modifies` on `[sb, sb + packedWords tot 1 w)`
  and single-bit `readBitsAt` preservation into `ModifiesStore` on `coreLayout` (without requiring
  word boundedness of `s'`).
* `readBitsAt_eq_of_coreModifies`, `readBitsAt_eq_of_coreModifies_of_fits`: recover `readBitsAt`
  equality inside one `coreStreamCut` region from `ModifiesStore` on `coreLayout` (for `k ≤ w`, and
  for arbitrary `k` when the second backing word fits in `w` bits; non-empty slices force
  `2 ≤ r.toFin.val < 26`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

/-- The `27` contiguous canonical regions of `[base, base + totalSpaceWords h w)` in exact
`canonicalTreeLayout` order. -/
inductive CoreRegion where
  /-- Word-aligned trinomial polynomial-evaluation scratch (`scratchWords P w` words). -/
  | scratch
  /-- Word-aligned Four-Russians carryless-multiplication table (`clmulWords P w` words). -/
  | clmul
  /-- Bitstream header: sentinel count and `1`-bit pad-cardinality flag. -/
  | hdr
  /-- Shared tables (read-only post-init; holds init scratch `elemTab`, `mmAct`, `mmBuf`,
  `dfsScratch`). -/
  | tabs
  /-- Primary per-level hash-seed region. -/
  | seeds
  /-- Alternate (global-rehash) per-level hash-seed region. -/
  | altSeeds
  /-- Per-node waiting-list region (`2 ≤ ℓ ≤ depth`). -/
  | wait
  /-- Inner-node SWAR metadata region (`2 ≤ ℓ < depth`). -/
  | innerMeta
  /-- DFS-indexed level-3 subtree metadata region (empty when `depth < 3`). -/
  | sub3
  /-- Leaf subset-index slice when `depth < 3` (empty when `3 ≤ depth`). -/
  | leafSub2
  /-- Per-leaf spillover header array. -/
  | leafSpill
  /-- Temporary minimap spillover-header scratch slot. -/
  | tmpHdr
  /-- Path descriptor stack (`depth + 1` entries). -/
  | path
  /-- Primary radix-sort workspace array. -/
  | workRadixArr
  /-- Auxiliary radix-sort ping-pong workspace array. -/
  | workRadixTmp
  /-- Radix-sort histogram counter workspace array. -/
  | workRadixCnt
  /-- Packed subtree-item workspace buffer. -/
  | items
  /-- Workspace bucket-count array (also reused for Pass-2 `next` pointers). -/
  | bucketCnt
  /-- Root-bucket prefix-sum workspace array. -/
  | rootPref
  /-- Temporary root bridge-router seed buffer. -/
  | bridgeSeed
  /-- Per-root-bucket overflow-count array (also reused for Pass-2 `prev` pointers). -/
  | rootOverflowCnt
  /-- Root overflow-slot buffer (also reused for the external strict-ancestor slot table). -/
  | rootOverflowSlots
  /-- Global-rehash root-key scratch array (also reused for the Pass-2 `done` bitmap). -/
  | rKeys
  /-- Level-1 root-forest headers, B+-tree slices, local keys, and local quotients. -/
  | rootMeta
  /-- Shared level-1 root-pool directory. -/
  | rootPoolDir
  /-- Combined value store: `rootPoolVal ++ payload ++ leafSlots`. -/
  | valStore
  /-- Trailing `1`-bit guard plus `packedWords` rounding and `+ 2`-word slack. -/
  | guard
  deriving DecidableEq, Repr

/-- Layout-order index of a `CoreRegion` in `Fin 27`. -/
@[expose] def CoreRegion.toFin : CoreRegion → Fin 27
  | .scratch => 0 | .clmul => 1 | .hdr => 2 | .tabs => 3 | .seeds => 4 | .altSeeds => 5
  | .wait => 6 | .innerMeta => 7 | .sub3 => 8 | .leafSub2 => 9 | .leafSpill => 10
  | .tmpHdr => 11 | .path => 12 | .workRadixArr => 13 | .workRadixTmp => 14
  | .workRadixCnt => 15 | .items => 16 | .bucketCnt => 17 | .rootPref => 18
  | .bridgeSeed => 19 | .rootOverflowCnt => 20 | .rootOverflowSlots => 21 | .rKeys => 22
  | .rootMeta => 23 | .rootPoolDir => 24 | .valStore => 25 | .guard => 26

private def CoreRegion.ofFin (i : Fin 27) : CoreRegion :=
  match i.val with
  | 0 => .scratch | 1 => .clmul | 2 => .hdr | 3 => .tabs | 4 => .seeds | 5 => .altSeeds
  | 6 => .wait | 7 => .innerMeta | 8 => .sub3 | 9 => .leafSub2 | 10 => .leafSpill
  | 11 => .tmpHdr | 12 => .path | 13 => .workRadixArr | 14 => .workRadixTmp
  | 15 => .workRadixCnt | 16 => .items | 17 => .bucketCnt | 18 => .rootPref
  | 19 => .bridgeSeed | 20 => .rootOverflowCnt | 21 => .rootOverflowSlots | 22 => .rKeys
  | 23 => .rootMeta | 24 => .rootPoolDir | 25 => .valStore | _ => .guard

private theorem CoreRegion.toFin_injective {i j : CoreRegion} (h : i.toFin = j.toFin) : i = j := by
  have hinv (r : CoreRegion) : CoreRegion.ofFin r.toFin = r := by cases r <;> rfl
  rw [← hinv i, ← hinv j, h]

section

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Cumulative bitstream-relative cut points (in bits from `streamBase`) for `CoreRegion` indices
`2 ≤ k ≤ 26`, mapping `k ≤ 2` to `0` and `k ≥ 26` to `layoutTotalBits h - 1` (immediately before
the trailing guard bit). -/
@[expose] def coreStreamCut (h : ValidRegime U V n R p_min q_min p_max q_max) (k : ℕ) : ℕ :=
  let P := canonicalSchedule h
  let fe := canonicalRootForestEnv h 0 0 (forestBitOffOf P)
  match k with
  | 0 | 1 | 2 => 0
  | 3 => schemeBitOffOf P | 4 => seedRegionOffOf P
  | 5 => altSeedRegionOffOf P | 6 => waitRegionOffOf P
  | 7 => metaRegionOffOf P | 8 => sub3BaseOffOf P
  | 9 => leafSub2BaseOffOf P | 10 => leafSpillHdrBaseOffOf P
  | 11 => workTmpHdrOffOf P | 12 => workPathOffOf P
  | 13 => workRadixArrOffOf P | 14 => workRadixTmpOffOf P
  | 15 => workRadixCntOffOf P | 16 => workSubtreeItemsOffOf P
  | 17 => workBucketCntOffOf P | 18 => workRootPrefOffOf P
  | 19 => workBridgeSeedOffOf P | 20 => workRootOverflowCntOffOf P
  | 21 => workRootOverflowSlotsOffOf P | 22 => workRKeysOffOf P
  | 23 => forestBitOffOf P | 24 => rootPoolOff fe
  | 25 => rootPoolValOff fe | _ => layoutTotalBits h - 1

/-- The `LevelDesc` table lies completely inside `CoreRegion.tabs`
(`[schemeBitOffOf P, seedRegionOffOf P)`). -/
theorem desc_in_tabs (P : TreeSchedule) :
    schemeBitOffOf P ≤ descBaseOffOf P ∧
      descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ seedRegionOffOf P := by
  let mm := canonicalMinimapEnv P 0 0
  let rl := canonicalMinimapReplaceLayout P
  refine ⟨?_, (Nat.le_add_right (dfsScratchOffOf P) _).trans (Nat.le_add_right (dfsTabOffOf P) _)⟩
  calc schemeBitOffOf P
      ≤ mmTabBitOffOf P := Nat.le_add_right _ _
    _ ≤ mmSubTabOff mm := Nat.le_add_right _ _
    _ ≤ mmLookupEndOff mm := Nat.le_add_right _ _
    _ ≤ mmTransMetaOff mm rl := Nat.le_add_right _ _
    _ ≤ mmRelocOff mm rl := Nat.le_add_right _ _
    _ ≤ chooseTabOffOf P := Nat.le_add_right _ _
    _ ≤ elemTabOffOf P := Nat.le_add_right _ _
    _ ≤ mmActOffOf P := Nat.le_add_right _ _
    _ ≤ mmBufOffOf P := Nat.le_add_right _ _
    _ ≤ descBaseOffOf P := Nat.le_add_right _ _

/-- Ordering of the three sub-regions (`rootPoolVal`, `payload`, `leafSlots`) inside
`CoreRegion.valStore`, stopping before the trailing guard bit at `layoutTotalBits h - 1`. -/
theorem valStore_subregion_le (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let fe := canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h))
    rootPoolValOff fe ≤ payloadBaseOffOf h ∧
      payloadBaseOffOf h ≤ leafSlotsBaseOffOf h ∧
      leafSlotsBaseOffOf h ≤ layoutTotalBits h - 1 := by
  intro fe
  obtain ⟨-, -, -, -, -, hvp_eq, -⟩ := rootOff_le fe
  refine ⟨(Nat.le_add_right _ _).trans_eq hvp_eq,
    (Nat.le_add_right (payloadBaseOffOf h) _).trans (Nat.le_add_right _ _), ?_⟩
  dsimp only [layoutTotalBits]
  rw [Nat.add_sub_cancel]
  exact Nat.le_add_right _ _

private theorem coreStreamCut_step (h : ValidRegime U V n R p_min q_min p_max q_max) :
    ∀ k, coreStreamCut h k ≤ coreStreamCut h (k + 1)
  | 0 | 1 => Nat.le_refl _
  | 2 => Nat.zero_le _
  | 3 => by
    obtain ⟨h1, h2⟩ := desc_in_tabs (canonicalSchedule h)
    exact h1.trans ((Nat.le_add_right _ _).trans h2)
  | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 24 =>
    Nat.le_add_right _ _
  | 23 => by
    obtain ⟨h1, h2, h3, h4, -⟩ :=
      rootOff_le (canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h)))
    exact h1.trans (h2.trans (h3.trans h4))
  | 25 => by
    obtain ⟨h1, h2, h3⟩ := valStore_subregion_le h
    exact h1.trans (h2.trans h3)
  | _ + 26 => Nat.le_refl _

/-- `coreStreamCut h` is monotone in the region index. -/
theorem coreStreamCut_mono (h : ValidRegime U V n R p_min q_min p_max q_max)
    {i j : ℕ} (hij : i ≤ j) : coreStreamCut h i ≤ coreStreamCut h j :=
  monotone_nat_of_le_succ (coreStreamCut_step h) hij

private abbrev coreLens (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (i : Fin 27) : ℕ :=
  let P := canonicalSchedule h
  if i.val = 0 then scratchWords P w * w
  else if i.val = 1 then clmulWords P w * w
  else if i.val = 26 then packedWords (layoutTotalBits h) 1 w * w - (layoutTotalBits h - 1)
  else coreStreamCut h (i.val + 1) - coreStreamCut h i.val

/-- Canonical `27`-region `BitLayout` partitioning `[base * w, (base + totalSpaceWords h w) * w)`
for `0 < w` in exact `canonicalTreeLayout` order via `BitLayout.ofPrefix` (at `w = 0`, projecting
`ofMemStore 0 fr mem` truncates every region to frontier `0`). -/
@[expose] def coreLayout (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) :
    BitLayout Unit CoreRegion :=
  let P := canonicalSchedule h
  let pref := BitLayout.ofPrefix () (base * w) fun i : Fin 27 =>
    if i.val = 0 then scratchWords P w * w
    else if i.val = 1 then clmulWords P w * w
    else if i.val = 26 then packedWords (layoutTotalBits h) 1 w * w - (layoutTotalBits h - 1)
    else coreStreamCut h (i.val + 1) - coreStreamCut h i.val
  { span := fun r => pref.span r.toFin
    disjoint := fun i j hij hp => by
      exact pref.disjoint i.toFin j.toFin (fun he => hij (CoreRegion.toFin_injective he)) hp }

private theorem coreLayout_off_eq (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) :
    ∀ k, 2 ≤ k → ∀ (hk : k < 27),
      ((BitLayout.ofPrefix () (base * w) (coreLens h w)).span ⟨k, hk⟩).off =
        (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w) * w +
          coreStreamCut h k := by
  intro k
  induction k with
  | zero =>
    intro hk2
    exact absurd hk2 (by decide)
  | succ k ih =>
    intro hk2 hk
    rcases Nat.eq_or_lt_of_le hk2 with heq | hgt
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) hk,
        BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) (by decide : 0 + 1 < 27)]
      simp only [BitLayout.ofPrefix, coreLens, coreStreamCut, List.take_zero, List.sum_nil,
        Nat.add_zero, Nat.one_ne_zero, ↓reduceIte, Nat.add_mul]
    · have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      have h26 : k ≠ 26 := by omega
      rw [BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) hk,
        ih (by omega) (Nat.lt_of_succ_lt hk)]
      simp only [coreLens]
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h26, Nat.add_assoc,
        Nat.add_sub_of_le (coreStreamCut_step h k)]

/-- Every bitstream region `r` strictly before `guard` (`2 ≤ r.toFin.val < 26`) starts at
`sb * w + coreStreamCut h r.toFin.val` with length
`coreStreamCut h (r.toFin.val + 1) - coreStreamCut h r.toFin.val`. -/
theorem coreLayout_span_stream (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    {r : CoreRegion} (h2 : 2 ≤ r.toFin.val) (h26 : r.toFin.val < 26) :
    let P := canonicalSchedule h
    let sb := base + scratchWords P w + clmulWords P w
    ((coreLayout h w base).span r).off = sb * w + coreStreamCut h r.toFin.val ∧
      ((coreLayout h w base).span r).len =
        coreStreamCut h (r.toFin.val + 1) - coreStreamCut h r.toFin.val := by
  have h0 : r.toFin.val ≠ 0 := by omega
  have h1 : r.toFin.val ≠ 1 := by omega
  have hne : r.toFin.val ≠ 26 := Nat.ne_of_lt h26
  refine ⟨coreLayout_off_eq h w base r.toFin.val h2 r.toFin.isLt, ?_⟩
  simp only [coreLayout, BitLayout.ofPrefix]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hne]

private theorem core_stream_bounds_of_lt (h : ValidRegime U V n R p_min q_min p_max q_max)
    {r : CoreRegion} (hlt : coreStreamCut h r.toFin.val < coreStreamCut h (r.toFin.val + 1)) :
    2 ≤ r.toFin.val ∧ r.toFin.val < 26 := by
  cases r <;> first | exact ⟨by decide, by decide⟩ | exact (Nat.lt_irrefl _ hlt).elim

private theorem mod_two_pow_bit (x : ℕ) {b w : ℕ} (hb : b < w) :
    ((x % 2 ^ w) >>> b) &&& 1 = (x >>> b) &&& 1 := by
  rw [Nat.shiftRight_and_one, Nat.shiftRight_and_one, Nat.testBit_mod_two_pow,
    decide_eq_true hb, Bool.true_and]

/-- Lift a flat `Memory.Modifies` bound on `[sb, sb + packedWords tot 1 w)` and single-bit
`readBitsAt` preservation outside the bitstream-region bits of `G` into
`ModifiesStore ⟨G.bits, ∅⟩` on `(coreLayout h w base).get (ofMemStore w fr ·)`. No word-fit premise
on `s'` is needed because `toBits` slices read only the low `w` bits of each cell and are always
bounded; non-empty intervals `[a, b)` in the callback force `2 ≤ r.toFin.val < 26`. -/
theorem coreModifies_of_stream_bits {w fr base tot : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    {s s' : Memory.State}
    (hmod : Memory.Modifies
      (Set.Ico (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
          packedWords tot 1 w)) s s')
    (hfr : fr ≤ s.frontier)
    (hbits : ∀ o < packedWords tot 1 w * w,
      (∀ (r : CoreRegion) {a b : ℕ},
        coreStreamCut h r.toFin.val ≤ a → b ≤ coreStreamCut h (r.toFin.val + 1) →
        (∀ j, a ≤ coreStreamCut h r.toFin.val + j →
          coreStreamCut h r.toFin.val + j < b → j ∈ G.bits r) →
        o + 1 ≤ a ∨ b ≤ o) →
      readBitsAt (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        o 1 w s'.mem =
      readBitsAt (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        o 1 w s.mem) :
    ModifiesStore ⟨G.bits, ∅⟩
      ((coreLayout h w base).get (ofMemStore w fr s.mem))
      ((coreLayout h w base).get (ofMemStore w fr s'.mem)) := by
  let L := coreLayout h w base
  let mask (m : ℕ → ℕ) (a : ℕ) := m a % 2 ^ w
  have hget (m : ℕ → ℕ) :
      (coreLayout h w base).get (ofMemStore w fr (mask m)) =
        (coreLayout h w base).get (ofMemStore w fr m) := by
    have htb : (Cslib.WordRAM.AddressSpace.ofMem w fr (mask m)).toBits =
        (Cslib.WordRAM.AddressSpace.ofMem w fr m).toBits := by
      refine Cslib.WordRAM.AddressSpace.ext rfl rfl (funext fun i => ?_)
      by_cases hi : i < fr * w
      · have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
        have ha : i / w < fr := by stride_omega
        simp only [Cslib.WordRAM.AddressSpace.toBits, Cslib.WordRAM.AddressSpace.ofMem, mask,
          hi, ha, ↓reduceIte, mod_two_pow_bit _ (Nat.mod_lt i hw)]
      · simp only [Cslib.WordRAM.AddressSpace.toBits, Cslib.WordRAM.AddressSpace.ofMem,
          hi, ↓reduceIte]
    funext r
    dsimp only [BitLayout.get, BitSpan.get, ofMemStore]
    rw [htb]
  rw [← hget s.mem, ← hget s'.mem]
  refine L.modifies_get (F := L.lift G) ?_ (fun _ => Set.notMem_empty _) (fun _ _ _ hi => hi)
  refine ModifiesStore.of_memory_modifies_bits
    (s := ⟨mask s.mem, s.frontier⟩) (s' := ⟨mask s'.mem, s'.frontier⟩)
    ⟨hmod.1, fun a ha haS => congrArg (· % 2 ^ w) (hmod.2 a ha haS)⟩ hfr
    (fun _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos w)) fun o ho hout => ?_
  have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ho)
  have hr1 (m : ℕ → ℕ) (sb : ℕ) :
      readBitSlice sb (o / w) (o % w) 1 w (mask m) =
        readBitSlice sb (o / w) (o % w) 1 w m := by
    have hlt := Nat.mod_lt o hw
    have hk0 : min 1 (w - o % w) = 1 := Nat.min_eq_left (by omega)
    simp only [readBitSlice, hk0, Nat.sub_self, Nat.pow_zero, Nat.pow_one, Nat.and_zero,
      Nat.zero_shiftLeft, Nat.xor_zero, mask, show 2 - 1 = 1 from rfl, mod_two_pow_bit _ hlt]
  dsimp only
  rw [hr1 s'.mem, hr1 s.mem]
  refine hbits o ho fun r {a b} ha hb hm =>
    (Nat.lt_or_ge o a).imp_right fun h0 => Nat.le_of_not_lt fun h1 => ?_
  have hlo : coreStreamCut h r.toFin.val ≤ o := ha.trans h0
  have hhi : o < coreStreamCut h (r.toFin.val + 1) := h1.trans_le hb
  have he := Nat.add_sub_of_le hlo
  obtain ⟨h2, h26⟩ := core_stream_bounds_of_lt h (hlo.trans_lt hhi)
  obtain ⟨hoff, hlen⟩ := coreLayout_span_stream h w base h2 h26
  refine hout ⟨r, o - coreStreamCut h r.toFin.val, rfl, ?_,
    hm _ (h0.trans (Nat.le_of_eq he.symm)) (Nat.lt_of_le_of_lt (Nat.le_of_eq he) h1), ?_⟩
  · rw [show (L.span r).len = _ from hlen]
    omega
  · rw [show (L.span r).off = _ from hoff, Nat.add_assoc _ (coreStreamCut h r.toFin.val), he]

private theorem core_slice_bounds {w fr base tot off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {F : StoreFootprint CoreRegion}
    {r : CoreRegion} (hw : 0 < w) (hk : 0 < k)
    (hlo : coreStreamCut h r.toFin.val ≤ off)
    (hhi : off + k ≤ coreStreamCut h (r.toFin.val + 1))
    (htot : off + k ≤ tot)
    (hfr : base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
      packedWords tot 1 w ≤ fr)
    (hout : ∀ j < k, off + j - coreStreamCut h r.toFin.val ∉ F.bits r) :
    let sb := base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w
    ((coreLayout h w base).span r).off ≤ (sb + off / w) * w + off % w ∧
      (sb + off / w) * w + off % w + k ≤
        ((coreLayout h w base).span r).off + ((coreLayout h w base).span r).len ∧
      (sb + off / w) * w + off % w + k ≤ fr * w ∧
      ∀ j < k, (sb + off / w) * w + off % w + j - ((coreLayout h w base).span r).off ∉ F.bits r :=
    by
  intro sb
  obtain ⟨h2, h26⟩ := core_stream_bounds_of_lt (r := r) h (by omega)
  obtain ⟨hoff, hlen⟩ := coreLayout_span_stream h w base h2 h26
  change ((coreLayout h w base).span r).off = sb * w + coreStreamCut h r.toFin.val at hoff
  have hpos : (sb + off / w) * w + off % w = sb * w + off := by
    rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (off / w) w, Nat.div_add_mod]
  have hpw : tot ≤ packedWords tot 1 w * w := by
    have hm := mul_le_w_mul_packedWords tot 1 w hw
    rw [Nat.mul_one, Nat.mul_comm w] at hm
    exact hm
  have hfr' : sb + packedWords tot 1 w ≤ fr := hfr
  have hfrw : (sb + packedWords tot 1 w) * w ≤ fr * w := by stride_omega
  rw [Nat.add_mul] at hfrw
  refine ⟨by omega, by omega, by omega, fun j hj => ?_⟩
  rw [show (sb + off / w) * w + off % w + j - ((coreLayout h w base).span r).off =
    off + j - coreStreamCut h r.toFin.val by omega]
  exact hout j hj

/-- Recover equality of a `k ≤ w` `readBitsAt` slice inside a single `coreStreamCut` region `r`
from `ModifiesStore` on `coreLayout`, given a `packedWords tot 1 w` frontier covering `off + k`.
Non-empty (`0 < k`) slices require `2 ≤ r.toFin.val < 26` (`.scratch`, `.clmul`, and `.guard` have
empty `coreStreamCut` intervals and only permit `k = 0`). -/
theorem readBitsAt_eq_of_coreModifies {w fr base tot off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {mem mem' : ℕ → ℕ} (r : CoreRegion)
    (hmod : ModifiesStore F
      ((coreLayout h w base).get (ofMemStore w fr mem))
      ((coreLayout h w base).get (ofMemStore w fr mem')))
    (hkw : k ≤ w)
    (hlo : coreStreamCut h r.toFin.val ≤ off)
    (hhi : off + k ≤ coreStreamCut h (r.toFin.val + 1))
    (htot : off + k ≤ tot)
    (hfr : base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
      packedWords tot 1 w ≤ fr)
    (hout : ∀ j < k, off + j - coreStreamCut h r.toFin.val ∉ F.bits r) :
    let sb := base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w
    readBitsAt sb off k w mem' = readBitsAt sb off k w mem := by
  intro sb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).trans
      (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).symm
  · have hw : 0 < w := lt_of_lt_of_le hk hkw
    obtain ⟨hlo', hhi', hfr', hout'⟩ :=
      core_slice_bounds h hw hk hlo hhi htot hfr hout
    exact (coreLayout h w base).readBitSlice_eq_of_modifies (base := sb) (wOff := off / w) r hmod
      (Nat.mod_lt off hw) hkw hlo' hhi' hfr' hout'

/-- Recover equality of an arbitrary-width `readBitsAt` slice inside a single `coreStreamCut`
region `r` from `ModifiesStore` on `coreLayout` when the second backing word fits in `w` bits in
both memories. Non-empty (`0 < k`) slices require `2 ≤ r.toFin.val < 26` (`.scratch`, `.clmul`, and
`.guard` have empty `coreStreamCut` intervals and only permit `k = 0`). -/
theorem readBitsAt_eq_of_coreModifies_of_fits {w fr base tot off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {mem mem' : ℕ → ℕ} (r : CoreRegion)
    (hmod : ModifiesStore F
      ((coreLayout h w base).get (ofMemStore w fr mem))
      ((coreLayout h w base).get (ofMemStore w fr mem')))
    (hfit : Fits w (mem (base + scratchWords (canonicalSchedule h) w +
      clmulWords (canonicalSchedule h) w + off / w + 1)))
    (hfit' : Fits w (mem' (base + scratchWords (canonicalSchedule h) w +
      clmulWords (canonicalSchedule h) w + off / w + 1)))
    (hlo : coreStreamCut h r.toFin.val ≤ off)
    (hhi : off + k ≤ coreStreamCut h (r.toFin.val + 1))
    (htot : off + k ≤ tot)
    (hfr : base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
      packedWords tot 1 w ≤ fr)
    (hout : ∀ j < k, off + j - coreStreamCut h r.toFin.val ∉ F.bits r) :
    let sb := base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w
    readBitsAt sb off k w mem' = readBitsAt sb off k w mem := by
  intro sb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).trans
      (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).symm
  · rcases Nat.eq_zero_or_pos w with rfl | hw
    · have hz (m : ℕ → ℕ) (hf : Fits 0 (m (sb + off / 0 + 1))) :
          readBitsAt sb off k 0 m = 0 := by
        dsimp only [readBitsAt, readBitSlice]
        rw [Nat.zero_sub, Nat.min_zero, Nat.pow_zero, Nat.sub_self 1, Nat.and_zero,
          Nat.lt_one_iff.mp hf, Nat.shiftRight_zero, Nat.zero_and, Nat.zero_shiftLeft,
          Nat.xor_zero]
      exact (hz mem' hfit').trans (hz mem hfit).symm
    · obtain ⟨hlo', hhi', hfr', hout'⟩ :=
        core_slice_bounds h hw hk hlo hhi htot hfr hout
      exact (coreLayout h w base).readBitSlice_eq_of_modifies_of_fits (base := sb) (wOff := off / w)
        r hmod (Nat.mod_lt off hw) hfit hfit' hlo' hhi' hfr' hout'

/-- Partition check: for every `0 < w`, `coreLayout` places `scratch` at `base * w`, `clmul` at
`(base + scratchWords P w) * w`, ends `guard` at `(base + totalSpaceWords h w) * w`, and covers
every bit of `[base * w, (base + totalSpaceWords h w) * w)`. -/
private example (h : ValidRegime U V n R p_min q_min p_max q_max) {w base : ℕ} (hw : 0 < w) :
    let P := canonicalSchedule h
    let L := coreLayout h w base
    (L.span .scratch).off = base * w ∧
      (L.span .clmul).off = (base + scratchWords P w) * w ∧
      (L.span .guard).off + (L.span .guard).len = (base + totalSpaceWords h w) * w ∧
      ∀ i ∈ Set.Ico (base * w) ((base + totalSpaceWords h w) * w),
        ∃ r : CoreRegion, i ∈ (L.span r).bits := by
  intro P L
  let pref := BitLayout.ofPrefix () (base * w) (coreLens h w)
  have h0 : (pref.span ⟨0, by decide⟩).off = base * w := by
    dsimp only [pref, BitLayout.ofPrefix]
    rw [List.take_zero, List.sum_nil, Nat.add_zero]
  have h1 : (pref.span ⟨1, by decide⟩).off = (base + scratchWords P w) * w := by
    rw [show (pref.span ⟨1, by decide⟩).off = _ from
      BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) (by decide : 0 + 1 < 27), h0]
    simp only [coreLens, P, ↓reduceIte, Nat.add_mul]
  have hpw : layoutTotalBits h - 1 ≤ packedWords (layoutTotalBits h) 1 w * w := by
    have hm := mul_le_w_mul_packedWords (layoutTotalBits h) 1 w hw
    rw [Nat.mul_one, Nat.mul_comm w] at hm
    exact (Nat.sub_le _ 1).trans hm
  have hend : (pref.span ⟨26, by decide⟩).off + (pref.span ⟨26, by decide⟩).len =
      (base + totalSpaceWords h w) * w := by
    have ho26 := coreLayout_off_eq h w base 26 (by decide) (by decide)
    rw [show coreStreamCut h 26 = layoutTotalBits h - 1 from rfl] at ho26
    have hl26 : (pref.span ⟨26, by decide⟩).len =
        packedWords (layoutTotalBits h) 1 w * w - (layoutTotalBits h - 1) := rfl
    dsimp only [totalSpaceWords]
    rw [show (pref.span ⟨26, by decide⟩).off = _ from ho26, hl26, Nat.add_assoc,
      Nat.add_sub_of_le hpw, ← Nat.add_mul, ← Nat.add_assoc base, ← Nat.add_assoc base]
  refine ⟨h0, h1, hend, fun i ⟨hlo, hhi⟩ => ?_⟩
  have hcov : ∀ k (hk : k < 27),
      i < (pref.span ⟨k, hk⟩).off + (pref.span ⟨k, hk⟩).len →
      ∃ j : Fin 27, i ∈ (pref.span j).bits := by
    intro k
    induction k with
    | zero => exact fun hk hlt => ⟨⟨0, hk⟩, (Nat.le_of_eq h0).trans hlo, hlt⟩
    | succ k ih =>
      intro hk hlt
      by_cases hlt' : i < (pref.span ⟨k + 1, hk⟩).off
      · rw [show (pref.span ⟨k + 1, hk⟩).off = _ from
          BitLayout.ofPrefix_off_succ () (base * w) (coreLens h w) hk] at hlt'
        exact ih (Nat.lt_of_succ_lt hk) hlt'
      · exact ⟨⟨k + 1, hk⟩, Nat.le_of_not_lt hlt', hlt⟩
  obtain ⟨j, hj⟩ := hcov 26 (by decide) (Nat.lt_of_lt_of_le hhi (Nat.le_of_eq hend.symm))
  have htf : ∀ t : Fin 27, (CoreRegion.ofFin t).toFin = t := by decide
  refine ⟨CoreRegion.ofFin j, ?_⟩
  change i ∈ (pref.span (CoreRegion.ofFin j).toFin).bits
  rw [htf j]
  exact hj

end

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

end
