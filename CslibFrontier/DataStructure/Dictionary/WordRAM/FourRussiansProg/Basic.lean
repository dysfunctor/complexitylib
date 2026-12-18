/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PackedSlice
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop.Init
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Pure Four-Russians Entries, Layout Parameters, and Representation Invariant

This module provides the pure mathematical entries (`popcountEntry`, `select1Entry`,
`firstZeroSliceEntry`, `nibbleSize`, `extractSubChunkEntry`, `findKickPred`, `findKickPure`),
the 8-word runtime descriptor `FRTablesParams` with its memory regions and `FRTablesParams.Valid`
validity predicate, and the representation invariant `FRTablesRep` for contiguous
`BitPackedArray`-backed Four-Russians lookup tables.

## Main definitions

* `popcountEntry`, `select1Entry`, `firstZeroSliceEntry`, `nibbleSize`, `extractSubChunkEntry`,
  `findKickPred`, `findKickPure`: pure bit-block lookup specifications matching
  `Cslib.DataStructure.Dictionary.KickTree.FourRussians`.
* `FRTablesParams`, `frTablesParamsWords`, `FRTablesParams.Valid`: 8-word table layout descriptor
  and disjointness/fit validity predicate.
* `FRTablesParams.popRegion`, `FRTablesParams.selRegion`, `FRTablesParams.kickRegion`,
  `FRTablesParams.allRegion`: half-open word intervals owned by the three lookup tables.
* `FRTablesRep`: representation invariant asserting that `mem` stores exact `popcount`, `select1`,
  and `findKick` lookup tables under `p`.

## Main results

* `popcountEntry_le`, `select1Entry_le`, `findKickPure_le`: entry range bounds `≤ b`.
* `select1Entry_rank1_of_testBit`, `select1Entry_eq_of_ge_popcount`,
  `select1Entry_popcount_sub_one_eq_log`, `firstZeroSliceEntry_eq_select1`: exact bit-level
  identities connecting `select1Entry`, `popcountEntry`, `Nat.log 2`, and `firstZeroSliceEntry`.
* `FRTablesRep.congr`: heap-frame congruence of `FRTablesRep` on `p.allRegion`.

## Implementation notes

* All entry functions take unconstrained `ℕ` arguments and reduce modulo `2 ^ b` (or `2 ^ len`),
  matching the raw word values produced by Word-RAM masking without carrying `Fin` proofs into
  program code.
* Arithmetic consequences of `FRTablesParams.Valid` shared across initialization and queries are
  exposed as named dot-notation lemmas (`b_pos`, `w_pos`, `b_le_w`, `powB_mul_b_lt`,
  `powBHalf_mul_cube_lt`, `two_pow_b_lt_two_pow_w`, `mono`) rather than a bundled tuple.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Finset

/-! ## Section 1: Pure Four-Russians Entries, `findKickPure`, and `nibbleSize` -/

/-- Pure entry of `popcountTab`: number of `1`-bits in `x % 2 ^ b`. -/
@[expose] def popcountEntry (b x : ℕ) : ℕ :=
  FourRussians.popcount b ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩

/-- Pure entry of `select1Tab`: `0`-indexed position of the `k`-th `1`-bit in `x % 2 ^ b`
(`b` if fewer than `k + 1` set bits exist). -/
@[expose] def select1Entry (b x k : ℕ) : ℕ :=
  match FourRussians.select1 b ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ k with
  | some idx => idx.val
  | none => b

/-- Pure least `0`-bit index in `[0, len)` of `x` (`b` if all `len` bits are `1`). -/
@[expose] def firstZeroSliceEntry (b len x : ℕ) : ℕ :=
  ((FourRussians.select0 len ⟨x % 2 ^ len, Nat.mod_lt _ (Nat.two_pow_pos len)⟩ 0).map
    Fin.val).getD b

/-- Nibble length of `v`: `0` when `v = 0`, else `Nat.log 2 v / 4 + 1`. -/
@[expose] def nibbleSize (v : ℕ) : ℕ :=
  if v = 0 then 0 else Nat.log 2 v / 4 + 1

/-- Pure `O(1)` extraction of nibble-packed entry `iVal` from `dataWord` given delimiter indices
`pPrev` and `pCur`. -/
@[expose] def extractSubChunkEntry (dataWord iVal pPrev pCur : ℕ) : ℕ :=
  let startNib := pPrev - iVal
  let nibCnt := pCur - iVal - startNib
  (dataWord >>> (4 * startNib)) &&& (2 ^ (4 * nibCnt) - 1)

/-- Prefix-match predicate for entry `r` in a `b`-bit nibble-packed `word` (`bS` items,
threshold `thr`). -/
@[expose] def findKickPred (b word bS thr r : ℕ) : Bool :=
  let pLast := select1Entry b word (bS - 1)
  let dataWord := word >>> (pLast + 1)
  let pPrev := if r = 0 then 0 else select1Entry b word (r - 1) + 1
  let pCur := select1Entry b word r
  decide (r ≤ pPrev ∧ pPrev ≤ pCur ∧ pCur ≤ b ∧
    thr ≤ extractSubChunkEntry dataWord r pPrev pCur)

/-- Pure scan specification of `findKickTab`: returns least `r < bS` satisfying `findKickPred`, or
`b` when none exists. -/
@[expose] def findKickPure (b word bS thr : ℕ) : ℕ :=
  if bS = 0 then b
  else ((List.range bS).find? (findKickPred b word bS thr)).getD b

section PureEntries

theorem popcountEntry_le (b x : ℕ) : popcountEntry b x ≤ b := by
  unfold popcountEntry FourRussians.popcount
  exact (List.length_filter_le _ _).trans (by rw [List.length_range])

theorem popcountEntry_lt_two_pow (b x : ℕ) : popcountEntry b x < 2 ^ b :=
  (popcountEntry_le b x).trans_lt Nat.lt_two_pow_self

theorem select1Entry_le (b x k : ℕ) : select1Entry b x k ≤ b := by
  unfold select1Entry
  split
  · rename_i idx _
    exact idx.isLt.le
  · exact le_rfl

theorem select1Entry_lt_two_pow (b x k : ℕ) : select1Entry b x k < 2 ^ b :=
  (select1Entry_le b x k).trans_lt Nat.lt_two_pow_self

theorem findKickPure_le {b : ℕ} (word bS thr : ℕ) (hBd : bS ≤ b) :
    findKickPure b word bS thr ≤ b := by
  unfold findKickPure
  split_ifs with h0
  · exact le_rfl
  · cases hf : (List.range bS).find? (findKickPred b word bS thr) with
    | none => simp
    | some r => exact ((List.mem_range.mp (List.mem_of_find?_eq_some hf)).le).trans hBd

theorem findKickPure_lt_two_pow {b : ℕ} (word bS thr : ℕ) (hBd : bS ≤ b) :
    findKickPure b word bS thr < 2 ^ b :=
  (findKickPure_le word bS thr hBd).trans_lt Nat.lt_two_pow_self

/-- If bit `bit < b` is set in `x < 2 ^ b`, then `select1Entry` at its `rank1` recovers `bit`. -/
theorem select1Entry_rank1_of_testBit {b x bit : ℕ}
    (hx : x < 2 ^ b) (hbit : bit < b) (ht : x.testBit bit = true) :
    select1Entry b x (FourRussians.rank1 b ⟨x, hx⟩ ⟨bit, hbit.trans (Nat.lt_succ_self b)⟩) =
      bit := by
  let w : Fin (2 ^ b) := ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
  have hw : w = ⟨x, hx⟩ := Fin.ext (Nat.mod_eq_of_lt hx)
  have hs := FourRussians.select1_rank1_of_testBit b w hbit (by simpa [hw] using ht)
  have hrk : FourRussians.rank1 b w ⟨bit, hbit.trans (Nat.lt_succ_self b)⟩ =
      FourRussians.rank1 b ⟨x, hx⟩ ⟨bit, hbit.trans (Nat.lt_succ_self b)⟩ := by
    rw [hw]
  dsimp only [select1Entry]
  rw [← hrk, hs]

/-- When `k` is at least the popcount of `x % 2 ^ b`, `select1Entry b x k` returns the sentinel
`b`. -/
theorem select1Entry_eq_of_ge_popcount {b x k : ℕ} (hk : popcountEntry b x ≤ k) :
    select1Entry b x k = b := by
  unfold select1Entry
  cases hs : FourRussians.select1 b ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ k with
  | none => rfl
  | some _ =>
    have his : (FourRussians.select1 b
        ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ k).isSome := by
      simp [hs]
    rw [FourRussians.select1_isSome_iff] at his
    unfold popcountEntry at hk
    omega

theorem select1Entry_popcount_sub_one_eq_log {b x : ℕ} (hx0 : 0 < x) (hxb : x < 2 ^ b) :
    select1Entry b x (popcountEntry b x - 1) = Nat.log 2 x := by
  have hlog_lt : Nat.log 2 x < b := Nat.log_lt_of_lt_pow hx0.ne' hxb
  have hbt : x.testBit (Nat.log 2 x) = true := Nat.log2_eq_log_two ▸ Nat.testBit_log2 hx0.ne'
  have htop_zero : ∀ j, Nat.log 2 x < j → j < b → x.testBit j = false := fun j hj _ =>
    Nat.testBit_lt_two_pow
      ((Nat.lt_pow_succ_log_self Nat.one_lt_two x).trans_le (Nat.pow_le_pow_right two_pos hj))
  -- Split `popcount` at the MSB `Nat.log 2 x`: all higher bits are zero.
  have hpop : popcountEntry b x =
      FourRussians.rank1 b ⟨x, hxb⟩ ⟨Nat.log 2 x, hlog_lt.trans (Nat.lt_succ_self b)⟩ + 1 := by
    have hpe : popcountEntry b x = FourRussians.rank1 b ⟨x, hxb⟩ ⟨b, Nat.lt_succ_self b⟩ := by
      simp [popcountEntry, FourRussians.rank1_eq_popcount, Nat.mod_eq_of_lt hxb]
    rw [hpe, FourRussians.rank1_eq_sum_testBit, FourRussians.rank1_eq_sum_testBit,
      ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hlog_lt)]
    have hrest : ∑ i ∈ Finset.Ico (Nat.log 2 x + 1) b, (x.testBit i).toNat = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_Ico] at hi
        rw [htop_zero i (by omega) hi.2]
        rfl
    rw [Finset.sum_range_succ, hbt, hrest, Nat.add_zero]
    rfl
  rw [hpop, Nat.add_sub_cancel]
  exact select1Entry_rank1_of_testBit hxb hlog_lt hbt

theorem firstZeroSliceEntry_eq_select1 {b len x : ℕ} (hlen : len ≤ b) :
    firstZeroSliceEntry b len x =
      select1Entry b ((x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1)) 0 := by
  -- Define the `len`-bit complement `inv` of `x` and record its width and bit behavior.
  set inv := (x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1)
  have hinv_len : inv < 2 ^ len :=
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt x len)
      (Nat.sub_lt (Nat.two_pow_pos len) one_pos)
  have hinv_lt : inv < 2 ^ b := hinv_len.trans_le (Nat.pow_le_pow_right two_pos hlen)
  have hinv_tb : ∀ j < len, inv.testBit j = !x.testBit j := fun j hj => by
    simp [inv, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hj]
  let wLen : Fin (2 ^ len) := ⟨x % 2 ^ len, Nat.mod_lt _ (Nat.two_pow_pos len)⟩
  unfold firstZeroSliceEntry
  cases hs0 : FourRussians.select0 len wLen 0 with
  | none =>
    -- Every bit in `[0, len)` is `1`, so `inv = 0` and both sides return the sentinel `b`.
    have hnil : BitString.positions (fun i => !((BitString.equivFin len).symm wLen i)) = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (List.getElem?_eq_none_iff.mp hs0))
    have hall : ∀ j < len, x.testBit j = true := fun j hj => by
      have hnm : (⟨j, hj⟩ : Fin len) ∉ BitString.positions _ := hnil ▸ List.not_mem_nil
      simpa [BitString.mem_positions, BitString.equivFin_symm_apply, wLen,
        Nat.testBit_mod_two_pow, hj] using hnm
    have hinv0 : inv = 0 := Nat.eq_of_testBit_eq fun j => by
      by_cases hj : j < len
      · simp [hinv_tb j hj, hall j hj]
      · have hge := hinv_len.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hj))
        simp [Nat.testBit_lt_two_pow hge]
    simp only [Option.map_none, Option.getD_none, hinv0]
    exact (select1Entry_eq_of_ge_popcount (by simp [popcountEntry, FourRussians.popcount])).symm
  | some j₀ =>
    -- `j₀` is the least `0`-bit of `x`, hence the `0`-th `1`-bit of `inv`.
    have hj₀_false : x.testBit j₀.val = false := by
      simpa [wLen, Nat.testBit_mod_two_pow, j₀.isLt] using
        FourRussians.select0_sound len wLen 0 j₀ hs0
    have htb0 : inv.testBit j₀.val = true := by
      simp [hinv_tb j₀.val j₀.isLt, hj₀_false]
    have hrk0_len := FourRussians.rank0_select0 len wLen 0 j₀ hs0
    have hlt0 : FourRussians.rank1 b ⟨inv, hinv_lt⟩
        ⟨j₀.val, (j₀.isLt.trans_le hlen).trans (Nat.lt_succ_self b)⟩ = 0 := by
      rw [FourRussians.rank1_eq_sum_testBit]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i < j₀.val := Finset.mem_range.mp hi
      have hnil0 : (List.range j₀.val).filter (fun j => !wLen.val.testBit j) = [] :=
        List.length_eq_zero_iff.mp hrk0_len
      have hni : i ∉ (List.range j₀.val).filter (fun j => !wLen.val.testBit j) :=
        hnil0 ▸ List.not_mem_nil
      have hxi : x.testBit i = true := by
        simpa [List.mem_filter, List.mem_range, hij, wLen, Nat.testBit_mod_two_pow,
          hij.trans j₀.isLt] using hni
      simp [hinv_tb i (hij.trans j₀.isLt), hxi]
    simpa [hlt0] using
      (select1Entry_rank1_of_testBit hinv_lt (j₀.isLt.trans_le hlen) htb0).symm

end PureEntries

/-! ## Section 2: `FRTablesParams`, Regions, Validity, and `FRTablesRep` -/

/-- Eight-word runtime descriptor for precomputed Four-Russians lookup tables (`popcount`,
`select1`, and `findKick`) stored as contiguous `BitPackedArray`s under `base`. -/
structure FRTablesParams where
  /-- Base address of the Four-Russians allocation. -/
  base : ℕ
  /-- Word offset of `popcountTab` (`powB` entries of width `b`). -/
  offPop : ℕ
  /-- Word offset of `select1Tab` (`powB * b` entries of width `b`). -/
  offSel : ℕ
  /-- Word offset of `findKickTab` (`powBHalf * b * b` entries of width `b`). -/
  offKick : ℕ
  /-- Four-Russians block width `b` (`2 ≤ b`, `4 * b < w`). -/
  b : ℕ
  /-- Precomputed `2 ^ b`. -/
  powB : ℕ
  /-- Precomputed `2 ^ (b / 2)`. -/
  powBHalf : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Explicit 8-word encoding of `FRTablesParams`. -/
word_enc_structure frTablesParamsWords : FRTablesParams where
  base : wordWords,
  offPop : wordWords,
  offSel : wordWords,
  offKick : wordWords,
  b : wordWords,
  powB : wordWords,
  powBHalf : wordWords,
  w : wordWords

/-- Memory region `[base + offPop, + packedWords powB b w)` owned by `popcountTab`. -/
@[expose, region_simps] def FRTablesParams.popRegion (p : FRTablesParams) : Set ℕ :=
  Set.Ico (p.base + p.offPop) (p.base + p.offPop + packedWords p.powB p.b p.w)

/-- Memory region `[base + offSel, + packedWords (powB * b) b w)` owned by `select1Tab`. -/
@[expose, region_simps] def FRTablesParams.selRegion (p : FRTablesParams) : Set ℕ :=
  Set.Ico (p.base + p.offSel) (p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w)

/-- Memory region `[base + offKick, + packedWords (powBHalf * b * b) b w)` owned by
`findKickTab`. -/
@[expose, region_simps] def FRTablesParams.kickRegion (p : FRTablesParams) : Set ℕ :=
  Set.Ico (p.base + p.offKick)
    (p.base + p.offKick + packedWords (p.powBHalf * p.b * p.b) p.b p.w)

/-- Union of the three Four-Russians lookup table regions. -/
@[expose, region_simps] def FRTablesParams.allRegion (p : FRTablesParams) : Set ℕ :=
  p.popRegion ∪ p.selRegion ∪ p.kickRegion

/-- Validity of `FRTablesParams` against `frontier`: block size `2 ≤ b` with `4 * b < w`,
matching powers of two, frontier bounds, and pairwise disjointness of the 3 table regions. -/
structure FRTablesParams.Valid (p : FRTablesParams) (frontier : ℕ) : Prop where
  /-- Block width is at least `2`. -/
  two_le_b : 2 ≤ p.b
  /-- Four blocks strictly fit in one machine word. -/
  four_b_lt_w : 4 * p.b < p.w
  /-- `powB` equals `2 ^ b`. -/
  powB_eq : p.powB = 2 ^ p.b
  /-- `powBHalf` equals `2 ^ (b / 2)`. -/
  powBHalf_eq : p.powBHalf = 2 ^ (p.b / 2)
  /-- `popcountTab` lies below `frontier`. -/
  pop_in_bounds : p.base + p.offPop + packedWords p.powB p.b p.w ≤ frontier
  /-- `select1Tab` lies below `frontier`. -/
  sel_in_bounds : p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w ≤ frontier
  /-- `findKickTab` lies below `frontier`. -/
  kick_in_bounds : p.base + p.offKick + packedWords (p.powBHalf * p.b * p.b) p.b p.w ≤ frontier
  /-- `popcountTab` and `select1Tab` do not overlap. -/
  disj_pop_sel : DisjointIntervals (p.base + p.offPop)
    (p.base + p.offPop + packedWords p.powB p.b p.w)
    (p.base + p.offSel) (p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w)
  /-- `popcountTab` and `findKickTab` do not overlap. -/
  disj_pop_kick : DisjointIntervals (p.base + p.offPop)
    (p.base + p.offPop + packedWords p.powB p.b p.w)
    (p.base + p.offKick)
    (p.base + p.offKick + packedWords (p.powBHalf * p.b * p.b) p.b p.w)
  /-- `select1Tab` and `findKickTab` do not overlap. -/
  disj_sel_kick : DisjointIntervals (p.base + p.offSel)
    (p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w)
    (p.base + p.offKick)
    (p.base + p.offKick + packedWords (p.powBHalf * p.b * p.b) p.b p.w)

section ValidArith

variable {p : FRTablesParams} {frontier : ℕ}

/-- Block width `p.b` is positive. -/
theorem FRTablesParams.Valid.b_pos (hv : p.Valid frontier) : 0 < p.b := by
  have := hv.two_le_b
  omega

/-- Machine word width `p.w` is positive. -/
theorem FRTablesParams.Valid.w_pos (hv : p.Valid frontier) : 0 < p.w := by
  have := hv.two_le_b
  have := hv.four_b_lt_w
  omega

/-- Block width `p.b` fits inside a machine word `p.w`. -/
theorem FRTablesParams.Valid.b_le_w (hv : p.Valid frontier) : p.b ≤ p.w := by
  have := hv.four_b_lt_w
  omega

/-- The `select1Tab` entry count `p.powB * p.b` fits in a machine word. -/
theorem FRTablesParams.Valid.powB_mul_b_lt (hv : p.Valid frontier) :
    p.powB * p.b < 2 ^ p.w := by
  have := hv.two_le_b
  have := hv.four_b_lt_w
  rw [hv.powB_eq]
  have : p.b < 2 ^ p.b := Nat.lt_two_pow_self
  nat_log

/-- The `findKickTab` iteration count `p.powBHalf * p.b * p.b * p.b` fits in a machine word. -/
theorem FRTablesParams.Valid.powBHalf_mul_cube_lt (hv : p.Valid frontier) :
    p.powBHalf * p.b * p.b * p.b < 2 ^ p.w := by
  have := hv.two_le_b
  have := hv.four_b_lt_w
  rw [hv.powBHalf_eq]
  have : p.b < 2 ^ p.b := Nat.lt_two_pow_self
  nat_log

/-- A single `p.b`-bit table entry value fits strictly below `2 ^ p.w`. -/
theorem FRTablesParams.Valid.two_pow_b_lt_two_pow_w (hv : p.Valid frontier) :
    2 ^ p.b < 2 ^ p.w := by
  have := hv.two_le_b
  have := hv.four_b_lt_w
  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

/-- `FRTablesParams.Valid` is monotone in the memory frontier. -/
theorem FRTablesParams.Valid.mono (hv : p.Valid frontier) {f' : ℕ} (hle : frontier ≤ f') :
    p.Valid f' :=
  ⟨hv.two_le_b, hv.four_b_lt_w, hv.powB_eq, hv.powBHalf_eq,
    hv.pop_in_bounds.trans hle, hv.sel_in_bounds.trans hle, hv.kick_in_bounds.trans hle,
    hv.disj_pop_sel, hv.disj_pop_kick, hv.disj_sel_kick⟩

end ValidArith

/-- Representation invariant asserting that `mem` stores exact `popcount`, `select1`, and
`findKick` lookup tables under `p`. -/
structure FRTablesRep (p : FRTablesParams) (mem : ℕ → ℕ) : Prop where
  /-- `popcountTab` agrees with `popcountEntry`. -/
  pop_eq : ∀ x < p.powB, readPacked (p.base + p.offPop) p.b p.w mem x = popcountEntry p.b x
  /-- `select1Tab` agrees with `select1Entry`. -/
  sel_eq : ∀ x < p.powB, ∀ k < p.b,
    readPacked (p.base + p.offSel) p.b p.w mem (x * p.b + k) = select1Entry p.b x k
  /-- `findKickTab` agrees with `findKickPure`. -/
  kick_eq : ∀ word < p.powBHalf, ∀ bS < p.b, ∀ thr < p.b,
    readPacked (p.base + p.offKick) p.b p.w mem ((word * p.b + bS) * p.b + thr) =
      findKickPure p.b word bS thr

/-- Select-table index bound `x * p.b + k < p.powB * p.b`. -/
theorem FRTablesParams.selIdx_lt (p : FRTablesParams) {x k : ℕ}
    (hx : x < p.powB) (hk : k < p.b) : x * p.b + k < p.powB * p.b := by
  rw [Nat.mul_comm x p.b]
  exact Nat.mul_add_lt_mul_of_lt_of_lt hx hk

/-- Kick-table index bound `(word * p.b + bS) * p.b + thr < p.powBHalf * p.b * p.b`. -/
theorem FRTablesParams.kickIdx_lt (p : FRTablesParams) {word bS thr : ℕ}
    (hwd : word < p.powBHalf) (hbS : bS < p.b) (hthr : thr < p.b) :
    (word * p.b + bS) * p.b + thr < p.powBHalf * p.b * p.b := by
  have h1 : word * p.b + bS < p.powBHalf * p.b := by
    rw [Nat.mul_comm word p.b]
    exact Nat.mul_add_lt_mul_of_lt_of_lt hwd hbS
  rw [Nat.mul_comm (word * p.b + bS) p.b]
  exact Nat.mul_add_lt_mul_of_lt_of_lt h1 hthr

/-- `FRTablesRep` depends only on words in `p.allRegion`. -/
theorem FRTablesRep.congr {p : FRTablesParams} {m₁ m₂ : ℕ → ℕ}
    (hp : 0 < p.w) (h : FRTablesRep p m₁) (heq : ∀ a ∈ p.allRegion, m₁ a = m₂ a) :
    FRTablesRep p m₂ := by
  refine ⟨fun x hx => ?_, fun x hx k hk => ?_, fun word hw bS hbS thr hthr => ?_⟩
  · rw [← h.pop_eq x hx]
    exact readPacked_congr hp (fun a ha => (heq a (Or.inl (Or.inl ha))).symm) hx
  · rw [← h.sel_eq x hx k hk]
    exact readPacked_congr hp (fun a ha => (heq a (Or.inl (Or.inr ha))).symm) (p.selIdx_lt hx hk)
  · rw [← h.kick_eq word hw bS hbS thr hthr]
    exact readPacked_congr hp (fun a ha => (heq a (Or.inr ha)).symm) (p.kickIdx_lt hw hbS hthr)

end Cslib.DataStructure.Dictionary.WordRAM.FourRussians

end
