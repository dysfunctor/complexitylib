/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Pop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Level-1 Root Storage Forest: Amortized Swap-with-Last Deletion

Word-RAM realization step extending `...RootStorage.Query` toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)).

## Main definitions

* `RootStorage.rootDeleteGenProg`: parameter-free (`¬ReadsWidth`) `O(1)`-amortized level-1 root
  swap-with-last deletion program (`⟨1, qDel, vDel⟩` on hit, `⟨0, 0, 0⟩` on miss).

## Main results

* `RootStorage.rootDeleteGenProg_framedTriple`, `RootStorage.realizes_rootDeleteGen`:
  amortized `Memory.FramedTriple` (`cost ≤ 36 * fe.slabSize + 852`, `memoryCost` potential
  bound `+ 1044`) and `Realizes .exact` certificates, lifting the `memoryCost` bounds to
  `O(memoryCost + 1)` native Word-RAM instructions via `realizes_rootDeleteGen`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool Finset

/-! ## Section 1: Abstract `ValidRootSlice` Update and Deletion Preservation -/

section SliceVars
variable {U V n R p_min q_min p_max q_max insCount u₁ : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
  {sl sl' : BTreeSlice} {mapFn : ℕ → Option ℕ}

private theorem validRootSlice_step {mapFn' : ℕ → Option ℕ}
    {op : ℕ → ℕ → ℕ → BTreeSlice → BTreeSlice}
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * (canonicalSchedule h).tableCap 1)
    (hv : ValidRootSlice (canonicalSchedule h) insCount sl mapFn) (hsl' : sl' = op
      (rootSliceEnv fe u₁).fpBits (rootSliceEnv fe u₁).valLaneBits (rootSliceEnv fe u₁).tMin sl)
    (hempty : sl.alloc = 0 → mapFn = (fun _ => none) → op (rootBTreeFpBits (canonicalSchedule h))
      (rootBTreeValLaneBits (canonicalSchedule h)) (rootBTreeTMin (canonicalSchedule h)) sl = sl ∧
      mapFn' = fun _ => none)
    (hsub : ∀ {T : BTreeTree}, 1 ≤ sl.alloc → T.rootIdx = sl.root →
      let S := canonicalSchedule h
      T.height ≤ hMaxBTree → 2 * rootBTreeTMin S < 2 ^ (rootBTreeFpBits S + 2) →
      8 ≤ rootBTreeTMin S → ValidSubtree true (rootBTreeFpBits S) (rootBTreeValLaneBits S)
        (rootBTreeTMin S) sl.alloc sl.nodes 0 (2 ^ rootBTreeFpBits S - 1) mapFn T →
      ∃ T', let sl'' := op (rootBTreeFpBits S) (rootBTreeValLaneBits S) (rootBTreeTMin S) sl
        sl''.alloc = sl.alloc ∧ T'.rootIdx = sl''.root ∧ T'.potential (rootBTreeTMin S) ≤
          T.potential (rootBTreeTMin S) ∧ ValidSubtree true (rootBTreeFpBits S)
          (rootBTreeValLaneBits S) (rootBTreeTMin S) sl''.alloc sl''.nodes 0
          (2 ^ rootBTreeFpBits S - 1) mapFn' T') :
    ValidRootSlice (canonicalSchedule h) insCount sl' mapFn' := by
  rw [hsl', (hfe ▸ rfl : (rootSliceEnv fe u₁).fpBits = rootBTreeFpBits (canonicalSchedule h)),
    (hfe ▸ rfl : (rootSliceEnv fe u₁).valLaneBits = rootBTreeValLaneBits (canonicalSchedule h)),
    (hfe ▸ rfl : (rootSliceEnv fe u₁).tMin = rootBTreeTMin (canonicalSchedule h))]
  obtain ⟨h8, -, -, -, -, -, -, hkey_lt, -, -, -, -, -⟩ :=
    canonical_rootBTree_bounds (w := U) h Nat.lt_two_pow_self.le
  change 8 ≤ rootBTreeTMin (canonicalSchedule h) at h8
  change 2 * rootBTreeTMin (canonicalSchedule h) <
    2 ^ (rootBTreeFpBits (canonicalSchedule h) + 2) at hkey_lt
  obtain ⟨_, ⟨h0, rfl⟩ | ⟨ha_pos, T, hrt, hht_lt, hpot, hT⟩⟩ := hv.alloc_and_height_lt h hins
  · obtain ⟨hop, hmp⟩ := hempty h0 rfl
    rw [hop, hmp]
    exact Or.inl ⟨h0, rfl⟩
  · obtain ⟨T', ha_eq, hrt', hpot', hT'⟩ := hsub ha_pos hrt hht_lt.le hkey_lt h8 hT
    refine Or.inr ⟨ha_eq ▸ ha_pos, T', hrt', ?_, hT'⟩
    rw [ha_eq]
    omega

private theorem validRootSlice_update_spec {q newVal : ℕ}
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * (canonicalSchedule h).tableCap 1)
    (hv : ValidRootSlice (canonicalSchedule h) insCount sl mapFn)
    (hq : q < 2 ^ (rootSliceEnv fe u₁).fpBits)
    (hval : newVal < 2 ^ (rootSliceEnv fe u₁).valLaneBits)
    (hsl' : sl' = btreeUpdate (rootSliceEnv fe u₁).fpBits (rootSliceEnv fe u₁).valLaneBits
      (rootSliceEnv fe u₁).tMin sl q newVal) : ValidRootSlice (canonicalSchedule h) insCount sl'
      (if (mapFn q).isSome then Function.update mapFn q (some newVal) else mapFn) :=
  validRootSlice_step (u₁ := u₁) (op := fun a b c s => btreeUpdate a b c s q newVal) hfe hins hv
    hsl' (fun h0 hm => ⟨by
      unfold btreeUpdate
      rw [ite_eq_left h0], by
      rw [hm]
      rfl⟩)
    (fun {T} ha hrt hht hkey _ hT => by
      obtain ⟨ha_eq, T', hrt', _, hpot', hT'⟩ := btreeUpdate_subtree_spec (by omega) hkey ha hrt hT
        hht (congrArg RootForestEnv.fpBits hfe ▸ show q < 2 ^ fe.fpBits from hq)
        (congrArg RootForestEnv.valLaneBits hfe ▸ show newVal < 2 ^ fe.valLaneBits from hval)
      exact ⟨T', ha_eq, hrt', hpot', hT'⟩)

private theorem validRootSlice_delete_spec {q : ℕ}
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * (canonicalSchedule h).tableCap 1)
    (hv : ValidRootSlice (canonicalSchedule h) insCount sl mapFn)
    (hq : q < 2 ^ (rootSliceEnv fe u₁).fpBits) (hsl' : sl' = btreeDelete
      (rootSliceEnv fe u₁).fpBits (rootSliceEnv fe u₁).valLaneBits (rootSliceEnv fe u₁).tMin sl q) :
    ValidRootSlice (canonicalSchedule h) insCount sl' (Function.update mapFn q none) :=
  validRootSlice_step (u₁ := u₁) (op := fun a b c s => btreeDelete a b c s q) hfe hins hv hsl'
    (fun h0 hm => ⟨by
      unfold btreeDelete
      rw [ite_eq_left h0], funext fun x => hm ▸
      if hx : x = q then hx ▸ Function.update_self .. else Function.update_of_ne hx _ _⟩)
    (fun {T} ha hrt hht hkey _ hT => by
      obtain ⟨ha_eq, T', hrt', _, hpot', hT'⟩ := btreeDelete_subtree_spec (by omega) hkey ha hrt hT
        hht (congrArg RootForestEnv.fpBits hfe ▸ show q < 2 ^ fe.fpBits from hq)
      exact ⟨T', ha_eq, hrt', hpot', hT'⟩)

end SliceVars

/-! ## Section 2: Slot Access, Middle Slot Swap, and Hit-Branch Subroutines -/

private abbrev forestRegion (fe : RootForestEnv) (totalBits w : ℕ) : Set ℕ :=
  Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)

private theorem rootCountsOf_eq_of {fe : RootForestEnv} {mem : ℕ → ℕ} {u : ℕ}
    (hu : u < fe.numRoots) : rootCountsOf fe mem u = readRootCount fe mem u := ite_eq_left hu

private abbrev forestDisj (fe : RootForestEnv) (w : ℕ) (mem₁ mem₂ : ℕ → ℕ) : Prop :=
  ∀ off width, (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
    readBitsAt fe.streamBase off width w mem₂ = readBitsAt fe.streamBase off width w mem₁

private theorem rootSlot_bitAccess_facts {w totalBits V u₁ idx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hu : u₁ < fe.numRoots)
    (hidx : idx < fe.tableCap1) :
    rootKeySlotOff fe u₁ idx + fe.fpBits ≤ rootQuotArrOff fe ∧
    rootKeySlotOff fe u₁ idx + fe.fpBits < totalBits ∧
    rootQuotSlotOff fe u₁ idx + fe.quot1Bits ≤ rootPoolOff fe ∧
    rootQuotSlotOff fe u₁ idx + fe.quot1Bits < totalBits ∧
    BitAccessPre fe.w ⟨fe.streamBase, rootKeySlotOff fe u₁ idx, fe.fpBits, fe.w⟩ s ∧
    BitAccessPre fe.w ⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩ s ∧
    Fits fe.w (rootKeySlotOff fe u₁ idx) ∧ Fits fe.w (rootQuotSlotOff fe u₁ idx) ∧
    Fits fe.w fe.fpBits ∧ Fits fe.w fe.quot1Bits := by
  have har := rootForestEnvValid_arith hv
  have hlt : u₁ * fe.tableCap1 + idx < fe.numRoots * fe.tableCap1 := by stride_omega
  have hmk := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.fpBits) hlt
  have hmq := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.quot1Bits) hlt
  have hk_lt : rootKeySlotOff fe u₁ idx + fe.fpBits < totalBits := by
    wram_omega [hmk, hv.forestEnd_lt_totalBits]
  have hq_lt : rootQuotSlotOff fe u₁ idx + fe.quot1Bits < totalBits := by
    wram_omega [hmq, hv.forestEnd_lt_totalBits]
  have hnm := hv.nodeMetaBits_le
  rcases hv.w_eq with rfl
  have hfp_le : fe.fpBits ≤ fe.w := by omega
  have hw_pos : 0 < fe.w := Nat.lt_of_lt_of_le (by decide) hv.w_ge
  have hk_tot := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk_lt
  have hq_tot := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hq_lt
  exact ⟨by wram_omega [hmk], hk_lt, by wram_omega [hmq], hq_lt, ⟨totalBits, rfl, hw_pos, hfp_le,
    hk_tot, hv.frontier_le⟩, ⟨totalBits, rfl, hw_pos, hv.quot1Bits_le, hq_tot, hv.frontier_le⟩,
    hk_tot.trans_le hv.totalBits_le_pow, hq_tot.trans_le hv.totalBits_le_pow,
    hfp_le.trans_lt har.1, hv.quot1Bits_le.trans_lt har.1⟩

private theorem validRootSlice_toBTreeSliceRep {U V n R p_min q_min p_max q_max insCount : ℕ}
    (u₁ : ℕ) {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ}
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * fe.tableCap1)
    (hsl : ValidRootSlice (canonicalSchedule h) insCount sl mapFn) :
    BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice sl mapFn := by
  have hse_eq : rootSliceEnv fe u₁ =
      rootBTreeEnv (canonicalSchedule h) fe.w fe.streamBase (rootSliceOff fe u₁) := by
    dsimp only [rootSliceEnv]
    rw [hfe]
    rfl
  have htc : fe.tableCap1 = (canonicalSchedule h).tableCap 1 := congrArg RootForestEnv.tableCap1 hfe
  have hns : fe.nSlice = rootBTreeNSlice (canonicalSchedule h) := congrArg RootForestEnv.nSlice hfe
  obtain ⟨_, hbrep⟩ := hsl.toBTreeSliceRep h (w := fe.w) (streamBase := fe.streamBase)
    (sliceBitOff := rootSliceOff fe u₁) (htc ▸ hins)
  rw [← hns, ← hse_eq] at hbrep
  exact hbrep

private theorem slice_disj_forest {fe : RootForestEnv} {w u₁ : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hu : u₁ < fe.numRoots) (hdis : ∀ off width, (off + width ≤ rootSliceOff fe u₁ ∨
      rootSliceOff fe u₁ + oneSliceBits fe ≤ off) → readBitsAt fe.streamBase off width w mem₂ =
      readBitsAt fe.streamBase off width w mem₁) : forestDisj fe w mem₁ mem₂ := fun _ _ hd =>
  hdis _ _ (hd.elim (fun h1 => Or.inl (by wram_omega [h1])) (fun h2 => Or.inr (by
    have := Nat.succ_mul u₁ (oneSliceBits fe) ▸ Nat.mul_le_mul_right (oneSliceBits fe) hu
    wram_omega [h2, this])))

private theorem pool_disj_forest {fe : RootForestEnv} {w : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hdis : ∀ off width, (off + width ≤ rootPoolOff fe ∨ rootPoolValOff fe +
      poolValBits (rootPoolEnv fe) ≤ off) → readBitsAt fe.streamBase off width w mem₂ =
      readBitsAt fe.streamBase off width w mem₁) : forestDisj fe w mem₁ mem₂ := fun _ _ hd =>
  hdis _ _ (hd.elim (fun h1 => Or.inl (by wram_omega [h1])) (fun h2 => Or.inr (by
    dsimp only [poolValBits, rootPoolEnv]
    wram_omega [h2])))

private theorem slice_disj_pool_pot {V w u₁ : ℕ} {fe : RootForestEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem₁ mem₂ : ℕ → ℕ} (hew : w = fe.w) (hu : u₁ < fe.numRoots)
    (hdis : ∀ off width, (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ +
      oneSliceBits fe ≤ off) → readBitsAt fe.streamBase off width w mem₂ = readBitsAt fe.streamBase
      off width w mem₁) (hpool : RootPoolRep V (rootPoolEnv fe) counts vals mem₁) :
    RootPoolRep V (rootPoolEnv fe) counts vals mem₂ ∧
    rootPoolPot (rootPoolEnv fe) counts mem₂ = rootPoolPot (rootPoolEnv fe) counts mem₁ := by
  have hmul := Nat.succ_mul u₁ (oneSliceBits fe) ▸ Nat.mul_le_mul_right _ hu
  have hp {off width : ℕ} (ho : rootPoolOff fe ≤ off) :=
    hew ▸ hdis off width (Or.inr (by wram_omega [ho, hmul]))
  exact ⟨hpool.congr (fun _ _ => hp (by
      dsimp only [readDirField, rootPoolEnv]
      wram_omega))
    (fun _ _ => hp (by
      dsimp only [readPoolSlot, rootPoolEnv]
      wram_omega)),
    Finset.sum_congr rfl fun u _ => congrArg (rootSlabPot fe.slabSize (counts u)) (hp (by
      dsimp only [readDirField, rootPoolEnv]
      wram_omega))⟩

private def writeKeyQuotProg (fe : RootForestEnv) (u₁ idx k q : ℕ) : Memory.Prog Unit := do
  writeBitsAtGenProg (⟨fe.streamBase, rootKeySlotOff fe u₁ idx, fe.fpBits, fe.w⟩, k)
  writeBitsAtGenProg (⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩, q)

private theorem writeRootKeyQuot_framedTriple {w totalBits V u₁ idx k q : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1) (hk : k < 2 ^ fe.fpBits)
    (hq : q < 2 ^ fe.quot1Bits) : Memory.FramedTriple w s (writeKeyQuotProg fe u₁ idx k q) 8
      (forestRegion fe totalBits w) fun _ t => Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      readRootKey fe t.mem u₁ idx = k ∧ readRootQuot fe t.mem u₁ idx = q ∧ (∀ u' < fe.numRoots,
        ∀ i' < fe.tableCap1, ¬(u' = u₁ ∧ i' = idx) → readRootKey fe t.mem u' i' = readRootKey fe
        s.mem u' i' ∧ readRootQuot fe t.mem u' i' = readRootQuot fe s.mem u' i') ∧ (∀ off width,
        (off + width ≤ rootKeyArrOff fe ∨ rootPoolOff fe ≤ off) → readBitsAt fe.streamBase off
        width w t.mem = readBitsAt fe.streamBase off width w s.mem) := by
  have hf := rootSlot_bitAccess_facts hv hu hidx
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hv.w_ge
  have hfp_le : fe.fpBits ≤ w := by
    have := hv.nodeMetaBits_le
    omega
  rcases hv.w_eq with rfl
  let aK : BitAccess := ⟨fe.streamBase, rootKeySlotOff fe u₁ idx, fe.fpBits, fe.w⟩
  let aQ : BitAccess := ⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩
  let s1 : Memory.State :=
    { mem := writeBitsAt fe.streamBase (rootKeySlotOff fe u₁ idx) fe.fpBits fe.w s.mem k
      frontier := s.frontier }
  have hwk := writeBitsAtGenProg_framedTriple (totalBits := totalBits) (a := aK) rfl hfp_le
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hf.2.1) hwf hv.frontier_le (val := k)
  have hwf1 : Memory.WellFormed fe.w s1 := hwf.writeBitsAt hfp_le k
  have hwq := writeBitsAtGenProg_framedTriple (totalBits := totalBits) (s := s1) (a := aQ) rfl
    hv.quot1Bits_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hf.2.2.2.1) hwf1 hv.frontier_le
    (val := q)
  have hseq : Memory.FramedTriple aK.wordBits s (writeKeyQuotProg fe u₁ idx k q) 8 _
      (fun _ t => t =
        { mem := writeBitsAt aQ.base aQ.bitPos aQ.width aQ.wordBits s1.mem q
          frontier := s1.frontier }) :=
    hwk.seq (c₂ := 4) Set.Subset.rfl (by
      rw [(framedTriple_iff_realization.mp hwk).2.2.2]
      exact hwq)
  refine hseq.mono le_rfl fun _ t ht => ?_
  subst ht
  have hdk (off width : ℕ) (hd : off + width ≤ rootKeySlotOff fe u₁ idx ∨
      rootKeySlotOff fe u₁ idx + fe.fpBits ≤ off) : readBitsAt fe.streamBase off width fe.w s1.mem =
      readBitsAt fe.streamBase off width fe.w s.mem :=
    readBitsAt_writeBitsAt_of_disjoint hw_pos hd.symm s.mem k
  have hdq (off width : ℕ) (hd : off + width ≤ rootQuotSlotOff fe u₁ idx ∨
      rootQuotSlotOff fe u₁ idx + fe.quot1Bits ≤ off) : readBitsAt fe.streamBase off width fe.w
      (writeBitsAt fe.streamBase (rootQuotSlotOff fe u₁ idx) fe.quot1Bits fe.w s1.mem q) =
      readBitsAt fe.streamBase off width fe.w s1.mem :=
    readBitsAt_writeBitsAt_of_disjoint hw_pos hd.symm s1.mem q
  refine ⟨hwf1.writeBitsAt hv.quot1Bits_le q, rfl, (hdq _ _ (Or.inl (by wram_omega
    [hf.1]))).trans (readBitsAt_writeBitsAt_self _ _ _ _ _ hk),
    readBitsAt_writeBitsAt_self _ _ _ _ _ hq, fun u' hu' i' hi' hne => ?_, fun off width hd => ?_⟩
  · have hlt_u : u' * fe.tableCap1 + i' < fe.numRoots * fe.tableCap1 :=
      (Nat.add_lt_add_left hi' _).trans_le (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ hu')
    have hmk' := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.fpBits) hlt_u
    have hmq' := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.quot1Bits) hlt_u
    have hne_slot : u' * fe.tableCap1 + i' ≠ u₁ * fe.tableCap1 + idx :=
      if h : u' = u₁ then by
        subst h
        omega
      else by stride_omega
    have hmul_disj {b s : ℕ} : b + (u' * fe.tableCap1 + i') * s + s ≤
        b + (u₁ * fe.tableCap1 + idx) * s ∨ b + (u₁ * fe.tableCap1 + idx) * s + s ≤
        b + (u' * fe.tableCap1 + i') * s :=
      let f {x y : ℕ} (h : x < y) : b + x * s + s ≤ b + y * s := (Nat.add_assoc ..).symm ▸
        Nat.add_le_add_left (Nat.succ_mul _ s ▸ Nat.mul_le_mul_right s h) b
      (lt_or_gt_of_ne hne_slot).imp f f
    exact ⟨(hdq _ _ (Or.inl (by wram_omega [hf.1, hmk']))).trans (hdk _ _ hmul_disj),
      (hdq _ _ hmul_disj).trans (hdk _ _ (Or.inr (by wram_omega [hf.1, hmq'])))⟩
  · exact (hdq _ _ (hd.elim (fun _ => Or.inl (by wram_omega)) (fun _ => Or.inr (by wram_omega
      [hf.2.2.1])))).trans (hdk _ _ (hd.elim (fun _ => Or.inl (by wram_omega)) (fun _ => Or.inr
      (by wram_omega [hf.1]))))

private structure RootDeleteSwapMidArgs where
  rootIdx : ℕ
  idx : ℕ
  lastIdx : ℕ
  vLast : ℕ
  deriving DecidableEq

private word_enc_structure encRootDeleteSwapMidArgs : RootDeleteSwapMidArgs where
  rootIdx : wordWords, idx : wordWords, lastIdx : wordWords, vLast : wordWords

private instance : WordEncoding RootDeleteSwapMidArgs := ⟨4, encRootDeleteSwapMidArgs⟩

private def rootDeleteSwapMidGenProg : RootForestEnv × RootDeleteSwapMidArgs → Memory.Prog ℕ
  | (fe, args) => do
    let pe ← mkRootPoolEnvGenProg fe
    let vDel ← poolReadValGenProg (pe, (args.rootIdx, args.idx))
    poolWriteValGenProg (pe, (args.rootIdx, (args.idx, args.vLast)))
    let kLast ← readBitsAtGenProg ⟨fe.streamBase, rootKeySlotOff fe args.rootIdx args.lastIdx,
      fe.fpBits, fe.w⟩
    let qLast ← readBitsAtGenProg ⟨fe.streamBase, rootQuotSlotOff fe args.rootIdx args.lastIdx,
      fe.quot1Bits, fe.w⟩
    writeBitsAtGenProg (⟨fe.streamBase, rootKeySlotOff fe args.rootIdx args.idx, fe.fpBits,
      fe.w⟩, kLast)
    writeBitsAtGenProg (⟨fe.streamBase, rootQuotSlotOff fe args.rootIdx args.idx, fe.quot1Bits,
      fe.w⟩, qLast)
    let se ← mkRootSliceEnvGenProg (fe, args.rootIdx)
    btreeUpdateGenProg (se, (kLast, args.idx))
    pure vDel

private def RootDeleteSwapMidPre (w : ℕ) :
    RootForestEnv × RootDeleteSwapMidArgs → Memory.State → Prop
  | (fe, args), s => ∃ U V n R p_min q_min p_max q_max totalBits counts vals mapFn,
      ∃ (h : ValidRegime U V n R p_min q_min p_max q_max), RootForestEnvValid w totalBits V fe s ∧
        fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff ∧ RootPoolRep V
        (rootPoolEnv fe) counts vals s.mem ∧ args.rootIdx < fe.numRoots ∧ args.idx < args.lastIdx ∧
        args.lastIdx < fe.tableCap1 ∧ counts args.rootIdx = args.lastIdx ∧ args.vLast < V ∧
        readRootKey fe s.mem args.rootIdx args.lastIdx < 2 ^ fe.fpBits ∧ readRootQuot fe s.mem
        args.rootIdx args.lastIdx < 2 ^ fe.quot1Bits ∧ readRootInsCount fe s.mem args.rootIdx ≤
        2 * fe.tableCap1 ∧ ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem
        args.rootIdx) (extractBTreeSlice (rootSliceEnv fe args.rootIdx) fe.nSlice s.mem) mapFn

section SwapVars
variable {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}

private structure SwapMidPrefixOut (V w totalBits u₁ idx lastIdx vLast : ℕ) (fe : RootForestEnv)
    (counts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mapFn : ℕ → Option ℕ) (s s1 s2 : Memory.State) : Prop where
  hpv_ft : Memory.FramedTriple w s (poolWriteValGenProg (rootPoolEnv fe, (u₁, (idx, vLast)))) 8
    (forestRegion fe totalBits w) (fun _ t => t = s1)
  hkq_ft : Memory.FramedTriple w s1 (writeKeyQuotProg fe u₁ idx (readRootKey fe s.mem u₁ lastIdx)
    (readRootQuot fe s.mem u₁ lastIdx)) 8 (forestRegion fe totalBits w) (fun _ t => t = s2)
  hv1 : RootForestEnvValid w totalBits V fe s1
  hv2 : RootForestEnvValid w totalBits V fe s2
  hwf2 : Memory.WellFormed w s2
  hfr2 : s2.frontier = s.frontier
  hpool2 : RootPoolRep V (rootPoolEnv fe) counts (Function.update vals u₁ (Function.update (vals u₁)
    idx vLast)) s2.mem
  hpot2 : rootPoolPot (rootPoolEnv fe) counts s2.mem = rootPoolPot (rootPoolEnv fe) counts s.mem
  hcnt2 : rootCountsOf fe s2.mem = rootCountsOf fe s.mem
  hhdr2 : ∀ u < fe.numRoots, readRootCount fe s2.mem u = readRootCount fe s.mem u ∧
    readRootInsCount fe s2.mem u = readRootInsCount fe s.mem u
  hk1 : readRootKey fe s1.mem u₁ lastIdx = readRootKey fe s.mem u₁ lastIdx
  hq1 : readRootQuot fe s1.mem u₁ lastIdx = readRootQuot fe s.mem u₁ lastIdx
  hk2 : readRootKey fe s2.mem u₁ idx = readRootKey fe s.mem u₁ lastIdx
  hq2 : readRootQuot fe s2.mem u₁ idx = readRootQuot fe s.mem u₁ lastIdx
  hkq2_oth : ∀ u < fe.numRoots, ∀ i < fe.tableCap1, ¬(u = u₁ ∧ i = idx) → readRootKey fe s2.mem
    u i = readRootKey fe s.mem u i ∧ readRootQuot fe s2.mem u i = readRootQuot fe s.mem u i
  hsl2_all : ∀ u < fe.numRoots, extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s2.mem =
    extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem
  hbrep2 : BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice (extractBTreeSlice (rootSliceEnv fe u₁)
    fe.nSlice s2.mem) mapFn
  hdis2 : forestDisj fe w s.mem s2.mem

private theorem swapMid_prefix_pool {totalBits V w u₁ idx vLast : ℕ} {fe : RootForestEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s s1 s2 : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hpool1 : RootPoolRep V (rootPoolEnv fe)
      counts (Function.update vals u₁ (Function.update (vals u₁) idx vLast)) s1.mem)
    (hdis1 : ∀ off width, (off + width ≤ (rootPoolEnv fe).valPoolBitOff ∨
      (rootPoolEnv fe).valPoolBitOff + poolValBits (rootPoolEnv fe) ≤ off) →
      readBitsAt (rootPoolEnv fe).streamBase off width w s1.mem =
      readBitsAt (rootPoolEnv fe).streamBase off width w s.mem)
    (hdis2 : ∀ off width, (off + width ≤ rootKeyArrOff fe ∨ rootPoolOff fe ≤ off) →
      readBitsAt fe.streamBase off width w s2.mem =
      readBitsAt fe.streamBase off width w s1.mem) :
    RootPoolRep V (rootPoolEnv fe) counts (Function.update vals u₁ (Function.update (vals u₁) idx
      vLast)) s2.mem ∧ rootPoolPot (rootPoolEnv fe) counts s2.mem =
      rootPoolPot (rootPoolEnv fe) counts s.mem := by
  have hdis2_p {off width : ℕ} (ho : rootPoolOff fe ≤ off) :=
    hv.w_eq ▸ hdis2 off width (Or.inr ho)
  refine ⟨hpool1.congr (fun _ _ => hdis2_p (by
      dsimp only [readDirField, rootPoolEnv]
      exact Nat.le_add_right _ _))
    (fun _ _ => hdis2_p (by
      dsimp only [readPoolSlot, rootPoolEnv]
      wram_omega)), Finset.sum_congr rfl fun u hu' => by
    dsimp only [rootPoolEnv] at hu'
    have _ := Finset.mem_range.mp hu'
    have hm : (2 + u) * fe.ptrBits + fe.ptrBits ≤ rootPoolDirFieldsOf fe * fe.ptrBits := by
      dsimp only [rootPoolDirFieldsOf]
      stride_omega
    dsimp only [readDirField, rootPoolEnv, dirSlabCntIdx, dirSlabCntOff]
    exact congrArg (rootSlabPot fe.slabSize (counts u)) ((hdis2_p (Nat.le_add_right _ _)).trans
      (hv.w_eq ▸ hdis1 _ _ (Or.inl (by
        dsimp only [rootPoolEnv]
        wram_omega [hm]))))⟩

private theorem rootDeleteSwapMid_prefix {w totalBits u₁ idx lastIdx vLast : ℕ} {fe :
    RootForestEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s) (hfe : fe =
      canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff) (hpool : RootPoolRep V
      (rootPoolEnv fe) counts vals s.mem) (hu : u₁ < fe.numRoots) (hidx_lt : idx < lastIdx)
    (hlast_tc : lastIdx < fe.tableCap1) (hc_u : counts u₁ = lastIdx) (hvLast : vLast < V)
    (hkLast : readRootKey fe s.mem u₁ lastIdx < 2 ^ fe.fpBits) (hqLast : readRootQuot fe s.mem u₁
      lastIdx < 2 ^ fe.quot1Bits) (hins_le : readRootInsCount fe s.mem u₁ ≤ 2 * fe.tableCap1)
    (hv_sl : ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u₁)
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem) mapFn) :
    let s1 := (Memory.spec 0).clientState s
      (poolWriteValGenProg (rootPoolEnv fe, (u₁, (idx, vLast))))
    let s2 := (Memory.spec 0).clientState s1 (writeKeyQuotProg fe u₁ idx
      (readRootKey fe s.mem u₁ lastIdx) (readRootQuot fe s.mem u₁ lastIdx))
    SwapMidPrefixOut V w totalBits u₁ idx lastIdx vLast fe counts vals mapFn s s1 s2 := by
  intro s1 s2
  obtain ⟨_, s1', _, hs1_eq, hpv_ft, _, ⟨hfr1, hpool1, hdis1⟩, hwf1⟩ := ((poolWriteVal_framedTriple
    hv.pool hwf hv.frontier_le hpool hu (hc_u.symm ▸ hidx_lt) hvLast).wellFormed hwf).exists_eq
  rw [← hs1_eq] at hfr1 hpool1 hdis1 hwf1 hpv_ft
  have hv1 := hv.of_frontier hfr1.ge
  have hfr_P := pool_write_frame hv.w_eq fun off width hhi => hdis1 off width (Or.inl (by
    dsimp only [rootPoolEnv]
    wram_omega [hhi]))
  have hk1 := (hfr_P.2.2.2 u₁ hu lastIdx hlast_tc).1
  have hq1 := (hfr_P.2.2.2 u₁ hu lastIdx hlast_tc).2
  obtain ⟨_, s2', _, hs2_eq, hkq_ft, _, hwf2, hfr2, hk2, hq2, hkq2_oth, hdis2⟩ :=
    (writeRootKeyQuot_framedTriple hv1 hwf1 hu (hidx_lt.trans hlast_tc)
      (hk1 ▸ hkLast) (hq1 ▸ hqLast)).exists_eq
  rw [hk1, hq1] at hkq_ft hs2_eq
  rw [← hs2_eq] at hwf2 hfr2 hk2 hq2 hkq2_oth hdis2 hkq_ft
  have hhdr2 : ∀ u < fe.numRoots, readRootCount fe s2.mem u = readRootCount fe s.mem u ∧
      readRootInsCount fe s2.mem u = readRootInsCount fe s.mem u := fun u hu' =>
    have hm {i : ℕ} (hi : i < 2 * fe.numRoots) :
        i * fe.ptrBits + fe.ptrBits ≤ 2 * fe.numRoots * fe.ptrBits := by stride_omega
    ⟨(hv.w_eq ▸ hdis2 (rootCountOff fe u) fe.ptrBits
        (Or.inl (by wram_omega [hm (i := 2 * u) (by omega)]))).trans (hfr_P.2.1 u hu').1,
      (hv.w_eq ▸ hdis2 (rootInsCountOff fe u) fe.ptrBits
        (Or.inl (by wram_omega [hm (i := 2 * u + 1) (by omega)]))).trans (hfr_P.2.1 u hu').2⟩
  have hsl2_all : ∀ u < fe.numRoots, extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s2.mem =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem := fun u hu' =>
    have hmul : u * oneSliceBits fe + oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe := by
      stride_omega
    (extractBTreeSlice_congr fun off width _ hhi => by
      rw [btreeSliceBits_rootSliceEnv] at hhi
      dsimp only [rootSliceEnv] at hhi ⊢
      exact hv.w_eq ▸ hdis2 off width (Or.inl (by wram_omega [hhi, hmul]))).trans
      (hfr_P.2.2.1 u hu')
  obtain ⟨hpool2, hpot2⟩ := swapMid_prefix_pool hv hpool1 hdis1 hdis2
  refine ⟨hpv_ft.mono le_rfl fun _ _ h => h.2, hkq_ft.mono le_rfl fun _ _ h => h.2, hv1,
    hv1.of_frontier hfr2.ge, hwf2, hfr2.trans hfr1, hpool2, hpot2, (rootCountsOf_congr fun off
      width _ hhi => hv.w_eq ▸ hdis2 off width (Or.inl (by wram_omega [hhi]))).trans hfr_P.1,
    hhdr2, hk1, hq1, hk2.trans hk1, hq2.trans hq1, fun u hu' i hi' hne => ⟨(hkq2_oth u hu' i hi'
      hne).1.trans (hfr_P.2.2.2 u hu' i hi').1, (hkq2_oth u hu' i hi' hne).2.trans (hfr_P.2.2.2 u
      hu' i hi').2⟩, hsl2_all, validRootSlice_toBTreeSliceRep u₁ hfe ((hhdr2 u₁ hu).2 ▸ hins_le)
      ((hhdr2 u₁ hu).2 ▸ hsl2_all u₁ hu ▸ hv_sl), fun off width hd => (hdis2 off width (hd.elim
      (fun h1 => Or.inl (by wram_omega [h1])) (fun h2 => Or.inr (by wram_omega [h2])))).trans
      (pool_disj_forest (fun _ _ hd => hdis1 _ _ (hd.elim (fun h1 => Or.inl (by
        dsimp only [rootPoolEnv]
        wram_omega [h1])) (fun h2 => Or.inr (by
        dsimp only [rootPoolValOff, rootPoolEnv] at h2 ⊢
        exact h2)))) off width hd)⟩

private theorem rootDeleteSwapMid_framedTriple {w totalBits u₁ idx lastIdx vLast : ℕ} {fe :
    RootForestEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s) (hfe : fe =
      canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff) (hpool : RootPoolRep V
      (rootPoolEnv fe) counts vals s.mem) (hu : u₁ < fe.numRoots) (hidx_lt : idx < lastIdx)
    (hlast_tc : lastIdx < fe.tableCap1) (hc_u : counts u₁ = lastIdx) (hvLast : vLast < V)
    (hkLast : readRootKey fe s.mem u₁ lastIdx < 2 ^ fe.fpBits) (hqLast : readRootQuot fe s.mem u₁
      lastIdx < 2 ^ fe.quot1Bits) (hins_le : readRootInsCount fe s.mem u₁ ≤ 2 * fe.tableCap1)
    (hv_sl : ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u₁) (extractBTreeSlice
      (rootSliceEnv fe u₁) fe.nSlice s.mem) mapFn) :
      let prog := rootDeleteSwapMidGenProg (fe, ⟨u₁, idx, lastIdx, vLast⟩)
      let kLast := readRootKey fe s.mem u₁ lastIdx
      let vals' := Function.update vals u₁ (Function.update (vals u₁) idx vLast)
      let mapFn' := if (mapFn kLast).isSome then Function.update mapFn kLast (some idx) else mapFn
    Memory.FramedTriple w s prog 300 (forestRegion fe totalBits w) fun r t => r = vals u₁ idx ∧
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ RootPoolRep V (rootPoolEnv fe) counts
        vals' t.mem ∧ rootPoolPot (rootPoolEnv fe) counts t.mem = rootPoolPot (rootPoolEnv fe)
        counts s.mem ∧ rootCountsOf fe t.mem = rootCountsOf fe s.mem ∧ (∀ u < fe.numRoots,
        readRootCount fe t.mem u = readRootCount fe s.mem u ∧ readRootInsCount fe t.mem u =
        readRootInsCount fe s.mem u) ∧ readRootKey fe t.mem u₁ idx = kLast ∧ readRootQuot fe
        t.mem u₁ idx = readRootQuot fe s.mem u₁ lastIdx ∧ (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
        ¬(u = u₁ ∧ i = idx) → readRootKey fe t.mem u i = readRootKey fe s.mem u i ∧
        readRootQuot fe t.mem u i = readRootQuot fe s.mem u i) ∧ ValidRootSlice
        (canonicalSchedule h) (readRootInsCount fe s.mem u₁) (extractBTreeSlice (rootSliceEnv fe u₁)
        fe.nSlice t.mem) mapFn' ∧ (∀ u < fe.numRoots, u ≠ u₁ → extractBTreeSlice (rootSliceEnv fe u)
        fe.nSlice t.mem = extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem) ∧ forestDisj fe w
        s.mem t.mem := by
  intro prog kLast vals' mapFn'
  have hp := rootDeleteSwapMid_prefix hv hwf hfe hpool hu hidx_lt hlast_tc hc_u hvLast hkLast
    hqLast hins_le hv_sl
  let s1 := (Memory.spec 0).clientState s (poolWriteValGenProg (rootPoolEnv fe, (u₁, (idx, vLast))))
  have hidx_vl : idx < 2 ^ (rootSliceEnv fe u₁).valLaneBits := Nat.lt_trans (Nat.lt_trans hidx_lt
    hlast_tc) (Nat.lt_trans (Nat.lt_succ_self _) hv.tableCap1_add_one_lt_pow)
  obtain ⟨_, s3', _, hs3_eq, hbu_ft, _, hwf', hfr', hbu_eq, -, hdis_bu, -⟩ :=
    (btreeUpdateGenProg_framedTriple (hp.hv2.slice hu) hp.hwf2 hp.hbrep2 hkLast hidx_vl).exists_eq
  rw [← hs3_eq] at hwf' hfr' hbu_eq hdis_bu hbu_ft
  dsimp only [rootSliceEnv] at hdis_bu
  have hbu := hbu_ft.frame_mono fun _ ha => by
    dsimp only [BTreeSliceEnv.writeRegion, rootSliceEnv] at ha
    exact hv.w_eq ▸ ha
  have hpr := poolReadVal_framedTriple hv.pool hv.frontier_le hpool hu (hc_u.symm ▸ hidx_lt)
  have hf_last := rootSlot_bitAccess_facts hv hu hlast_tc
  have hrk := readBitsAtGenProg_framedTriple (totalBits := totalBits) (s := s1)
    (a := ⟨fe.streamBase, rootKeySlotOff fe u₁ lastIdx, fe.fpBits, fe.w⟩) (w := w)
    hp.hv1.w_eq.symm (Nat.lt_of_lt_of_le (by decide) hv.w_ge)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hf_last.2.1) hp.hv1.frontier_le
  have hrq := readBitsAtGenProg_framedTriple (totalBits := totalBits) (s := s1)
    (a := ⟨fe.streamBase, rootQuotSlotOff fe u₁ lastIdx, fe.quot1Bits, fe.w⟩) (w := w)
    hp.hv1.w_eq.symm (Nat.lt_of_lt_of_le (by decide) hv.w_ge)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hf_last.2.2.2.1) hp.hv1.frontier_le
  dsimp only [prog, rootDeleteSwapMidGenProg]
  rw [mkRootPoolEnvGenProg_eq, pure_bind]
  refine (hpr.seq (c₂ := 294) (Set.empty_subset _) ?_).mono le_rfl fun _ _ h => h
  rw [(framedTriple_iff_realization.mp hpr).2.2.2.1, (framedTriple_iff_realization.mp hpr).2.2.2.2]
  refine (hp.hpv_ft.seq (c₂ := 286) Set.Subset.rfl ?_).mono le_rfl fun _ _ h => h
  refine (hrk.seq (c₂ := 284) (Set.empty_subset _) ?_).mono le_rfl fun _ _ h => h
  rw [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg]
  refine (hrq.seq (c₂ := 282) (Set.empty_subset _) ?_).mono le_rfl fun _ _ h => h
  rw [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg]
  have hkq := hp.hkq_ft
  dsimp only [writeKeyQuotProg] at hkq
  dsimp only
  rw [show readBitsAt fe.streamBase (rootKeySlotOff fe u₁ lastIdx) fe.fpBits fe.w s1.mem =
      readRootKey fe s.mem u₁ lastIdx from hp.hk1,
    show readBitsAt fe.streamBase (rootQuotSlotOff fe u₁ lastIdx) fe.quot1Bits fe.w s1.mem =
      readRootQuot fe s.mem u₁ lastIdx from hp.hq1, ← bind_assoc]
  refine (hkq.seq (c₂ := 274) Set.Subset.rfl ?_).mono le_rfl fun _ _ h => h
  rw [mkRootSliceEnvGenProg_eq, pure_bind]
  refine (hbu.seq (c₂ := 0) Set.Subset.rfl ?_).mono le_rfl fun _ _ h => h
  framed_triple
  have hfr_S := slice_write_frame (V := V) hv.w_eq hu hdis_bu
  obtain ⟨hpool3, hpot3⟩ := slice_disj_pool_pot hv.w_eq hu hdis_bu hp.hpool2
  have htc_fe : fe.tableCap1 = (canonicalSchedule h).tableCap 1 := hfe ▸ rfl
  exact ⟨rfl, hwf', hfr'.trans hp.hfr2, hpool3, hpot3.trans hp.hpot2, hfr_S.1.trans hp.hcnt2,
    fun u hu' => ⟨(hfr_S.2.1 u hu').1.trans (hp.hhdr2 u hu').1,
      (hfr_S.2.1 u hu').2.trans (hp.hhdr2 u hu').2⟩,
    (hfr_S.2.2.1 u₁ hu idx (Nat.lt_trans hidx_lt hlast_tc)).1.trans hp.hk2,
    (hfr_S.2.2.1 u₁ hu idx (Nat.lt_trans hidx_lt hlast_tc)).2.trans hp.hq2,
    fun u hu' i hi' hne => ⟨(hfr_S.2.2.1 u hu' i hi').1.trans (hp.hkq2_oth u hu' i hi' hne).1,
      (hfr_S.2.2.1 u hu' i hi').2.trans (hp.hkq2_oth u hu' i hi' hne).2⟩,
    validRootSlice_update_spec hfe (htc_fe ▸ hins_le) hv_sl hkLast hidx_vl
      (hp.hsl2_all u₁ hu ▸ hbu_eq),
    fun u hu' hne => (hfr_S.2.2.2.2.1 u hu' hne).trans (hp.hsl2_all u hu'), fun off width hd =>
    (slice_disj_forest hu hdis_bu off width hd).trans (hp.hdis2 off width hd)⟩

end SwapVars

private theorem swapMid_word_bounds {V totalBits u₁ idx lastIdx vLast : ℕ} {fe : RootForestEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid fe.w totalBits V fe s) (hmem : Memory.WellFormed fe.w s)
    (hpool : RootPoolRep V (rootPoolEnv fe) counts vals s.mem) (hu : u₁ < fe.numRoots)
    (hidx_lt : idx < lastIdx) (hlast_tc : lastIdx < fe.tableCap1) (hc_u : counts u₁ = lastIdx)
    (hvLast : vLast < V) (hkLast : readRootKey fe s.mem u₁ lastIdx < 2 ^ fe.fpBits)
    (hqLast : readRootQuot fe s.mem u₁ lastIdx < 2 ^ fe.quot1Bits) :
    idx < counts u₁ ∧ Fits fe.w (rootKeySlotOff fe u₁ lastIdx) ∧
    Fits fe.w (rootQuotSlotOff fe u₁ lastIdx) ∧ Fits fe.w (rootKeySlotOff fe u₁ idx) ∧
    Fits fe.w (rootQuotSlotOff fe u₁ idx) ∧ u₁ * fe.tableCap1 + lastIdx < 2 ^ fe.w ∧
    vals u₁ idx < 2 ^ fe.w ∧ readRootKey fe s.mem u₁ lastIdx < 2 ^ fe.w ∧
    readRootQuot fe s.mem u₁ lastIdx < 2 ^ fe.w ∧ vLast < 2 ^ fe.w ∧ oneSliceBits fe < 2 ^ fe.w ∧
    fe.tableCap1 + 1 < 2 ^ fe.w ∧ 2 * fe.numRoots < 2 ^ fe.w ∧ fe.w < 2 ^ fe.w ∧
    fe.fpBits + 8 + 2 * fe.tMin * (fe.fpBits + 2) + 2 * fe.tMin * fe.valLaneBits < 2 ^ fe.w ∧
    fe.fpBits + 8 < 2 ^ fe.w ∧ 2 * fe.tMin < 2 ^ fe.w ∧ fe.numRoots * fe.tableCap1 < 2 ^ fe.w ∧
    fe.streamBase + packedWords totalBits 1 fe.w ≤ s.frontier ∧ Fits fe.w s.frontier := by
  have hidx_c : idx < counts u₁ := hc_u.symm ▸ hidx_lt
  have hf_last := rootSlot_bitAccess_facts hv hu hlast_tc
  have hf_idx := rootSlot_bitAccess_facts hv hu (Nat.lt_trans hidx_lt hlast_tc)
  have har := rootForestEnvValid_arith hv
  have hsub := rootForest_subterms_lt_pow hv
  have hnm := hv.nodeMetaBits_le
  rcases hf_last.2.2.2.2.2.2 with ⟨hf_k, hf_q, _, _⟩
  rcases hf_idx.2.2.2.2.2.2 with ⟨hfi_k, hfi_q, _, _⟩
  have hlt_mul := (Nat.add_lt_add_left hlast_tc (u₁ * fe.tableCap1)).trans_le
    (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ hu)
  exact ⟨hidx_c, hf_k, hf_q, hfi_k, hfi_q, hlt_mul.trans har.2.2.2.1,
    ((hpool.root_bounds u₁ hu).2.2.2 idx hidx_c).trans_le (har.2.2.2.2.2.2.2.2.trans
      (Nat.pow_le_pow_right Nat.two_pos hv.valBits_le)),
    hkLast.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)),
    hqLast.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.quot1Bits_le),
    (hvLast.trans_le har.2.2.2.2.2.2.2.2).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valBits_le),
    har.2.1, hsub.2.2.2.2.2.2.2.2.2.2.1, hsub.2.1, har.1, hsub.2.2.2.1, hsub.2.2.2.2.1,
    hsub.2.2.2.2.2.2.2.1, har.2.2.2.1, hv.frontier_le, hmem.frontier_fits⟩

private theorem realizes_rootDeleteSwapMidGen :
    Realizes .exact rootDeleteSwapMidGenProg encode encode RootDeleteSwapMidPre (fun _ _ => 0) := by
  realize [realizes_mkRootPoolEnvGen, realizes_poolReadValGen, realizes_poolWriteValGen,
    realizes_readBitsAtGen, realizes_writeBitsAtGen, realizes_mkRootSliceEnvGen,
    realizes_btreeUpdateGen]
  all_goals
    rcases d with ⟨fe, args⟩
    obtain ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, counts, vals, mapFn, hreg,
      hv, hfe, hpool, hu, hidx_lt, hlast_tc, hc_u, hvLast, hkLast, hqLast, hins_le, hv_sl⟩ := h
    rcases hv.w_eq with rfl
    obtain ⟨hidx_c, hf_k, hf_q, hfi_k, hfi_q, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      swapMid_word_bounds hv hmem hpool hu hidx_lt hlast_tc hc_u hvLast hkLast hqLast
    have hpr := (framedTriple_iff_realization.mp (poolReadVal_framedTriple (u₁ := args.rootIdx)
      (idx := args.idx) hv.pool hv.frontier_le hpool hu hidx_c)).2.2.2
    repeat first | rw [clientResult_mkRootPoolEnvGenProg] | rw [clientState_mkRootPoolEnvGenProg] |
      rw [hpr.2] | rw [clientState_readBitsAtGenProg] | rw [clientResult_readBitsAtGenProg] |
      rw [clientResult_mkRootSliceEnvGenProg] | rw [clientState_mkRootSliceEnvGenProg]
    dsimp only [MkRootPoolEnvPre, PoolPointPre, PoolWriteValPre]
    first
    | assumption | fits | omega
    | exact ⟨totalBits, V, hv⟩
    | exact ⟨totalBits, V, counts, vals, hv.pool, hv.frontier_le, hpool, hu, hidx_c⟩
    | exact ⟨totalBits, V, counts, vals, hv.pool, hv.frontier_le, hpool, hu, hidx_c, hvLast⟩
    | (have hp := rootDeleteSwapMid_prefix hv hmem hfe hpool hu hidx_lt hlast_tc hc_u hvLast
         hkLast hqLast hins_le hv_sl
       have hk1_ba : readBitsAt fe.streamBase (rootKeySlotOff fe args.rootIdx args.lastIdx)
           fe.fpBits fe.w _ = readRootKey fe s.mem args.rootIdx args.lastIdx := hp.hk1
       have hq1_ba : readBitsAt fe.streamBase (rootQuotSlotOff fe args.rootIdx args.lastIdx)
           fe.quot1Bits fe.w _ = readRootQuot fe s.mem args.rootIdx args.lastIdx := hp.hq1
       have hfl1 := (rootSlot_bitAccess_facts hp.hv1 hu hlast_tc).2.2.2.2
       have hfi1 := (rootSlot_bitAccess_facts hp.hv1 hu (Nat.lt_trans hidx_lt hlast_tc)).2.2.2.2
       have hidx_2vl : args.idx < 2 ^ (rootSliceEnv fe args.rootIdx).valLaneBits := Nat.lt_trans
         (Nat.lt_trans hidx_lt hlast_tc) (Nat.lt_trans (Nat.lt_succ_self _)
         hv.tableCap1_add_one_lt_pow)
       dsimp only [writeKeyQuotProg] at hp
       rw [StateTransitionSpec.clientState_bind] at hp
       repeat first | rw [hk1_ba] | rw [hq1_ba]
       try dsimp only [MkRootSliceEnvPre, BTreeUpdatePre]
       first
       | omega | exact ⟨totalBits, V, hp.hv2, hu⟩ | exact hfl1.1 | exact hfl1.2.1
       | exact hfi1.1
       | (rw [clientState_writeBitsAtGenProg]
          have hba := hfi1.2.1
          dsimp only [BitAccessPre] at hba ⊢
          exact hba)
       | exact ⟨totalBits, fe.nSlice, mapFn, hp.hv2.slice hu, hp.hbrep2, hkLast, hidx_2vl⟩)

private structure RootDeleteHitArgs where
  rootIdx : ℕ
  key : ℕ
  idx : ℕ
  deriving DecidableEq

private word_enc_structure encRootDeleteHitArgs : RootDeleteHitArgs where
  rootIdx : wordWords, key : wordWords, idx : wordWords

private instance : WordEncoding RootDeleteHitArgs := ⟨3, encRootDeleteHitArgs⟩

private def rootDeleteHitGenProg : RootForestEnv × RootDeleteHitArgs → Memory.Prog RootQueryResult
  | (fe, args) => do
    let count ← readRootHdrGenProg (fe, 2 * args.rootIdx)
    let qDel ← readBitsAtGenProg ⟨fe.streamBase, rootQuotSlotOff fe args.rootIdx args.idx,
      fe.quot1Bits, fe.w⟩
    let pe ← mkRootPoolEnvGenProg fe
    let vLast ← poolPopBackGenProg (pe, (args.rootIdx, count))
    let vDel ← if args.idx + 1 < count then rootDeleteSwapMidGenProg (fe,
      ⟨args.rootIdx, args.idx, count - 1, vLast⟩) else pure vLast
    let se ← mkRootSliceEnvGenProg (fe, args.rootIdx)
    btreeDeleteGenProg (se, args.key)
    writeRootHdrGenProg (fe, (2 * args.rootIdx, count - 1))
    pure ⟨1, qDel, vDel⟩

private def RootDeleteHitPre (w : ℕ) : RootForestEnv × RootDeleteHitArgs → Memory.State → Prop
  | (fe, args), s => ∃ U V n R p_min q_min p_max q_max totalBits vals, ∃ (h : ValidRegime U V n R
      p_min q_min p_max q_max), RootForestEnvValid w totalBits V fe s ∧ RootForestCoreRep h fe vals
      s.mem ∧ args.rootIdx < fe.numRoots ∧ args.key < 2 ^ fe.fpBits ∧ rootMapOf fe s.mem
      args.rootIdx args.key = some args.idx

private abbrev hitVals (vals : ℕ → ℕ → ℕ) (u₁ idx count : ℕ) : ℕ → ℕ → ℕ := if idx + 1 < count
  then Function.update vals u₁ (Function.update (vals u₁) idx (vals u₁ (count - 1))) else vals

private abbrev hitMap2 (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ idx count : ℕ) : ℕ → Option ℕ :=
  if idx + 1 < count then Function.update (rootMapOf fe mem u₁) (readRootKey fe mem u₁ (count - 1))
    (some idx) else rootMapOf fe mem u₁

private theorem hitMap2_eq_of_ne {fe : RootForestEnv} {mem : ℕ → ℕ} {u₁ idx count k' : ℕ}
    (h : ¬(idx + 1 < count ∧ k' = readRootKey fe mem u₁ (count - 1))) :
    hitMap2 fe mem u₁ idx count k' = rootMapOf fe mem u₁ k' := by
  dsimp only [hitMap2]
  split_ifs with hlt
  · exact Function.update_of_ne (fun heq => h ⟨hlt, heq⟩) _ _
  · rfl

private theorem rootDeleteHit_inj_u {fe : RootForestEnv} {mem₀ mem₄ : ℕ → ℕ} {u₁ idx count : ℕ}
    (hcnt : count = readRootCount fe mem₀ u₁) (hc_tc : count ≤ fe.tableCap1) (hinj_u : ∀ i <
      readRootCount fe mem₀ u₁, ∀ j < readRootCount fe mem₀ u₁, readRootKey fe mem₀ u₁ i =
      readRootKey fe mem₀ u₁ j → i = j) (hkq4_u : ∀ i < fe.tableCap1, readRootKey fe mem₄ u₁ i =
      if i = idx ∧ idx + 1 < count then readRootKey fe mem₀ u₁ (count - 1) else readRootKey fe
      mem₀ u₁ i) : ∀ i < count - 1, ∀ j < count - 1, readRootKey fe mem₄ u₁ i = readRootKey fe
      mem₄ u₁ j → i = j := by
  intro i hi j hj heq
  have hlast_tc : count - 1 < fe.tableCap1 := (by omega : count - 1 < count).trans_le hc_tc
  rw [hkq4_u i (hi.trans_le hlast_tc.le), hkq4_u j (hj.trans_le hlast_tc.le)] at heq
  split_ifs at heq
  · omega
  · exact absurd (hinj_u (count - 1) (by omega) j (by omega) heq) (by omega)
  · exact absurd (hinj_u i (by omega) (count - 1) (by omega) heq) (by omega)
  · exact hinj_u i (by omega) j (by omega) heq

private theorem rootDeleteHit_map_u {fe : RootForestEnv} {mem₀ mem₄ : ℕ → ℕ} {u₁ k idx count : ℕ}
    (hcnt : count = readRootCount fe mem₀ u₁) (hidx_cnt : idx < count) (hc_tc : count ≤
      fe.tableCap1) (hinj_u : ∀ i < readRootCount fe mem₀ u₁, ∀ j < readRootCount fe mem₀ u₁,
      readRootKey fe mem₀ u₁ i = readRootKey fe mem₀ u₁ j → i = j) (hmap : rootMapOf fe mem₀ u₁ k =
      some idx) (hrc4_u : readRootCount fe mem₄ u₁ = count - 1) (hkq4_u : ∀ i < fe.tableCap1,
      readRootKey fe mem₄ u₁ i = if i = idx ∧ idx + 1 < count then readRootKey fe mem₀ u₁
      (count - 1) else readRootKey fe mem₀ u₁ i) : (∀ i < count - 1, ∀ j < count - 1,
      readRootKey fe mem₄ u₁ i = readRootKey fe mem₄ u₁ j → i = j) ∧ rootMapOf fe mem₄ u₁ =
      Function.update (hitMap2 fe mem₀ u₁ idx count) k none := by
  obtain ⟨_, hk_idx⟩ := (rootMapPrefix_eq_some_iff hinj_u).mp hmap
  have hlast_cnt : count - 1 < readRootCount fe mem₀ u₁ := by omega
  have hlast_tc : count - 1 < fe.tableCap1 := (by omega : count - 1 < count).trans_le hc_tc
  have hinj4_u := rootDeleteHit_inj_u hcnt hc_tc hinj_u hkq4_u
  refine ⟨hinj4_u, ?_⟩
  dsimp only [rootMapOf]
  rw [hrc4_u]
  funext k'
  by_cases hkk : k' = k
  · subst k'
    rw [Function.update_self]
    simp only [rootMapPrefix, List.find?_eq_none, List.mem_range, beq_iff_eq]
    intro j hj heq
    rw [hkq4_u j (hj.trans_le hlast_tc.le)] at heq
    split_ifs at heq
    · exact absurd (hinj_u _ (by omega) idx (hcnt ▸ hidx_cnt) (heq.trans hk_idx.symm)) (by omega)
    · exact absurd (hinj_u _ (by omega) idx (hcnt ▸ hidx_cnt) (heq.trans hk_idx.symm)) (by omega)
  · rw [Function.update_of_ne hkk]
    by_cases hkl : idx + 1 < count ∧ k' = readRootKey fe mem₀ u₁ (count - 1)
    · rcases hkl with ⟨hlt, rfl⟩
      simp only [hitMap2, ite_eq_left hlt, Function.update_self]
      exact (rootMapPrefix_eq_some_iff hinj4_u).mpr ⟨Nat.lt_sub_of_add_lt hlt,
        by rw [hkq4_u idx (hidx_cnt.trans_le hc_tc), ite_eq_left ⟨rfl, hlt⟩]⟩
    · have hm2 := hitMap2_eq_of_ne hkl
      rw [hm2]
      rcases hm0 : rootMapOf fe mem₀ u₁ k' with _ | j
      · simp only [rootMapOf, rootMapPrefix, List.find?_eq_none, List.mem_range,
          beq_iff_eq] at hm0 ⊢
        intro j hj
        rw [hkq4_u j (hj.trans_le hlast_tc.le)]
        split_ifs <;> exact hm0 _ (by omega)
      · obtain ⟨hj_cnt, hkj⟩ := (rootMapPrefix_eq_some_iff hinj_u).mp hm0
        have hj_ne : j ≠ idx := fun hji => hkk (hkj.symm.trans (hji ▸ hk_idx))
        have hj_ne_last : j ≠ count - 1 := fun hjl =>
          if hlt : idx + 1 < count then hkl ⟨hlt, hkj.symm.trans (hjl ▸ rfl)⟩ else hj_ne (by omega)
        exact (rootMapPrefix_eq_some_iff hinj4_u).mpr
          ⟨Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (hcnt ▸ hj_cnt)) hj_ne_last, by
            rw [hkq4_u j ((hcnt ▸ hj_cnt).trans_le hc_tc), ite_eq_right fun h => hj_ne h.1, hkj]⟩

section HitVars
variable {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem rootDeleteHit_core_rep {u₁ k idx count : ℕ} {fe : RootForestEnv}
    {vals vals' : ℕ → ℕ → ℕ} {mem₀ mem₄ : ℕ → ℕ} (hcore : RootForestCoreRep h fe vals mem₀)
    (hu : u₁ < fe.numRoots) (hmap : rootMapOf fe mem₀ u₁ k = some idx) (hcnt : count =
      readRootCount fe mem₀ u₁) (hidx_cnt : idx < count) (hc_tc : count ≤ fe.tableCap1)
    (hrc4_u : readRootCount fe mem₄ u₁ = count - 1) (hrc4_oth : ∀ u < fe.numRoots, u ≠ u₁ →
      readRootCount fe mem₄ u = readRootCount fe mem₀ u) (hri4 : ∀ u < fe.numRoots,
      readRootInsCount fe mem₄ u = readRootInsCount fe mem₀ u) (hpool4 : RootPoolRep V
      (rootPoolEnv fe) (rootCountsOf fe mem₄) vals' mem₄) (hkq4 : ∀ u < fe.numRoots, ∀ i <
      fe.tableCap1, readRootKey fe mem₄ u i = (if u = u₁ ∧ i = idx ∧ idx + 1 < count then
      readRootKey fe mem₀ u₁ (count - 1) else readRootKey fe mem₀ u i) ∧ readRootQuot fe mem₄ u i =
      (if u = u₁ ∧ i = idx ∧ idx + 1 < count then readRootQuot fe mem₀ u₁ (count - 1) else
      readRootQuot fe mem₀ u i)) (hsl4_u : ValidRootSlice (canonicalSchedule h) (readRootInsCount
      fe mem₀ u₁) (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice mem₄) (Function.update (hitMap2
      fe mem₀ u₁ idx count) k none)) (hsl4_oth : ∀ u < fe.numRoots, u ≠ u₁ → extractBTreeSlice
      (rootSliceEnv fe u) fe.nSlice mem₄ = extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem₀) :
    RootForestCoreRep h fe vals' mem₄ ∧ (∀ u < fe.numRoots, u ≠ u₁ → rootMapOf fe mem₄ u =
      rootMapOf fe mem₀ u) ∧ rootMapOf fe mem₄ u₁ = Function.update (hitMap2 fe mem₀ u₁ idx count)
      k none := by
  obtain ⟨hinj4_u, hmap4_u⟩ := rootDeleteHit_map_u hcnt hidx_cnt hc_tc (hcore.key_inj u₁ hu)
    hmap hrc4_u fun i hi => by simpa only [true_and] using (hkq4 u₁ hu i hi).1
  have hmap4_oth (u : ℕ) (hu' : u < fe.numRoots) (hne : u ≠ u₁) :
      rootMapOf fe mem₄ u = rootMapOf fe mem₀ u :=
    (congrArg (rootMapPrefix fe mem₄ u) (hrc4_oth u hu' hne)).trans (rootMapPrefix_congr fun i hi =>
      (hkq4 u hu' i (hi.trans_le (rootCount_le_tc hcore hu'))).1.trans
      (ite_eq_right fun h => hne h.1))
  refine ⟨⟨hcore.fe_eq, hpool4, fun u hu' => (hri4 u hu').symm ▸ hcore.insCount_le u hu',
    fun u hu' j hj => ?_, fun u hu' => ?_, fun u hu' => ?_⟩, hmap4_oth, hmap4_u⟩
  · have hi_tc : j < fe.tableCap1 := if hne : u = u₁ then (hrc4_u ▸ hne ▸ hj).trans_le
      ((Nat.sub_le _ _).trans hc_tc) else (hrc4_oth u hu' hne ▸ hj).trans_le
      (rootCount_le_tc hcore hu')
    rw [(hkq4 u hu' j hi_tc).2]
    split_ifs
    · exact hcore.quot_lt u₁ hu (count - 1) (by omega)
    · exact hcore.quot_lt u hu' j (if hne : u = u₁ then hne ▸ (hcnt ▸
        (hrc4_u ▸ (hne ▸ hj)).trans_le (Nat.sub_le count 1)) else hrc4_oth u hu' hne ▸ hj)
  · rcases eq_or_ne u u₁ with rfl | hne
    · exact fun i hi j hj heq => hinj4_u i (hrc4_u ▸ hi) j (hrc4_u ▸ hj) heq
    · have hcc := hrc4_oth u hu' hne
      intro i hi j hj heq
      rw [(hkq4 u hu' i ((hcc ▸ hi).trans_le (rootCount_le_tc hcore hu'))).1, (hkq4 u hu' j
        ((hcc ▸ hj).trans_le (rootCount_le_tc hcore hu'))).1, ite_eq_right fun h => hne h.1,
        ite_eq_right fun h => hne h.1] at heq
      exact hcore.key_inj u hu' i (hcc ▸ hi) j (hcc ▸ hj) heq
  · rcases eq_or_ne u u₁ with rfl | hne
    · rw [hri4 u hu, hmap4_u]
      exact hsl4_u
    · rw [hri4 u hu', hmap4_oth u hu' hne, hsl4_oth u hu' hne]
      exact hcore.slice_valid u hu'

private abbrev hitCounts (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ count : ℕ) : ℕ → ℕ :=
  Function.update (rootCountsOf fe mem) u₁ (count - 1)

private def hitMidProg (fe : RootForestEnv) (u₁ idx count vLast : ℕ) : Memory.Prog ℕ := if idx + 1 <
  count then rootDeleteSwapMidGenProg (fe, ⟨u₁, idx, count - 1, vLast⟩) else pure vLast

private structure HitMidOut (h : ValidRegime U V n R p_min q_min p_max q_max) (w totalBits u₁ idx
    count : ℕ) (fe : RootForestEnv) (vals : ℕ → ℕ → ℕ) (s s1 s2 : Memory.State) : Prop where
  hmid_ft : Memory.FramedTriple w s1 (hitMidProg fe u₁ idx count (vals u₁ (count - 1))) 300
    (forestRegion fe totalBits w) (fun r t => r = vals u₁ idx ∧ t = s2)
  hv2 : RootForestEnvValid w totalBits V fe s2
  hwf2 : Memory.WellFormed w s2
  hfr2 : s2.frontier = s1.frontier
  hpot2 : rootPoolPot (rootPoolEnv fe) (hitCounts fe s.mem u₁ count) s2.mem =
    rootPoolPot (rootPoolEnv fe) (hitCounts fe s.mem u₁ count) s1.mem
  hpool2 : RootPoolRep V (rootPoolEnv fe) (hitCounts fe s.mem u₁ count) (hitVals vals u₁ idx
    count) s2.mem
  hhdr2 : ∀ u < fe.numRoots, readRootCount fe s2.mem u = readRootCount fe s.mem u ∧
    readRootInsCount fe s2.mem u = readRootInsCount fe s.mem u
  hkq2 : ∀ u < fe.numRoots, ∀ i < fe.tableCap1, readRootKey fe s2.mem u i = (if u = u₁ ∧ i = idx
    ∧ idx + 1 < count then readRootKey fe s.mem u₁ (count - 1) else readRootKey fe s.mem u i) ∧
    readRootQuot fe s2.mem u i = (if u = u₁ ∧ i = idx ∧ idx + 1 < count then readRootQuot fe s.mem
      u₁ (count - 1) else readRootQuot fe s.mem u i)
  hsl2 : ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u₁) (extractBTreeSlice
    (rootSliceEnv fe u₁) fe.nSlice s2.mem) (hitMap2 fe s.mem u₁ idx count)
  hbrep2 : BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice (extractBTreeSlice (rootSliceEnv fe u₁)
    fe.nSlice s2.mem) (hitMap2 fe s.mem u₁ idx count)
  hsl2_oth : ∀ u < fe.numRoots, u ≠ u₁ → extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s2.mem =
    extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem
  hdis2 : forestDisj fe w s1.mem s2.mem

private structure HitStage1Out (h : ValidRegime U V n R p_min q_min p_max q_max) (w totalBits u₁
    idx count : ℕ) (fe : RootForestEnv) (vals : ℕ → ℕ → ℕ) (s s1 s2 : Memory.State) : Prop where
  hc_pos : 1 ≤ count
  hidx_cnt : idx < count
  hc_tc : count ≤ fe.tableCap1
  hppb_ft : Memory.FramedTriple w s (poolPopBackGenProg (rootPoolEnv fe, (u₁, count))) (36 *
    fe.slabSize + 8) (forestRegion fe totalBits w) (fun r t => r = vals u₁ (count - 1) ∧ t = s1)
  hv1 : RootForestEnvValid w totalBits V fe s1
  hpool1 : RootPoolRep V (rootPoolEnv fe) (hitCounts fe s.mem u₁ count) vals s1.mem
  hkLast1 : readRootKey fe s1.mem u₁ (count - 1) < 2 ^ fe.fpBits
  hqLast1 : readRootQuot fe s1.mem u₁ (count - 1) < 2 ^ fe.quot1Bits
  hins1 : readRootInsCount fe s1.mem u₁ ≤ 2 * fe.tableCap1
  hsl1 : ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s1.mem u₁) (extractBTreeSlice
    (rootSliceEnv fe u₁) fe.nSlice s1.mem) (rootMapOf fe s.mem u₁)
  hfr1 : s1.frontier = s.frontier
  hpot1 : memoryCost (poolPopBackGenProg (rootPoolEnv fe, (u₁, count))) s + 46 * rootPoolPot
    (rootPoolEnv fe) (hitCounts fe s.mem u₁ count) s1.mem ≤ 46 * rootPoolPot (rootPoolEnv fe)
    (rootCountsOf fe s.mem) s.mem + 92
  hdis1_ext : forestDisj fe w s.mem s1.mem
  mid : HitMidOut h w totalBits u₁ idx count fe vals s s1 s2

private structure HitStage2Out (h : ValidRegime U V n R p_min q_min p_max q_max) (w totalBits u₁ k
    idx count : ℕ) (fe : RootForestEnv) (vals : ℕ → ℕ → ℕ) (s s2 s3 s4 : Memory.State) : Prop where
  hdel_ft : Memory.FramedTriple w s2 (btreeDeleteGenProg (rootSliceEnv fe u₁, k)) 274
    (forestRegion fe totalBits w) (fun _ t => t = s3)
  hwh_ft : Memory.FramedTriple w s3 (writeRootHdrGenProg (fe, (2 * u₁, count - 1))) 4
    (forestRegion fe totalBits w) (fun _ t => t = s4)
  hv3 : RootForestEnvValid w totalBits V fe s3
  hc_p : count - 1 < 2 ^ fe.ptrBits
  hwf4 : Memory.WellFormed w s4
  hfr4 : s4.frontier = s.frontier
  hpot4 : memoryCost (poolPopBackGenProg (rootPoolEnv fe, (u₁, count))) s + 46 * rootPoolPot
    (rootPoolEnv fe) (rootCountsOf fe s4.mem) s4.mem ≤ 46 * rootPoolPot (rootPoolEnv fe)
    (rootCountsOf fe s.mem) s.mem + 92
  hins4 : ∀ u < fe.numRoots, readRootInsCount fe s4.mem u = readRootInsCount fe s.mem u
  hcore4 : RootForestCoreRep h fe (hitVals vals u₁ idx count) s4.mem
  hmap4_oth : ∀ u < fe.numRoots, u ≠ u₁ → rootMapOf fe s4.mem u = rootMapOf fe s.mem u
  hmap4_u : rootMapOf fe s4.mem u₁ = Function.update (hitMap2 fe s.mem u₁ idx count) k none
  hquot4 : ∀ u < fe.numRoots, ∀ j < readRootCount fe s4.mem u, readRootQuot fe s4.mem u j = if u =
    u₁ ∧ j = idx ∧ idx + 1 < count then readRootQuot fe s.mem u₁ (count - 1) else readRootQuot fe
    s.mem u j
  hdisj4 : forestDisj fe w s.mem s4.mem

private theorem rootDeleteHit_mid_step {w totalBits u₁ idx : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s s1 : Memory.State} (hcore : RootForestCoreRep h fe vals s.mem)
    (hv1 : RootForestEnvValid w totalBits V fe s1) (hwf1 : Memory.WellFormed w s1)
    (hu : u₁ < fe.numRoots) (hidx_cnt : idx < readRootCount fe s.mem u₁) (hpool1 : RootPoolRep V
      (rootPoolEnv fe) (hitCounts fe s.mem u₁ (readRootCount fe s.mem u₁)) vals s1.mem)
    (hkLast1 : readRootKey fe s1.mem u₁ (readRootCount fe s.mem u₁ - 1) < 2 ^ fe.fpBits)
    (hqLast1 : readRootQuot fe s1.mem u₁ (readRootCount fe s.mem u₁ - 1) < 2 ^ fe.quot1Bits)
    (hhdr1 : ∀ u < fe.numRoots, readRootCount fe s1.mem u = readRootCount fe s.mem u ∧
      readRootInsCount fe s1.mem u = readRootInsCount fe s.mem u)
    (hsl1_all : ∀ u < fe.numRoots, extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s1.mem =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem)
    (hkq1_all : ∀ u < fe.numRoots, ∀ i < fe.tableCap1, readRootKey fe s1.mem u i =
      readRootKey fe s.mem u i ∧ readRootQuot fe s1.mem u i = readRootQuot fe s.mem u i) :
    let count := readRootCount fe s.mem u₁
    let s2 := (Memory.spec 0).clientState s1 (hitMidProg fe u₁ idx count (vals u₁ (count - 1)))
    HitMidOut h w totalBits u₁ idx count fe vals s s1 s2 := by
  intro count s2
  have hc_tc := rootCount_le_tc hcore hu
  have hlast_tc : count - 1 < fe.tableCap1 := by omega
  have hvLast_lt := (hcore.pool.root_bounds u₁ hu).2.2.2 (count - 1) (by
    rw [rootCountsOf_eq_of hu]
    omega)
  by_cases hlt : idx + 1 < count
  · obtain ⟨_, s2', _, hs2_eq, hsw_eq, _, hr_sw, hwf2, hfr2, hpool2, hpot2, _, hhdr2, hk2, hq2,
      hkq2_oth, hsl2, hsl2_oth, hdis2⟩ := (rootDeleteSwapMid_framedTriple (idx := idx)
      (lastIdx := count - 1) hv1 hwf1 hcore.fe_eq hpool1 hu (by omega) hlast_tc
      (Function.update_self ..) hvLast_lt hkLast1 hqLast1 ((hhdr1 u₁ hu).2 ▸ hcore.insCount_le u₁
      hu) ((hhdr1 u₁ hu).2 ▸ (hsl1_all u₁ hu) ▸ hcore.slice_valid u₁ hu)).exists_eq
    have hprog_eq : hitMidProg fe u₁ idx count (vals u₁ (count - 1)) =
        rootDeleteSwapMidGenProg (fe, ⟨u₁, idx, count - 1, vals u₁ (count - 1)⟩) :=
      ite_eq_left hlt
    have hs2 : s2 = s2' := (congrArg ((Memory.spec 0).clientState s1) hprog_eq).trans hs2_eq
    rw [← hs2] at hwf2 hfr2 hpool2 hpot2 hhdr2 hk2 hq2 hkq2_oth hsl2 hsl2_oth hdis2 hsw_eq
    have hk1_eq := (hkq1_all u₁ hu (count - 1) hlast_tc).1
    have hrm_some : rootMapOf fe s.mem u₁ (readRootKey fe s.mem u₁ (count - 1)) =
        some (count - 1) := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁ hu)).mpr ⟨by omega, rfl⟩
    have hsl2' : ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u₁)
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s2.mem)
        (hitMap2 fe s.mem u₁ idx count) := by
      simpa only [hitMap2, ite_eq_left hlt, (hhdr1 u₁ hu).2, hk1_eq, hrm_some, Option.isSome_some,
        ↓reduceIte] using hsl2
    refine ⟨hprog_eq.symm ▸ hsw_eq.mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨hr.trans hr_sw, ht⟩,
      hv1.of_frontier hfr2.ge, hwf2, hfr2, hpot2,
      by simpa only [hitVals, ite_eq_left hlt] using hpool2, fun u hu' => ⟨(hhdr2 u hu').1.trans
        (hhdr1 u hu').1, (hhdr2 u hu').2.trans (hhdr1 u hu').2⟩, fun u hu' i hi' => ?_, hsl2',
      validRootSlice_toBTreeSliceRep u₁ hcore.fe_eq (hcore.insCount_le u₁ hu) hsl2',
      fun u hu' hne => (hsl2_oth u hu' hne).trans (hsl1_all u hu'), hdis2⟩
    · by_cases hs : u = u₁ ∧ i = idx
      · rcases hs with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl, hlt⟩, ite_eq_left ⟨rfl, rfl, hlt⟩]
        exact ⟨hk2.trans hk1_eq, hq2.trans (hkq1_all u hu (count - 1) hlast_tc).2⟩
      · rw [ite_eq_right fun h => hs ⟨h.1, h.2.1⟩, ite_eq_right fun h => hs ⟨h.1, h.2.1⟩]
        exact ⟨(hkq2_oth u hu' i hi' hs).1.trans (hkq1_all u hu' i hi').1,
          (hkq2_oth u hu' i hi' hs).2.trans (hkq1_all u hu' i hi').2⟩
  · have hprog_eq : hitMidProg fe u₁ idx count (vals u₁ (count - 1)) =
        pure (vals u₁ (count - 1)) := ite_eq_right hlt
    have hs2 : s2 = s1 := (congrArg ((Memory.spec 0).clientState s1) hprog_eq).trans
      (StateTransitionSpec.clientState_pure _ _)
    have hhm2 : hitMap2 fe s.mem u₁ idx count = rootMapOf fe s.mem u₁ := ite_eq_right hlt
    have hsl2' := hhm2.symm ▸ hs2.symm ▸ (hsl1_all u₁ hu).symm ▸ hcore.slice_valid u₁ hu
    refine ⟨hprog_eq.symm ▸ (hs2 ▸ Memory.FramedTriple.pure
        ⟨congrArg (vals u₁) (by omega : count - 1 = idx), rfl⟩),
      hs2 ▸ hv1, hs2 ▸ hwf1, hs2 ▸ rfl, hs2 ▸ rfl,
      by simpa only [hitVals, ite_eq_right hlt, hs2] using hpool1,
      hs2 ▸ hhdr1, fun u hu' i hi' => by
        simpa only [hlt, and_false, ↓reduceIte, hs2] using hkq1_all u hu' i hi',
      hsl2', validRootSlice_toBTreeSliceRep u₁ hcore.fe_eq (hcore.insCount_le u₁ hu) hsl2',
      fun u hu' _ => hs2 ▸ hsl1_all u hu', fun _ _ _ => hs2 ▸ rfl⟩

private theorem rootDeleteHit_stage1 {w totalBits u₁ k idx : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : u₁ < fe.numRoots) (hmap : rootMapOf fe s.mem u₁ k = some idx) :
    let count := readRootCount fe s.mem u₁
    let s1 := (Memory.spec 0).clientState s (poolPopBackGenProg (rootPoolEnv fe, (u₁, count)))
    let s2 := (Memory.spec 0).clientState s1 (hitMidProg fe u₁ idx count (vals u₁ (count - 1)))
    HitStage1Out h w totalBits u₁ idx count fe vals s s1 s2 := by
  intro count s1 s2
  obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁ hu)).mp hmap
  have hc_tc := rootCount_le_tc hcore hu
  have hc_pos : 1 ≤ count := by omega
  have hlast_tc : count - 1 < fe.tableCap1 := by omega
  obtain ⟨_, s1', _, hs1_eq, hppb_eq, _, hvLast_eq, hfr1, hwf1, hpot1, hpool1, hdis1⟩ :=
    (poolPopBack_framedTriple hv.pool hwf hv.frontier_le (rootPoolPtrBounds_of_valid hv)
      hcore.pool hu (count_b := count) (rootCountsOf_eq_of (mem := s.mem) hu).symm hc_pos).exists_eq
  rw [← hs1_eq] at hfr1 hwf1 hpot1 hpool1 hdis1 hppb_eq
  have hv1 := hv.of_frontier hfr1.ge
  have hfr_P := pool_write_frame hv.w_eq fun off width hhi => hdis1 off width (Or.inl hhi)
  have hkLast1 : readRootKey fe s1.mem u₁ (count - 1) < 2 ^ fe.fpBits :=
    (hfr_P.2.2.2 u₁ hu (count - 1) hlast_tc).1 ▸ readBitsAt_lt _ _ _ _ _
  have hqLast1 : readRootQuot fe s1.mem u₁ (count - 1) < 2 ^ fe.quot1Bits :=
    (hfr_P.2.2.2 u₁ hu (count - 1) hlast_tc).2 ▸ (congrArg RootForestEnv.quot1Bits hcore.fe_eq) ▸
      (hcore.quot_lt u₁ hu (count - 1) (by omega)).trans_le (Nat.le_pow_clog Nat.one_lt_two _)
  exact ⟨hc_pos, hidx_cnt, hc_tc, hppb_eq.mono le_rfl fun _ _ h => ⟨h.1.trans hvLast_eq, h.2⟩,
    hv1, hpool1, hkLast1, hqLast1, (hfr_P.2.1 u₁ hu).2 ▸ hcore.insCount_le u₁ hu, (hfr_P.2.1 u₁
    hu).2 ▸ (hfr_P.2.2.1 u₁ hu) ▸ hcore.slice_valid u₁ hu, hfr1, hpot1, pool_disj_forest (fun _ _
    hd => hdis1 _ _ (hd.elim Or.inl (fun h2 => Or.inr (Or.inr h2)))), rootDeleteHit_mid_step hcore
    hv1 hwf1 hu hidx_cnt hpool1 hkLast1 hqLast1 hfr_P.2.1 hfr_P.2.2.1 hfr_P.2.2.2⟩

private theorem rootDeleteHit_stage2 {w totalBits u₁ k idx : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : u₁ < fe.numRoots) (hk : k < 2 ^ fe.fpBits) (hmap : rootMapOf fe s.mem u₁ k = some idx) :
    let count := readRootCount fe s.mem u₁
    let s1 := (Memory.spec 0).clientState s (poolPopBackGenProg (rootPoolEnv fe, (u₁, count)))
    let s2 := (Memory.spec 0).clientState s1 (hitMidProg fe u₁ idx count (vals u₁ (count - 1)))
    let s3 := (Memory.spec 0).clientState s2 (btreeDeleteGenProg (rootSliceEnv fe u₁, k))
    HitStage2Out h w totalBits u₁ k idx count fe vals s s2 s3 ((Memory.spec 0).clientState s3
      (writeRootHdrGenProg (fe, (2 * u₁, count - 1)))) := by
  intro count s1 s2 s3
  let s4 := (Memory.spec 0).clientState s3 (writeRootHdrGenProg (fe, (2 * u₁, count - 1)))
  have st1 := rootDeleteHit_stage1 hv hwf hcore hu hmap
  have hm := st1.mid
  have h2tc := hv.two_tableCap1_add_two_lt_pow
  have hc_tc := st1.hc_tc
  have hc_p : count - 1 < 2 ^ fe.ptrBits := by omega
  obtain ⟨_, s3', _, hs3_eq, hdel_eq, _, hwf3, hfr3, hdel_sl, _, hdis3, _⟩ :=
    (btreeDeleteGenProg_framedTriple (hm.hv2.slice hu) hm.hwf2 hm.hbrep2 hk).exists_eq
  rw [← hs3_eq] at hwf3 hfr3 hdel_sl hdis3 hdel_eq
  have hv3 := hm.hv2.of_frontier hfr3.ge
  have hfr_D := slice_write_frame (V := V) hv.w_eq hu hdis3
  obtain ⟨_, s4', _, hs4_eq, hwh_eq, _, hwf4, hfr4, hrc4, hoth4, hdis4⟩ :=
    (writeRootHdr_framedTriple hv3 hwf3 (by omega : 2 * u₁ < 2 * fe.numRoots) hc_p).exists_eq
  rw [← hs4_eq] at hwf4 hfr4 hrc4 hoth4 hdis4 hwh_eq
  have hfr_H := hdr_write_frame (V := V) hv.w_eq fun off width hlo => hdis4 off width (Or.inr hlo)
  have hrc4_u : readRootCount fe s4.mem u₁ = count - 1 := by
    dsimp only [readRootCount, rootCountOff]
    rw [← hv.w_eq]
    exact hrc4
  have hrc4_oth (u : ℕ) (hu' : u < fe.numRoots) (hne : u ≠ u₁) : readRootCount fe s4.mem u =
      readRootCount fe s.mem u := (hv.w_eq ▸ hoth4 (2 * u) (by omega) (by omega)).trans
    ((hfr_D.2.1 u hu').1.trans (hm.hhdr2 u hu').1)
  have hcnt4 : rootCountsOf fe s4.mem = hitCounts fe s.mem u₁ count := funext fun u => by
    rcases eq_or_ne u u₁ with rfl | hne
    · rw [hitCounts, Function.update_self, rootCountsOf_eq_of hu, hrc4_u]
    · rw [hitCounts, Function.update_of_ne hne]
      exact if hu' : u < fe.numRoots then (rootCountsOf_eq_of hu').trans ((hrc4_oth u hu' hne).trans
        (rootCountsOf_eq_of hu').symm)
        else (ite_eq_right hu' : rootCountsOf fe s4.mem u = 0).trans (ite_eq_right hu').symm
  have hri4 (u : ℕ) (hu' : u < fe.numRoots) : readRootInsCount fe s4.mem u =
      readRootInsCount fe s.mem u := (hv.w_eq ▸ hoth4 (2 * u + 1) (by omega) (by omega)).trans
    ((hfr_D.2.1 u hu').2.trans (hm.hhdr2 u hu').2)
  have hkq4 (u : ℕ) (hu' : u < fe.numRoots) (i : ℕ) (hi' : i < fe.tableCap1) :
      readRootKey fe s4.mem u i = (if u = u₁ ∧ i = idx ∧ idx + 1 < count then
        readRootKey fe s.mem u₁ (count - 1) else readRootKey fe s.mem u i) ∧
      readRootQuot fe s4.mem u i = (if u = u₁ ∧ i = idx ∧ idx + 1 < count then
        readRootQuot fe s.mem u₁ (count - 1) else readRootQuot fe s.mem u i) :=
    ⟨(hfr_H.2.1 u hu' i).1.trans ((hfr_D.2.2.1 u hu' i hi').1.trans (hm.hkq2 u hu' i hi').1),
      (hfr_H.2.1 u hu' i).2.trans ((hfr_D.2.2.1 u hu' i hi').2.trans (hm.hkq2 u hu' i hi').2)⟩
  obtain ⟨hpool3, hpot3⟩ := slice_disj_pool_pot hv.w_eq hu hdis3 hm.hpool2
  have htc_fe : fe.tableCap1 = (canonicalSchedule h).tableCap 1 :=
    congrArg RootForestEnv.tableCap1 hcore.fe_eq
  obtain ⟨hcore4, hmap4_oth, hmap4_u⟩ := rootDeleteHit_core_rep hcore hu hmap rfl st1.hidx_cnt
    hc_tc hrc4_u hrc4_oth hri4 (hcnt4 ▸ hfr_H.2.2.1 _ _ hpool3) hkq4 (validRootSlice_delete_spec
    (u₁ := u₁) hcore.fe_eq (htc_fe ▸ hcore.insCount_le u₁ hu) hm.hsl2 hk ((hfr_H.1 u₁ hu).trans
    hdel_sl)) fun u hu' hne => (hfr_H.1 u hu').trans ((hfr_D.2.2.2.2.1 u hu' hne).trans
    (hm.hsl2_oth u hu' hne))
  have hpot4 : rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s4.mem) s4.mem = rootPoolPot
      (rootPoolEnv fe) (hitCounts fe s.mem u₁ count) s1.mem := by
    rw [hcnt4, hfr_H.2.2.2, hpot3, hm.hpot2]
  exact ⟨(hdel_eq.frame_mono fun _ ha => hv.w_eq ▸ ha).mono le_rfl fun _ _ h => h.2, hwh_eq.mono
    le_rfl fun _ _ h => h.2, hv3, hc_p, hwf4, hfr4.trans (hfr3.trans (hm.hfr2.trans st1.hfr1)),
    hpot4 ▸ st1.hpot1, hri4, hcore4, hmap4_oth, hmap4_u, fun u hu' j hj => (hkq4 u hu' j
    (hj.trans_le (if hne : u = u₁ then (congrArg (fun x => readRootCount fe s4.mem x ≤
        fe.tableCap1) hne).mpr (hrc4_u ▸ (Nat.sub_le count 1).trans hc_tc) else
      (hrc4_oth u hu' hne).symm ▸ rootCount_le_tc hcore hu'))).2, fun off width hd => (hdis4 off
    width (hd.elim (fun h1 => Or.inl (by wram_omega [h1])) (fun h2 => Or.inr (by
    wram_omega [h2])))).trans ((slice_disj_forest hu hdis3 off width hd).trans
    ((hm.hdis2 off width hd).trans (st1.hdis1_ext off width hd)))⟩

private theorem ite_mem_bind {α β : Type} (P : Prop) [Decidable P] (a b : Memory.Prog α)
    (k : α → Memory.Prog β) : (if P then a >>= k else b >>= k) = (if P then a else b) >>= k := by
  split_ifs
  · rfl
  · rfl

private theorem rootDeleteHit_cost_le {w u₁ k idx count : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hrh_ft : Memory.FramedTriple w s (readRootHdrGenProg (fe, 2 * u₁)) 2 ∅
      (fun r t => r = count ∧ t = s))
    (hrq_ft : Memory.FramedTriple w s (readBitsAtGenProg ⟨fe.streamBase,
      rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩) 2 ∅ (fun _ _ => True))
    (hpp_res : (Memory.spec 0).clientResult s (poolPopBackGenProg (rootPoolEnv fe, (u₁, count))) =
      vals u₁ (count - 1))
    (hmid_cost : memoryCost (hitMidProg fe u₁ idx count (vals u₁ (count - 1)))
      ((Memory.spec 0).clientState s (poolPopBackGenProg (rootPoolEnv fe, (u₁, count)))) ≤ 300)
    (hdel_cost : memoryCost (btreeDeleteGenProg (rootSliceEnv fe u₁, k))
      ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (poolPopBackGenProg
        (rootPoolEnv fe, (u₁, count)))) (hitMidProg fe u₁ idx count (vals u₁ (count - 1)))) ≤
      274)
    (hwh_cost : memoryCost (writeRootHdrGenProg (fe, (2 * u₁, count - 1)))
      ((Memory.spec 0).clientState ((Memory.spec 0).clientState ((Memory.spec 0).clientState s
        (poolPopBackGenProg (rootPoolEnv fe, (u₁, count)))) (hitMidProg fe u₁ idx count (vals u₁
        (count - 1)))) (btreeDeleteGenProg (rootSliceEnv fe u₁, k))) ≤ 4) :
    memoryCost (rootDeleteHitGenProg (fe, ⟨u₁, k, idx⟩)) s ≤
      memoryCost (poolPopBackGenProg (rootPoolEnv fe, (u₁, count))) s + 582 := by
  have _ := memoryCost_eq_totalCost w _ _ ▸ hrh_ft.cost_le
  have _ := memoryCost_eq_totalCost w _ _ ▸ hrq_ft.cost_le
  obtain ⟨_, -, _, hrh_st, hrh_res⟩ := framedTriple_iff_realization.mp hrh_ft
  dsimp only [rootDeleteHitGenProg]
  rw [memoryCost_bind', hrh_st, hrh_res, memoryCost_bind', clientState_readBitsAtGenProg,
    clientResult_readBitsAtGenProg, memoryCost_readBitsAtGenProg, mkRootPoolEnvGenProg_eq,
    pure_bind, memoryCost_bind', hpp_res, ite_mem_bind, memoryCost_bind', mkRootSliceEnvGenProg_eq,
    pure_bind, memoryCost_bind', memoryCost_bind', memoryCost_pure]
  dsimp only [hitMidProg] at hmid_cost hdel_cost hwh_cost ⊢
  omega

private theorem rootDeleteHit_framedTriple {w totalBits u₁ k idx : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : u₁ < fe.numRoots) (hk : k < 2 ^ fe.fpBits) (hmap : rootMapOf fe s.mem u₁ k = some idx) :
    let count := readRootCount fe s.mem u₁
    let prog := rootDeleteHitGenProg (fe, ⟨u₁, k, idx⟩)
    Memory.FramedTriple w s prog (36 * fe.slabSize + 590) (forestRegion fe totalBits w)
      fun res t => Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ res = ⟨1, readRootQuot fe
        s.mem u₁ idx, vals u₁ idx⟩ ∧ memoryCost prog s + rootForestPot fe t.mem ≤ rootForestPot
        fe s.mem + 782 ∧ RootForestCoreRep h fe (hitVals vals u₁ idx count) t.mem ∧ (∀ u <
        fe.numRoots, u ≠ u₁ → rootMapOf fe t.mem u = rootMapOf fe s.mem u) ∧ rootMapOf fe t.mem u₁
        = Function.update (hitMap2 fe s.mem u₁ idx count) k none ∧ (∀ u < fe.numRoots, ∀ j <
        readRootCount fe t.mem u, readRootQuot fe t.mem u j = if u = u₁ ∧ j = idx ∧ idx + 1 < count
        then readRootQuot fe s.mem u₁ (count - 1) else readRootQuot fe s.mem u j) ∧ forestDisj fe
        w s.mem t.mem := by
  intro count prog
  have st1 := rootDeleteHit_stage1 hv hwf hcore hu hmap
  have st2 := rootDeleteHit_stage2 hv hwf hcore hu hk hmap
  let s4 := (Memory.spec 0).clientState ((Memory.spec 0).clientState ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (poolPopBackGenProg (rootPoolEnv fe, (u₁, count))))
      (hitMidProg fe u₁ idx count (vals u₁ (count - 1))))
      (btreeDeleteGenProg (rootSliceEnv fe u₁, k)))
    (writeRootHdrGenProg (fe, (2 * u₁, count - 1)))
  obtain ⟨w_rc, s0, hrh_res, hrh_st, hrh_ft, _, hrh_eq, hs0⟩ :=
    (readRootHdr_framedTriple hv (by omega : 2 * u₁ < 2 * fe.numRoots)).exists_eq
  have hf_idx := rootSlot_bitAccess_facts hv hu (st1.hidx_cnt.trans_le st1.hc_tc)
  have hrq_ft := readBitsAtGenProg_framedTriple (totalBits := totalBits) (s := s)
    (a := ⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩) (w := w) hv.w_eq.symm
    (Nat.lt_of_lt_of_le (by decide) hv.w_ge)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hf_idx.2.2.2.1) hv.frontier_le
  have h_rc : readBitsAt fe.streamBase (fe.forestBitOff + 2 * u₁ * fe.ptrBits) fe.ptrBits w s.mem =
      count := hv.w_eq ▸ rfl
  have hpp_res := (framedTriple_iff_realization.mp st1.hppb_ft).2.2.2.1
  have hft : Memory.FramedTriple w s prog (36 * fe.slabSize + 590) (forestRegion fe totalBits w)
      fun r t => r = ⟨1, readRootQuot fe s.mem u₁ idx, vals u₁ idx⟩ ∧ t = s4 := by
    dsimp only [prog, rootDeleteHitGenProg]
    refine (hrh_ft.seq (c₂ := 36 * fe.slabSize + 588) (Set.empty_subset _) ?_).mono (by omega)
      fun _ _ h => h
    rw [hrh_st, hrh_res, hrh_eq, hs0, h_rc]
    refine (hrq_ft.seq (c₂ := 36 * fe.slabSize + 586) (Set.empty_subset _) ?_).mono (by omega)
      fun _ _ h => h
    rw [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg, mkRootPoolEnvGenProg_eq,
      pure_bind]
    refine (st1.hppb_ft.seq (c₂ := 578) Set.Subset.rfl ?_).mono (by omega) fun _ _ h => h
    rw [hpp_res, ite_mem_bind]
    have hmid := st1.mid.hmid_ft
    have hmid_r := (framedTriple_iff_realization.mp hmid).2.2.2
    dsimp only [hitMidProg] at hmid hmid_r
    refine (hmid.seq (c₂ := 278) Set.Subset.rfl ?_).mono le_rfl fun _ _ h => h
    rw [hmid_r.1, hmid_r.2, mkRootSliceEnvGenProg_eq, pure_bind]
    refine (st2.hdel_ft.seq (c₂ := 4) Set.Subset.rfl ?_).mono le_rfl fun _ _ h => h
    rw [(framedTriple_iff_realization.mp st2.hdel_ft).2.2.2]
    refine (st2.hwh_ft.seq (c₂ := 0) Set.Subset.rfl ?_).mono le_rfl fun _ _ h => h
    rw [(framedTriple_iff_realization.mp st2.hwh_ft).2.2.2]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  have hc_pop_le := rootDeleteHit_cost_le (hrh_ft.mono le_rfl fun _ _ ⟨hr, ht⟩ =>
      ⟨hr.trans (hrh_eq.trans h_rc), ht.trans hs0⟩)
    (hrq_ft.mono le_rfl fun _ _ _ => trivial) hpp_res
    (memoryCost_eq_totalCost w _ _ ▸ st1.mid.hmid_ft.cost_le)
    (memoryCost_eq_totalCost w _ _ ▸ st2.hdel_ft.cost_le)
    (memoryCost_eq_totalCost w _ _ ▸ st2.hwh_ft.cost_le)
  refine hft.mono le_rfl fun r t ⟨hr, ht⟩ => ?_
  subst ht
  have hsum : ∑ u ∈ range fe.numRoots, readRootInsCount fe s4.mem u =
      ∑ u ∈ range fe.numRoots, readRootInsCount fe s.mem u :=
    Finset.sum_congr rfl fun u hu' => st2.hins4 u (Finset.mem_range.mp hu')
  have hpot4 := st2.hpot4
  dsimp only [rootForestPot, prog, count, s4] at hpot4 hc_pop_le ⊢
  rw [hsum]
  exact ⟨st2.hwf4, st2.hfr4, hr, by omega, st2.hcore4, st2.hmap4_oth, st2.hmap4_u, st2.hquot4,
    st2.hdisj4⟩

end HitVars

private theorem realizes_rootDeleteHitGen : Realizes .exact rootDeleteHitGenProg encode encode
    RootDeleteHitPre (fun _ _ => 0) := by
  realize [realizes_readRootHdrGen, realizes_readBitsAtGen, realizes_mkRootPoolEnvGen,
    realizes_poolPopBackGen, realizes_rootDeleteSwapMidGen, realizes_mkRootSliceEnvGen,
    realizes_btreeDeleteGen, realizes_writeRootHdrGen]
  all_goals
    rcases d with ⟨fe, args⟩
    obtain ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, vals, hreg, hv, hcore, hu, hk,
      hmap⟩ := h
    have hidx_cnt := ((rootMapPrefix_eq_some_iff (hcore.key_inj args.rootIdx hu)).mp hmap).1
    have hc_tc := rootCount_le_tc hcore hu
    have hc_pos : 1 ≤ _ := Nat.zero_lt_of_lt hidx_cnt
    have hf_idx := rootSlot_bitAccess_facts hv hu (hidx_cnt.trans_le hc_tc)
    have hsub := rootForest_subterms_lt_pow hv
    have har := rootForestEnvValid_arith hv
    have hnm := hv.nodeMetaBits_le
    rcases hv.w_eq with rfl
    have _ := har.2.1
    rcases hf_idx.2.2.2.2.2.2 with ⟨_, hfi_q, _, _⟩
    have hlt_mul := (Nat.add_lt_add_left (hidx_cnt.trans_le hc_tc)
      (args.rootIdx * fe.tableCap1)).trans_le (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ hu)
    have _ : args.rootIdx * fe.tableCap1 + args.idx < 2 ^ fe.w := hlt_mul.trans har.2.2.2.1
    have hrh := (framedTriple_iff_realization.mp (readRootHdr_framedTriple hv
      (by omega : 2 * args.rootIdx < 2 * fe.numRoots))).2.2.2
    have hk_w : args.key < 2 ^ fe.w := hk.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have _ := hsub.2.2.2.2.2.2.2.2.2.2.1
    have _ := hsub.2.1
    repeat first | rw [hrh.1] | rw [hrh.2] | rw [clientState_readBitsAtGenProg] |
      rw [clientState_mkRootPoolEnvGenProg] | rw [clientResult_mkRootPoolEnvGenProg] |
      rw [clientState_mkRootSliceEnvGenProg] | rw [clientResult_mkRootSliceEnvGenProg]
    try dsimp only [ReadRootHdrPre, MkRootPoolEnvPre, PoolPopBackPre, RootDeleteSwapMidPre,
      MkRootSliceEnvPre, BTreeQueryPre, WriteRootHdrPre]
    first | exact hf_idx.2.2.2.2.2.1 | assumption | fits | omega |
      exact ⟨totalBits, V, hv, by omega⟩ | exact ⟨totalBits, V, hv⟩ |
      exact ⟨totalBits, V, rootCountsOf fe s.mem, vals, hv.pool, hv.frontier_le,
        rootPoolPtrBounds_of_valid hv, hcore.pool, hu, (rootCountsOf_eq_of hu).symm, hc_pos⟩ |
      (have st1 := rootDeleteHit_stage1 hv hmem hcore hu hmap
       dsimp only [hitMidProg, readRootCount, rootCountOff] at st1 hidx_cnt hc_tc hc_pos
       try rw [(framedTriple_iff_realization.mp st1.hppb_ft).2.2.2.1]
       by_cases hbr : args.idx + 1 < readRootCount fe s.mem args.rootIdx <;>
       · dsimp only [readRootCount, rootCountOff] at hbr
         first
         | (rw [← hrh.1] at hbr
            contradiction)
         | (try rw [ite_eq_left hbr] at st1
            try rw [ite_eq_right hbr, StateTransitionSpec.clientState_pure] at st1
            first | exact ⟨totalBits, V, st1.mid.hv2, hu⟩ |
              exact ⟨totalBits, fe.nSlice, _, st1.mid.hv2.slice hu, st1.mid.hbrep2, hk⟩ |
              exact ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, _, vals, rootMapOf fe
                s.mem args.rootIdx, hreg, st1.hv1, hcore.fe_eq, st1.hpool1, hu, by omega,
                by omega, Function.update_self .., (hcore.pool.root_bounds args.rootIdx hu).2.2.2
                _ (by
                  rw [rootCountsOf_eq_of hu]
                  exact Nat.sub_lt hc_pos Nat.one_pos),
                st1.hkLast1, st1.hqLast1, st1.hins1, st1.hsl1⟩ |
              (have st2 := rootDeleteHit_stage2 hv hmem hcore hu hk hmap
               dsimp only [hitMidProg, readRootCount, rootCountOff] at st2
               try rw [ite_eq_left hbr] at st2
               try rw [ite_eq_right hbr, StateTransitionSpec.clientState_pure] at st2
               exact ⟨totalBits, V, st2.hv3, by omega, st2.hc_p⟩)))

/-! ## Section 3: Top-Level `rootDeleteGenProg` and Public Certificates -/

/-- Amortized `O(1)` deletion in root `u₁`: deletes `k` if present, returning `⟨1, qDel, vDel⟩` on
hit and `⟨0, 0, 0⟩` on miss, with `memoryCost prog s + rootForestPot fe t.mem ≤
rootForestPot fe s.mem + 1044` (lifting to `O(memoryCost + 1)` native Word-RAM instructions via
`realizes_rootDeleteGen`). -/
def rootDeleteGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog RootQueryResult
  | (fe, (u₁, k)) => do
    let se ← mkRootSliceEnvGenProg (fe, u₁)
    let (hit, idx) ← btreeLookupGenProg (se, k)
    if hit = 1 then rootDeleteHitGenProg (fe, ⟨u₁, k, idx⟩) else pure ⟨0, 0, 0⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `rootDeleteGenProg` over
`RootPointOpPre`. -/
theorem realizes_rootDeleteGen :
    Realizes .exact rootDeleteGenProg encode encode RootPointOpPre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeLookupGen, realizes_rootDeleteHitGen]
  all_goals
    rcases d with ⟨fe, ⟨u₁, k⟩⟩
    obtain ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, vals, hreg, hv, hcore, hu, hk⟩ := h
    have hbrep := validRootSlice_toBTreeSliceRep u₁ hcore.fe_eq (hcore.insCount_le u₁ hu)
      (hcore.slice_valid u₁ hu)
    obtain ⟨res_lk, _, hlk_res, hlk_st, _, _, hlk_post⟩ :=
      (btreeLookupGenProg_framedTriple (hv.slice hu) hbrep hk).exists_eq
    have hsub := rootForest_subterms_lt_pow hv
    have hnm := hv.nodeMetaBits_le
    rcases hv.w_eq with rfl
    have hk_w : k < 2 ^ fe.w := hk.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hu_w : u₁ < 2 ^ fe.w := Nat.lt_of_lt_of_le hu (by
      have := hsub.2.1
      omega)
    rw [hlk_post.1] at hlk_st
    have hlk_res' := hlk_res.trans hlk_post.2
    repeat first | rw [clientResult_mkRootSliceEnvGenProg] |
      rw [clientState_mkRootSliceEnvGenProg] | rw [hlk_st] | rw [hlk_res']
    try dsimp only [MkRootSliceEnvPre, BTreeQueryPre, RootDeleteHitPre]
    first
    | exact ⟨totalBits, V, hv, hu⟩ | fits | omega
    | exact ⟨totalBits, fe.nSlice, rootMapOf fe s.mem u₁, hv.slice hu, hbrep, hk⟩
    | (rcases hmap : rootMapOf fe s.mem u₁ k with _ | idx
       · dsimp only at hc
         rw [clientResult_mkRootSliceEnvGenProg,
           clientState_mkRootSliceEnvGenProg, hlk_res', hmap] at hc
         dsimp only at hc ⊢
         omega
       · exact ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, vals, hreg, hv, hcore, hu,
           hk, rfl⟩)

section StorageRepVars
variable {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {fe : RootForestEnv} {vals : ℕ → ℕ → ℕ}
  {rootsTbl : Fin ((canonicalSchedule h).numNodes 1) →
    StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
      ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
  (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (k : Fin (2 ^ (canonicalSchedule h).idBits 1))

private theorem rootDelete_hit_storageRep {idx : ℕ} {mem₀ mem' : ℕ → ℕ}
    (hcore : RootForestCoreRep h fe vals mem₀) (hq_tbl : ∀ u' k', ((rootsTbl u').query k').map
      (fun qv => (qv.1.val, qv.2.val)) = (rootMapOf fe mem₀ u'.val k'.val).map fun i =>
      (readRootQuot fe mem₀ u'.val i, vals u'.val i)) (hmap : rootMapOf fe mem₀ u₁.val k.val =
      some idx) (hcore' : RootForestCoreRep h fe (hitVals vals u₁.val idx (readRootCount fe mem₀
      u₁.val)) mem') (hmap'_oth : ∀ u < fe.numRoots, u ≠ u₁.val → rootMapOf fe mem' u = rootMapOf
      fe mem₀ u) (hmap'_u : rootMapOf fe mem' u₁.val = Function.update (hitMap2 fe mem₀ u₁.val idx
      (readRootCount fe mem₀ u₁.val)) k.val none) (hquot' : ∀ u < fe.numRoots, ∀ j < readRootCount
      fe mem' u, readRootQuot fe mem' u j = if u = u₁.val ∧ j = idx ∧ idx + 1 < readRootCount fe
      mem₀ u₁.val then readRootQuot fe mem₀ u₁.val (readRootCount fe mem₀ u₁.val - 1) else
      readRootQuot fe mem₀ u j) : RootStorageRep h fe (Function.update rootsTbl u₁ ((rootsTbl
      u₁).delete k)) mem' := by
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  refine ⟨_, hcore', fun u' k' => ?_⟩
  have hu' : u'.val < fe.numRoots := hcore.fe_eq ▸ u'.isLt
  rcases eq_or_ne u' u₁ with rfl | hu_ne
  · rw [Function.update_self, StorageTable.query_delete, hmap'_u]
    rcases eq_or_ne k' k with rfl | hk_ne
    · simp only [Function.update_self, Option.map_none]
    · have hne_k : k'.val ≠ k.val := Fin.val_ne_of_ne hk_ne
      rw [Function.update_of_ne hk_ne, Function.update_of_ne hne_k]
      set count := readRootCount fe mem₀ u'.val
      by_cases hsw : idx + 1 < count ∧ k'.val = readRootKey fe mem₀ u'.val (count - 1)
      · rcases hsw with ⟨hlt, hkl_eq⟩
        rw [hitMap2, ite_eq_left hlt, hkl_eq, Function.update_self, Option.map_some]
        have hq_k' : ((rootsTbl u').query k').map (fun qv => (qv.1.val, qv.2.val)) = some
            (readRootQuot fe mem₀ u'.val (count - 1), vals u'.val (count - 1)) := by
          rw [hq_tbl u' k']
          dsimp only [rootMapOf]
          rw [(rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu)).mpr ⟨by omega, hkl_eq.symm⟩,
            Option.map_some]
        have hm' := (congrFun hmap'_u k'.val).trans (by rw [Function.update_of_ne hne_k, hitMap2,
          ite_eq_left hlt, hkl_eq, Function.update_self])
        rw [hq_k', hquot' u'.val hu idx ((rootMapPrefix_eq_some_iff (hcore'.key_inj u'.val hu)).mp
          hm').1, ite_eq_left ⟨rfl, rfl, hlt⟩, hitVals, ite_eq_left hlt, Function.update_self,
          Function.update_self]
      · have hm2 := hitMap2_eq_of_ne hsw
        rw [hm2, hq_tbl u' k']
        rcases hm0 : rootMapOf fe mem₀ u'.val k'.val with _ | j
        · rfl
        · have hj_ne : j ≠ idx := fun hji => hne_k (((rootMapPrefix_eq_some_iff
            (hcore.key_inj u'.val hu)).mp hm0).2.symm.trans (hji ▸ ((rootMapPrefix_eq_some_iff
            (hcore.key_inj u'.val hu)).mp hmap).2))
          have hm' : rootMapOf fe mem' u'.val k'.val = some j := by
            rw [hmap'_u, Function.update_of_ne hne_k, hm2, hm0]
          rw [Option.map_some, Option.map_some, hquot' u'.val hu j ((rootMapPrefix_eq_some_iff
            (hcore'.key_inj u'.val hu)).mp hm').1, ite_eq_right fun h => hj_ne h.2.1, hitVals]
          split_ifs <;> first | rw [Function.update_self, Function.update_of_ne hj_ne] | rfl
  · have hne_u : u'.val ≠ u₁.val := Fin.val_ne_of_ne hu_ne
    rw [Function.update_of_ne hu_ne, hmap'_oth u'.val hu' hne_u, hq_tbl u' k']
    rcases hm0 : rootMapOf fe mem₀ u'.val k'.val with _ | j
    · rfl
    · have hm' := (congrFun (hmap'_oth u'.val hu' hne_u) k'.val).trans hm0
      rw [Option.map_some, Option.map_some, hquot' u'.val hu' j ((rootMapPrefix_eq_some_iff
          (hcore'.key_inj u'.val hu')).mp hm').1, ite_eq_right fun h => hne_u h.1, hitVals]
      split_ifs <;> first | rw [Function.update_of_ne hne_u] | rfl

private theorem rootDelete_miss_storageRep {mem : ℕ → ℕ} (hcore : RootForestCoreRep h fe vals mem)
    (hq_tbl : ∀ u' k', ((rootsTbl u').query k').map (fun qv => (qv.1.val, qv.2.val)) =
      (rootMapOf fe mem u'.val k'.val).map fun i => (readRootQuot fe mem u'.val i, vals u'.val i))
    (hmap : rootMapOf fe mem u₁.val k.val = none) :
    RootStorageRep h fe (Function.update rootsTbl u₁ ((rootsTbl u₁).delete k)) mem := by
  refine ⟨vals, hcore, fun u' k' => ?_⟩
  rcases eq_or_ne u' u₁ with rfl | hu_ne
  · rw [Function.update_self, StorageTable.query_delete]
    rcases eq_or_ne k' k with rfl | hk_ne
    · rw [Function.update_self, hmap]
      rfl
    · rw [Function.update_of_ne hk_ne, hq_tbl u' k']
  · rw [Function.update_of_ne hu_ne, hq_tbl u' k']

end StorageRepVars

private theorem rootDelete_hit_res_eq {U V n R p_min q_min p_max q_max idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {vals : ℕ → ℕ → ℕ}
    {rootsTbl : Fin ((canonicalSchedule h).numNodes 1) →
      StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
        ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {mem : ℕ → ℕ} (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (k : Fin (2 ^ (canonicalSchedule h).idBits 1)) (hq_map : ((rootsTbl u₁).query k).map
      (fun qv => (qv.1.val, qv.2.val)) = some (readRootQuot fe mem u₁.val idx, vals u₁.val idx)) :
    (⟨1, readRootQuot fe mem u₁.val idx, vals u₁.val idx⟩ : RootQueryResult) =
      match (rootsTbl u₁).query k with
      | none => ⟨0, 0, 0⟩
      | some (q, v) => ⟨1, q.val, v.val⟩ := by
  rcases hqk : (rootsTbl u₁).query k with _ | ⟨qf, vf⟩
  · rw [hqk, Option.map_none] at hq_map
    cases hq_map
  · rw [hqk, Option.map_some] at hq_map
    obtain ⟨hq_eq, hv_eq⟩ := Prod.mk.inj (Option.some.inj hq_map)
    rw [← hq_eq, ← hv_eq]

private theorem rootDelete_hit_cost_le {u₁ k idx : ℕ} {fe : RootForestEnv} {s : Memory.State}
    (hprog_eq : rootDeleteGenProg (fe, (u₁, k)) = btreeLookupGenProg (rootSliceEnv fe u₁, k) >>=
      fun (hit, idx) => if hit = 1 then rootDeleteHitGenProg (fe, ⟨u₁, k, idx⟩) else pure
      ⟨0, 0, 0⟩) (hlk_cost : memoryCost (btreeLookupGenProg (rootSliceEnv fe u₁, k)) s ≤ 262)
    (hlk_st : (Memory.spec 0).clientState s (btreeLookupGenProg (rootSliceEnv fe u₁, k)) = s)
    (hlk_res : (Memory.spec 0).clientResult s (btreeLookupGenProg (rootSliceEnv fe u₁, k)) =
      (1, idx)) : memoryCost (rootDeleteGenProg (fe, (u₁, k))) s ≤
      memoryCost (rootDeleteHitGenProg (fe, ⟨u₁, k, idx⟩)) s + 262 := by
  rw [hprog_eq, memoryCost_bind', hlk_st, hlk_res]
  dsimp only
  rw [ite_eq_left rfl]
  omega

/-- `Memory.FramedTriple` specification (`cost ≤ 36 * fe.slabSize + 852`, amortized
`memoryCost prog s + rootForestPot fe t.mem ≤ rootForestPot fe s.mem + 1044`) for
`rootDeleteGenProg`, matching `StorageTable.delete` inside `RootStorageRep` while framing disjoint
bitstream bits, and `realizes_rootDeleteGen` lifts the cost bounds to `O(memoryCost + 1)` native
Word-RAM instructions. -/
theorem rootDeleteGenProg_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl : Fin ((canonicalSchedule h).numNodes 1) → StorageTable
      ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
      ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hrep : RootStorageRep h fe rootsTbl s.mem) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (k : Fin (2 ^ (canonicalSchedule h).idBits 1)) :
    let prog := rootDeleteGenProg (fe, (u₁.val, k.val))
    let tbl' := (rootsTbl u₁).delete k
    Memory.FramedTriple w s prog (36 * fe.slabSize + 852) (Set.Ico fe.streamBase (fe.streamBase +
      packedWords totalBits 1 w)) fun res t => Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      res = (match (rootsTbl u₁).query k with | none => ⟨0, 0, 0⟩ | some (q, v) => ⟨1, q.val,
      v.val⟩) ∧ memoryCost prog s + rootForestPot fe t.mem ≤ rootForestPot fe s.mem + 1044 ∧
      RootStorageRep h fe (Function.update rootsTbl u₁ tbl') t.mem ∧ (∀ off width, (off + width ≤
      fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) → readBitsAt fe.streamBase off
      width w t.mem = readBitsAt fe.streamBase off width w s.mem) := by
  intro prog tbl'
  obtain ⟨vals, hcore, hq_tbl⟩ := hrep
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  have hk : k.val < 2 ^ fe.fpBits := hcore.fe_eq ▸ k.isLt
  have hlk := btreeLookupGenProg_framedTriple (hv.slice hu) (validRootSlice_toBTreeSliceRep
    u₁.val hcore.fe_eq (hcore.insCount_le u₁.val hu) (hcore.slice_valid u₁.val hu)) hk
  obtain ⟨_, -, _, hlk_st, hlk_res⟩ := framedTriple_iff_realization.mp hlk
  have hprog_eq : prog = btreeLookupGenProg (rootSliceEnv fe u₁.val, k.val) >>= fun (hit, idx) =>
      if hit = 1 then rootDeleteHitGenProg (fe, ⟨u₁.val, k.val, idx⟩) else pure ⟨0, 0, 0⟩ := by
    dsimp only [prog, rootDeleteGenProg]
    rw [mkRootSliceEnvGenProg_eq, pure_bind]
  have hq_map := hq_tbl u₁ k
  rcases hmap : rootMapOf fe s.mem u₁.val k.val with _ | idx
  · rw [hmap] at hq_map
    have hft : Memory.FramedTriple w s prog 262 (forestRegion fe totalBits w) fun res t =>
        res = ⟨0, 0, 0⟩ ∧ t = s := by
      rw [hprog_eq]
      refine (hlk.seq (c₂ := 0) (Set.empty_subset _) ?_).mono le_rfl fun _ _ h => h
      rw [hlk_res, hlk_st, hmap]
      dsimp only
      rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
      framed_triple
    have _ := (framedTriple_iff_realization.mp hft).2.1
    refine hft.mono (by omega) fun res t ⟨hr, ht⟩ => ?_
    subst ht
    rw [Option.map_none] at hq_map
    rw [Option.map_eq_none_iff.mp hq_map]
    exact ⟨hwf, rfl, hr, by omega, rootDelete_miss_storageRep u₁ k hcore hq_tbl hmap, fun _ _ _ =>
      rfl⟩
  · rw [hmap] at hq_map
    obtain ⟨res_h, t_h, _, hh_st, hh_eq, _, hwf_h, hfr_h, hr_h, hpot_h, hcore_h, hmap_oth, hmap_u,
      hquot_h, hdisj_h⟩ := (rootDeleteHit_framedTriple hv hwf hcore hu hk hmap).exists_eq
    have _ : memoryCost prog s ≤ memoryCost (rootDeleteHitGenProg (fe, ⟨u₁.val, k.val, idx⟩))
        s + 262 := rootDelete_hit_cost_le hprog_eq (memoryCost_eq_totalCost w _ s ▸ hlk.cost_le)
      hlk_st (by rw [hlk_res, hmap])
    have hft : Memory.FramedTriple w s prog (36 * fe.slabSize + 852) (forestRegion fe totalBits w)
        fun res t => res = res_h ∧ t = t_h := by
      rw [hprog_eq]
      refine (hlk.seq (c₂ := 36 * fe.slabSize + 590) (Set.empty_subset _) ?_).mono (by omega)
        fun _ _ h => h
      rw [hlk_res, hlk_st, hmap]
      dsimp only
      rw [ite_eq_left rfl]
      exact hh_eq
    have hres_tbl := rootDelete_hit_res_eq u₁ k hq_map
    refine hft.mono le_rfl fun res t ⟨hr, ht⟩ => ?_
    subst ht
    have _ := hh_st ▸ hpot_h
    exact ⟨hwf_h, hfr_h, hr.trans (hr_h.trans hres_tbl), by omega, rootDelete_hit_storageRep u₁ k
      hcore hq_tbl hmap hcore_h hmap_oth hmap_u hquot_h, hdisj_h⟩

attribute [irreducible] rootDeleteGenProg

/-! ## Section 4: Closed Non-Vacuity Witness -/

private example : ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ) (hreg : ValidRegime U V n R
    p_min q_min p_max q_max) (s : Memory.State), 1 < V ∧
    let fe := canonicalRootForestEnv hreg w 0 0
    0 < fe.numRoots ∧
    let emptyTbls := fun (_ : Fin ((canonicalSchedule hreg).numNodes 1)) => StorageTable.empty _ _
      ((canonicalSchedule hreg).quotUniv_pos 1) (canonicalSchedule hreg).val_pos
    let u0 : Fin ((canonicalSchedule hreg).numNodes 1) := ⟨0, (canonicalSchedule hreg).numNodes_pos
      1⟩
    let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
    Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8) (forestRegion fe
      totalBits w) fun () t₁ => RootStorageRep hreg fe emptyTbls t₁.mem ∧ Memory.FramedTriple w t₁
      (rootDeleteGenProg (fe, (u0.val, k0.val))) (36 * fe.slabSize + 852) (forestRegion fe
      totalBits w) fun res t₂ => Memory.WellFormed w t₂ ∧ t₂.frontier = s.frontier ∧ res = ⟨0, 0,
      0⟩ ∧ memoryCost (rootDeleteGenProg (fe, (u0.val, k0.val))) t₁ + rootForestPot fe t₂.mem ≤
      rootForestPot fe t₁.mem + 1044 ∧ RootStorageRep hreg fe (Function.update emptyTbls u0
      ((emptyTbls u0).delete k0)) t₂.mem := by
  set totalBits := rootForestBits (canonicalRootForestEnv witnessRegime3 0 0 0) + 1
  set w := max (2 * thresholdLogN 1 1) (Nat.clog 2 totalBits + 2)
  have htot : totalBits ≤ 2 ^ w := (Nat.le_pow_clog Nat.one_lt_two totalBits).trans
    (Nat.pow_le_pow_right Nat.two_pos (le_trans (Nat.le_add_right _ 2) (le_max_right _ _)))
  have hfitU : thresholdN 1 1 ^ 2 ≤ 2 ^ w := thresholdN_eq 1 1 ▸ Nat.pow_mul 2 (thresholdLogN 1 1)
    2 ▸ mul_comm 2 (thresholdLogN 1 1) ▸ Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)
  let s : Memory.State := { mem := fun _ => 0, frontier := packedWords totalBits 1 w }
  have hv := canonicalRootForestEnv_valid witnessRegime3 (totalBits := totalBits) (streamBase := 0)
    (forestBitOff := 0) (s := s) hfitU ((by decide : 3 ≤ 4).trans (Nat.pow_le_pow_right Nat.two_pos
      (by
        have := ValidRegime.four_le_thresholdLogN 1 1
        omega : 2 ≤ w)))
    ((Nat.zero_add _).trans_lt (Nat.lt_succ_self _)) htot (Nat.zero_add _).le
  have hwf : Memory.WellFormed w s := by
    have _ : 0 < totalBits := Nat.succ_pos _
    have _ : 96 ≤ w := hv.w_ge
    have _ := Nat.le_mul_of_pos_left totalBits (by omega : 0 < w)
    have _ : (totalBits * 1 + w - 1) / w ≤ totalBits := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul
      (by
        rw [Nat.mul_one, Nat.mul_succ]
        omega))
    have _ : totalBits * 4 ≤ 2 ^ w := (Nat.mul_le_mul_right 4 (Nat.le_pow_clog Nat.one_lt_two
      totalBits)).trans (Nat.pow_add 2 _ 2 ▸ Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))
    refine ⟨?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [s, packedWords]
    fits
  refine ⟨_, _, _, _, _, _, _, _, w, totalBits, witnessRegime3, s, by decide, hv.numRoots_pos,
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl fun _ t₁ ⟨hwf1, hfr1, _, hrep1, _⟩ =>
      ⟨hrep1, (rootDeleteGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1 ⟨0,
        (canonicalSchedule witnessRegime3).numNodes_pos 1⟩ ⟨0, Nat.two_pow_pos _⟩).mono le_rfl
        fun res t₂ ⟨hwf2, hfr2, hres, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by simpa only
          [StorageTable.query_empty] using hres, hpot2, hrep2⟩⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
end
