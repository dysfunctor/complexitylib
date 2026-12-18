/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.RealizeRand
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Top-Level Node-Seed Rejection Sampler on the Word RAM

Realizes the top-level (`ℓ = 0`) node-seed rejection sampler on the Word RAM
([LiLiangYuZhou2024], Section 5.5, Algorithm 4, `arXiv:2310.20536v1`, PDF p. 34 / printed p. 33).
Builds atop `SeedSampleBase`, `DfsCoordSpec`, `BitstreamSample`, and `RejectionLoop` for any
contiguous sentinel-padded key interval `{keyStart, ..., keyStart + len - 1}`:

1. **Deterministic top-level router check (`checkTopRouterRangeGenProg`)**: zeroes the `2 ^ s₀`
   bitstream bucket counters via `zeroBucketLoopProg`, evaluates `P.routerRound 0 θ` across
   `[keyStart, keyStart + len)` incrementing bucket loads in the bitstream, and checks all bucket
   loads against `[P.nLow 1, P.nHigh 1]` via `checkBucketRangeLoopProg`, certified with a
   `Memory.FramedTriple` specification (`checkTopRouterRange_spec`).
2. **Randomized trial and Las Vegas rejection sampler (`trialTopRouterRangeGenProg`,
   `exists_sampleTopRouterRange_code`)**: samples `P.routerSeedBits 0` uniform random bits into the
   unified bitstream, checks `IsGoodNodeSeed 0 (.top θ) S_prim`, and wraps the trial via
   `rejectionLoopCode` to produce `PMF.uniformOfFinset (goodNodeSeeds P 0 S_prim) hE` in expected
   time `O(routerSeedBits 0 + len * routerRoundCostBound P 0 n_clmul + 2 ^ branchBits 0)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleTop.TopRouterRangeEnv`,
  `encTopRouterRangeEnv`, `checkTopRouterRangeGenProg`, `CheckTopRouterRangePre`: `29`-word
  environment, deterministic checker program, and safety domain for `[keyStart, keyStart + len)`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleTop.topRouterTrialBudget`:
  pure arithmetic cost bound for a single top-level trial.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleTop.TopRouterTrialInput`,
  `encTopRouterTrialInput`, `trialTopRouterRangeGenProg`, `TrialTopRouterRangePre`: `34`-word
  trial input structure, randomized trial program, and safety domain.

## Main results

* `checkTopRouterRange_spec`: deterministic `Memory.FramedTriple` correctness, cost, and framing
  specification for `checkTopRouterRangeGenProg`.
* `realizesRand_trialTopRouterRange`: parameter-free `RealizesRand .exact` certificate for
  `trialTopRouterRangeGenProg`.
* `exists_sampleTopRouterRange_code`: unconditional parameter-free (`¬ReadsWidth`) Las Vegas
  rejection sampler on `Code .standard` returning a uniformly distributed good top-level seed.

## Implementation notes

An inline checked `private example` in Section 3 inhabits `TopRouterRangeEnv`,
`CheckTopRouterRangePre`, `checkTopRouterRange_spec`, `TopRouterTrialInput`, and
`TrialTopRouterRangePre` on a concrete 2-level `TreeSchedule` via
`initClmulTabGenProg_framedTriple`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleTop

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.Probability Finset
open scoped ENNReal

/-! ## Section 1: Top-Level `ℓ = 0` Router Checker on Contiguous Key Range -/

/-- Runtime environment for checking `IsGoodNodeSeed 0` on `{keyStart, ..., keyStart + len - 1}`. -/
structure TopRouterRangeEnv where
  /-- Level-`0` router evaluator parameters. -/
  rp : RouterEvalParams
  /-- Bitstream bucket-count descriptor (`numBuckets = 2 ^ branchBits`). -/
  cnt : BucketCntEnv
  /-- Top-level branching bit width `P.branchBits 0`. -/
  branchBits : ℕ
  /-- Bitmask `2 ^ branchBits - 1`. -/
  maskBranch : ℕ
  /-- First key in `[0, P.paddedUniv)`. -/
  keyStart : ℕ
  /-- Number of contiguous keys `[keyStart, keyStart + len)`. -/
  len : ℕ
  /-- Lower load bound `P.nLow 1`. -/
  nLow1 : ℕ
  /-- Upper load bound `P.nHigh 1`. -/
  nHigh1 : ℕ
  deriving DecidableEq

/-- Faithful `29`-word register encoding of `TopRouterRangeEnv`. -/
word_enc_structure encTopRouterRangeEnv : TopRouterRangeEnv where
  rp : encRouterEvalParams,
  cnt : encBucketCntEnv,
  branchBits : wordWords,
  maskBranch : wordWords,
  keyStart : wordWords,
  len : wordWords,
  nLow1 : wordWords,
  nHigh1 : wordWords

instance : WordEncoding TopRouterRangeEnv := ⟨29, encTopRouterRangeEnv⟩

private noncomputable def topBktAt (P : TreeSchedule) (θ : P.RouterSeed 0)
    (keyStart len : ℕ) (hkl : keyStart + len ≤ P.paddedUniv) (i : ℕ) : ℕ :=
  if hi : i < len then
    let z : Fin (P.routerRightUniv 0) :=
      ⟨(keyStart + i) / 2 ^ P.branchBits 0,
        Nat.div_lt_of_lt_mul (P.two_pow_branchBits_mul_routerRightUniv_zero.symm ▸ (by omega))⟩
    ((keyStart + i) % 2 ^ P.branchBits 0) ^^^ (P.routerRound 0 θ z).val
  else 0

private theorem card_filter_range_eq_bucketLoad (P : TreeSchedule) (θ : P.RouterSeed 0)
    (keyStart len : ℕ) (hkl : keyStart + len ≤ P.paddedUniv) (b : Fin (2 ^ P.branchBits 0)) :
    #(Finset.range len |>.filter fun i => topBktAt P θ keyStart len hkl i = b.val) =
      FeistelPerm.bucketLoad (P.routerRound 0 θ)
        (Finset.univ.image fun i : Fin len =>
          FeistelPerm.mixedDomainEquiv (P.branchBits 0) (P.routerRightUniv 0)
            ⟨keyStart + i.val,
              P.two_pow_branchBits_mul_routerRightUniv_zero.symm ▸ (by omega)⟩) b := by
  let toPrim : Fin len → P.PrimId 0 := fun i =>
    FeistelPerm.mixedDomainEquiv (P.branchBits 0) (P.routerRightUniv 0)
      ⟨keyStart + i.val, P.two_pow_branchBits_mul_routerRightUniv_zero.symm ▸ (by omega)⟩
  have hinj : Function.Injective toPrim := fun i j hij => by
    have hv := congrArg Fin.val ((FeistelPerm.mixedDomainEquiv _ _).injective hij)
    exact Fin.ext (by
      dsimp only at hv
      omega)
  have hz_eq (i : ℕ) (hi : i < len) :
      (FeistelPerm.feistelHead (P.routerRound 0 θ) (toPrim ⟨i, hi⟩)).val =
        ((keyStart + i) % 2 ^ P.branchBits 0) ^^^
          (P.routerRound 0 θ ⟨(keyStart + i) / 2 ^ P.branchBits 0,
            Nat.div_lt_of_lt_mul
              (P.two_pow_branchBits_mul_routerRightUniv_zero.symm ▸ (by omega))⟩).val := by
    rw [FeistelPerm.val_feistelHead]
    have h2 : (toPrim ⟨i, hi⟩).2 = ⟨(keyStart + i) / 2 ^ P.branchBits 0,
        Nat.div_lt_of_lt_mul
          (P.two_pow_branchBits_mul_routerRightUniv_zero.symm ▸ (by omega))⟩ := Fin.ext rfl
    rw [h2]
    rfl
  refine Finset.card_bij
    (fun i hi => toPrim ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi => by
      obtain ⟨hir, hbv⟩ := Finset.mem_filter.mp hi
      have hi' := Finset.mem_range.mp hir
      dsimp only [topBktAt] at hbv
      rw [dite_eq_left hi'] at hbv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Fin.ext ((hz_eq i hi').trans hbv)⟩)
    (fun _ _ _ _ heq => congrArg Fin.val (hinj heq))
    (fun p hp => by
      obtain ⟨hpm, hpb⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hpm
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, rfl⟩
      dsimp only [topBktAt]
      rw [dite_eq_left hi]
      exact (hz_eq i hi).symm.trans (congrArg Fin.val hpb))

private def topRangeCntStepProg : TopRouterRangeEnv × ℕ → Memory.Prog ℕ
  | (e, i) => do
    let key := e.keyStart + i
    let lo := key &&& e.maskBranch
    let hi := key >>> e.branchBits
    let r ← routerRoundGenProg (e.rp, hi)
    let b := lo ^^^ r
    let cur ← readBitsAtGenProg
      ⟨e.cnt.streamBase, e.cnt.cntBitOff + b * e.cnt.cntBits, e.cnt.cntBits, e.cnt.w⟩
    writeBitsAtGenProg
      (⟨e.cnt.streamBase, e.cnt.cntBitOff + b * e.cnt.cntBits, e.cnt.cntBits, e.cnt.w⟩,
        cur + 1)
    pure (i + 1)

private def TopRangeCntStepPre (w : ℕ) : TopRouterRangeEnv × ℕ → Memory.State → Prop
  | (e, i), s =>
    ∃ totalBits,
      i < e.len ∧ Fits w (e.keyStart + e.len) ∧
      e.maskBranch = 2 ^ e.branchBits - 1 ∧
      e.cnt.numBuckets = 2 ^ e.branchBits ∧
      BucketCntValid w totalBits e.cnt s ∧
      RouterRoundPre w (e.rp, (e.keyStart + i) >>> e.branchBits) s ∧
      (let r := (Memory.spec 0).clientResult s
          (routerRoundGenProg (e.rp, (e.keyStart + i) >>> e.branchBits))
       let s₁ := (Memory.spec 0).clientState s
          (routerRoundGenProg (e.rp, (e.keyStart + i) >>> e.branchBits))
       let b := ((e.keyStart + i) &&& e.maskBranch) ^^^ r
       r < 2 ^ e.branchBits ∧ s₁.frontier = s.frontier ∧
       readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits)
         e.cnt.cntBits w s₁.mem + 1 < 2 ^ e.cnt.cntBits)

private theorem realizes_topRangeCntStep :
    Realizes .exact topRangeCntStepProg
      (WordEncoding.encode (α := TopRouterRangeEnv × ℕ))
      (WordEncoding.encode (α := ℕ))
      TopRangeCntStepPre (fun _ _ => 0) := by
  have hrr := realizes_routerRoundGen
  have hr := realizes_readBitsAtGen
  have hw0 := realizes_writeBitsAtGen
  realize
  all_goals (
    rcases d with ⟨e, i⟩
    obtain ⟨totalBits, hi_lt, hfit_kl, hmb_eq, hnb_eq,
      ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr⟩, hrr_pre, hr_lt, hfr1, hcur_lt⟩ := h
    set key := e.keyStart + i
    set lo := key &&& e.maskBranch
    set r := (Memory.spec 0).clientResult s (routerRoundGenProg (e.rp, key >>> e.branchBits))
    set s₁ := (Memory.spec 0).clientState s (routerRoundGenProg (e.rp, key >>> e.branchBits))
    have hnb_le_tb : e.cnt.numBuckets ≤ totalBits :=
      (Nat.le_mul_of_pos_right _ hcb1).trans (by omega)
    have hbb_w : e.branchBits < e.cnt.w :=
      (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp ((hnb_eq ▸ hnb_le_tb).trans_lt hfit_tb)
    have hlo_lt : lo < 2 ^ e.branchBits := by
      dsimp only [lo]
      rw [hmb_eq, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpos_lt : e.cnt.cntBitOff + (lo ^^^ r) * e.cnt.cntBits < totalBits := by
      have hm' : (lo ^^^ r) * e.cnt.cntBits + e.cnt.cntBits ≤ e.cnt.numBuckets * e.cnt.cntBits := by
        have hb_lt : lo ^^^ r < e.cnt.numBuckets := hnb_eq.symm ▸ Nat.xor_lt_two_pow hlo_lt hr_lt
        stride_omega
      omega
    have hpow_le : 2 ^ e.cnt.cntBits ≤ 2 ^ e.cnt.w := Nat.pow_le_pow_right Nat.two_pos hcbw
    have hpow_bb : 2 ^ e.branchBits < 2 ^ e.cnt.w := Nat.pow_lt_pow_right Nat.one_lt_two hbb_w
    have hkey_lt : key < 2 ^ e.cnt.w := lt_of_lt_of_le (by omega) hfit_kl.le
    try rw [clientState_readBitsAtGenProg]
    try rw [clientResult_readBitsAtGenProg]
    first
      | exact hrr_pre
      | exact hkey_lt
      | exact (Nat.xor_lt_two_pow hlo_lt hr_lt).trans hpow_bb
      | exact ⟨totalBits, rfl, by omega, hcbw, hpos_lt, hfr1.symm ▸ hfr⟩
      | exact hcur_lt.trans_le hpow_le
      | exact hpos_lt.trans hfit_tb
      | exact lt_of_le_of_lt (by omega : i + 1 ≤ e.keyStart + e.len) hfit_kl)

private def topRangeCntLoopProg : (TopRouterRangeEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, b), fuel) => iterate topRangeCntStepProg e fuel b

private theorem realizes_topRangeCntLoop :
    Realizes .exact topRangeCntLoopProg
      (WordEncoding.encode (α := (TopRouterRangeEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((e, b), fuel) s => iterationSafe topRangeCntStepProg TopRangeCntStepPre w e fuel b s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := TopRouterRangeEnv))
    (WordEncoding.encode (α := ℕ)) realizes_topRangeCntStep fun _ _ => by
      dsimp only [topRangeCntStepProg]
      prog_cost [memoryCost_readBitsAtGenProg, memoryCost_writeBitsAtGenProg]

/-- Check whether level-`0` router extracted from `e.rp` induces good bucket loads on
`[e.keyStart, e.keyStart + e.len)`. Returns `1` iff every bucket count lies in
`[e.nLow1, e.nHigh1]`. -/
def checkTopRouterRangeGenProg : TopRouterRangeEnv → Memory.Prog ℕ
  | e => do
    let _ ← zeroBucketLoopProg ((e.cnt, 0), e.cnt.numBuckets)
    let _ ← topRangeCntLoopProg ((e, 0), e.len)
    let res ← checkBucketRangeLoopProg (((⟨e.cnt, e.nLow1, e.nHigh1⟩, (0, 1)), e.cnt.numBuckets))
    pure res.2

/-- Safety domain for `checkTopRouterRangeGenProg`. -/
def CheckTopRouterRangePre (w : ℕ) : TopRouterRangeEnv → Memory.State → Prop
  | e, s =>
    ZeroBucketLoopPre w ((e.cnt, 0), e.cnt.numBuckets) s ∧
    (let s₁ := (Memory.spec 0).clientState s (zeroBucketLoopProg ((e.cnt, 0), e.cnt.numBuckets))
     let s₂ := (Memory.spec 0).clientState s₁ (topRangeCntLoopProg ((e, 0), e.len))
     iterationSafe topRangeCntStepProg TopRangeCntStepPre w e e.len 0 s₁ ∧
     CheckBucketLoopPre w ((⟨e.cnt, e.nLow1, e.nHigh1⟩, (0, 1)), e.cnt.numBuckets) s₂)

private theorem realizes_checkTopRouterRange :
    Realizes .exact checkTopRouterRangeGenProg
      (WordEncoding.encode (α := TopRouterRangeEnv))
      (WordEncoding.encode (α := ℕ))
      CheckTopRouterRangePre (fun _ _ => 0) := by
  have hz := realizes_zeroBucketLoop
  have hc := realizes_topRangeCntLoop
  have hb := realizes_checkBucketRangeLoop
  realize
  all_goals (
    have ⟨hz_pre, hc_safe, hb_pre⟩ := h
    have ⟨totalBits, ⟨hw_eq, hcb1, hcbw, _, _, _⟩, _⟩ := hz_pre
    have hw_pos : 0 < w := Nat.lt_of_lt_of_le hcb1 hcbw
    first
      | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne'
      | exact hz_pre
      | exact hc_safe
      | exact hb_pre)

private noncomputable def topCntPrefix (P : TreeSchedule) (θ : P.RouterSeed 0)
    (keyStart len : ℕ) (hkl : keyStart + len ≤ P.paddedUniv) (k b : ℕ) : ℕ :=
  #(Finset.range k |>.filter fun i => topBktAt P θ keyStart len hkl i = b)

private theorem topCntPrefix_writeBitsAt {P : TreeSchedule} {θ : P.RouterSeed 0}
    {w totalBits streamBase scratchBase cntBitOff cntBits keyStart len k b cur : ℕ}
    {hkl_le : keyStart + len ≤ P.paddedUniv} {s s_r : Memory.State}
    (hw_pos : 0 < w) (hcbw : cntBits ≤ w) (hcb1 : 1 ≤ cntBits)
    (hdisj_sc : scratchBase ≤ streamBase)
    (hcnt_bd : cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ totalBits)
    (hpos_lt : cntBitOff + b * cntBits < totalBits)
    (hb_lt : b < 2 ^ P.branchBits 0) (hk_eq : topBktAt P θ keyStart len hkl_le k = b)
    (hcur_lt : cur + 1 < 2 ^ cntBits) (hcur_eq : cur = topCntPrefix P θ keyStart len hkl_le k b)
    (hrp_wf : Memory.WellFormed w s_r) (hrp_st : ∀ a, streamBase ≤ a →
      a < streamBase + packedWords totalBits 1 w → s_r.mem a = s.mem a)
    (hrp_low : ∀ a, a < scratchBase → s_r.mem a = s.mem a)
    (hcnt : ∀ j < 2 ^ P.branchBits 0,
      readBitsAt streamBase (cntBitOff + j * cntBits) cntBits w s.mem =
        topCntPrefix P θ keyStart len hkl_le k j) :
    let mem' := writeBitsAt streamBase (cntBitOff + b * cntBits) cntBits w s_r.mem (cur + 1)
    Memory.WellFormed w { mem := mem', frontier := s_r.frontier } ∧
    (∀ j < 2 ^ P.branchBits 0,
      readBitsAt streamBase (cntBitOff + j * cntBits) cntBits w mem' =
        topCntPrefix P θ keyStart len hkl_le (k + 1) j) ∧
    (∀ a < scratchBase, mem' a = s.mem a) := by
  refine ⟨hrp_wf.writeBitsAt hcbw (cur + 1), fun j hj => ?_, fun a ha => ?_⟩
  · have hpref_succ : topCntPrefix P θ keyStart len hkl_le (k + 1) j =
        topCntPrefix P θ keyStart len hkl_le k j + if j = b then 1 else 0 := by
      dsimp only [topCntPrefix]
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hjb : j = b
      · subst hjb
        rw [hk_eq, ite_eq_left rfl, Finset.card_insert_of_notMem (fun hm => by
          have := (Finset.mem_filter.mp hm).1
          simp only [Finset.mem_range, lt_self_iff_false] at this), ite_eq_left rfl]
      · rw [ite_eq_right (fun he => hjb (hk_eq ▸ he).symm), ite_eq_right hjb, Nat.add_zero]
    rw [hpref_succ]
    by_cases hjb : j = b
    · subst hjb
      rw [ite_eq_left rfl, ← hcur_eq]
      exact readBitsAt_writeBitsAt_self _ _ _ _ _ hcur_lt
    · rw [ite_eq_right hjb, Nat.add_zero]
      have hdisj : (cntBitOff + j * cntBits) + cntBits ≤ cntBitOff + b * cntBits ∨
          (cntBitOff + b * cntBits) + cntBits ≤ cntBitOff + j * cntBits := by
        rcases lt_or_gt_of_ne hjb with hlt | hgt <;> [left; right] <;> stride_omega
      have hj_lt : cntBitOff + j * cntBits < totalBits := by
        have := Nat.mul_le_mul_right cntBits hj
        rw [Nat.succ_mul] at this
        omega
      rw [readBitsAt_writeBitsAt_of_disjoint hw_pos hdisj.symm,
        readBitsAt_congr hw_pos hj_lt hrp_st]
      exact hcnt j hj
  · rw [writeBitsAt_outside hw_pos hpos_lt _ _ (fun ⟨h1, _⟩ => by omega), hrp_low a ha]

private theorem topRangeCntStep_framed {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul cntBitOff cntBits
      keyStart len k : ℕ} {s : Memory.State}
    (hr₀ : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    (hwf₀ : Memory.WellFormed w s)
    (hdisj_cl : clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w ≤ streamBase)
    (hdisj_sc : scratchBase ≤ streamBase)
    (hseed_bd : seedBitOff + P.routerSeedBits 0 ≤ totalBits)
    (hcb1 : 1 ≤ cntBits) (hcbw : cntBits ≤ w)
    (hcnt_bd : cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ totalBits)
    (hk : k < len) (hlen_lt : len < 2 ^ cntBits) (hkl_le : keyStart + len ≤ P.paddedUniv)
    (hfit_kl : Fits w (keyStart + len))
    {θ : P.RouterSeed 0}
    (hθ : extractRouterSeed P 0 streamBase seedBitOff n_clmul w s.mem = θ)
    (hcnt : ∀ b < 2 ^ P.branchBits 0,
      readBitsAt streamBase (cntBitOff + b * cntBits) cntBits w s.mem =
        topCntPrefix P θ keyStart len hkl_le k b) :
    let e : TopRouterRangeEnv :=
      { rp := mkRouterEvalParams P 0 w streamBase seedBitOff clmulBase scratchBase n_clmul
        cnt := ⟨w, streamBase, cntBitOff, cntBits, 2 ^ P.branchBits 0⟩
        branchBits := P.branchBits 0, maskBranch := 2 ^ P.branchBits 0 - 1
        keyStart := keyStart, len := len, nLow1 := P.nLow 1, nHigh1 := P.nHigh 1 }
    let S := routerScratchSet w e.rp ∪ Set.Ico streamBase (streamBase + packedWords totalBits 1 w)
    TopRangeCntStepPre w (e, k) s ∧
    Memory.FramedTriple w s (topRangeCntStepProg (e, k)) (routerRoundCostBound P 0 n_clmul + 6) S
      fun st' s' =>
        st' = k + 1 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s' ∧
        (∀ b < 2 ^ P.branchBits 0,
          readBitsAt streamBase (cntBitOff + b * cntBits) cntBits w s'.mem =
            topCntPrefix P θ keyStart len hkl_le (k + 1) b) ∧
        (∀ a, a < scratchBase → s'.mem a = s.mem a) ∧
        (∀ off width, off < totalBits →
          (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ off) →
          readBitsAt streamBase off width w s'.mem = readBitsAt streamBase off width w s.mem) := by
  classical
  intro e S
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le hcb1 hcbw
  let z : Fin (P.routerRightUniv 0) := ⟨(keyStart + k) / 2 ^ P.branchBits 0,
    Nat.div_lt_of_lt_mul (P.two_pow_branchBits_mul_routerRightUniv_zero.symm ▸ (by omega))⟩
  obtain ⟨hrp_pre, hrp_ft⟩ := routerRoundProg_spec hr₀ hwf₀
    (lt_of_lt_of_le (by decide) P.two_le_depth) hseed_bd z
    (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (by omega) hfit_kl.le))
  obtain ⟨r_val, s_r, hrp_res, hs_r, hrp_ft_eq, -, hrp_res_eq,
      hrp_fr, hrp_wf, hrp_rdy, hrp_st, hrp_low⟩ := hrp_ft.exists_eq
  have hshr_eq : (keyStart + k) >>> P.branchBits 0 = z.val := Nat.shiftRight_eq_div_pow _ _
  have hlo_eq : (keyStart + k) &&& (2 ^ P.branchBits 0 - 1) = (keyStart + k) % 2 ^ P.branchBits 0 :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  set b := ((keyStart + k) % 2 ^ P.branchBits 0) ^^^ (P.routerRound 0 θ z).val
  have hb_lt : b < 2 ^ P.branchBits 0 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (P.routerRound 0 θ z).isLt
  have hbc_le : b * cntBits + cntBits ≤ 2 ^ P.branchBits 0 * cntBits :=
    Nat.succ_mul b cntBits ▸ Nat.mul_le_mul_right cntBits hb_lt
  have hpos_lt : cntBitOff + b * cntBits < totalBits := by omega
  have hcur_eq : readBitsAt streamBase (cntBitOff + b * cntBits) cntBits w s_r.mem =
      topCntPrefix P θ keyStart len hkl_le k b :=
    (readBitsAt_congr hw_pos hpos_lt hrp_st).trans (hcnt b hb_lt)
  have hcur_lt : topCntPrefix P θ keyStart len hkl_le k b + 1 < 2 ^ cntBits :=
    (Nat.succ_le_succ ((Finset.card_filter_le (Finset.range k)
      (fun i => topBktAt P θ keyStart len hkl_le i = b)).trans (Finset.card_range k).le)).trans_lt
      (Nat.lt_of_le_of_lt hk hlen_lt)
  have hr_val : r_val = (P.routerRound 0 θ z).val := hrp_res_eq.trans (by rw [hθ])
  have hrp_ft' : Memory.FramedTriple w s
      (routerRoundGenProg (e.rp, (keyStart + k) >>> P.branchBits 0))
      (routerRoundCostBound P 0 n_clmul) (routerScratchSet w e.rp)
      fun r' t' => r' = (P.routerRound 0 θ z).val ∧ t' = s_r :=
    (hshr_eq.symm ▸ hrp_ft_eq).mono le_rfl fun _ _ ⟨h1, h2⟩ => ⟨h1.trans hr_val, h2⟩
  have hfr_r := hrp_fr.symm ▸ hr₀.hfr_st
  have hrd_ft := readBitsAtGenProg_framedTriple
    (a := ⟨streamBase, cntBitOff + b * cntBits, cntBits, w⟩)
    (totalBits := totalBits) rfl hw_pos hpos_lt hfr_r
  have hwr_ft := writeBitsAtGenProg_framedTriple_unit (w := w) (base := streamBase)
    (endBit := totalBits) (bitPos := cntBitOff + b * cntBits) (width := cntBits)
    (val := topCntPrefix P θ keyStart len hkl_le k b + 1) hcbw hpos_lt hrp_wf hfr_r
  refine ⟨⟨totalBits, hk, hfit_kl, rfl, rfl, ⟨rfl, hcb1, hcbw, hr₀.hfit_tb, hcnt_bd, hr₀.hfr_st⟩,
      hshr_eq ▸ hrp_pre, hshr_eq ▸ hrp_res ▸ hr_val ▸ (P.routerRound 0 θ z).isLt,
      hshr_eq ▸ hs_r.symm ▸ hrp_fr, by
        rw [hlo_eq, hshr_eq, hrp_res, hr_val, hs_r]
        exact hcur_eq.symm ▸ hcur_lt⟩, ?_⟩
  unfold topRangeCntStepProg
  dsimp only [e]
  framed_triple [hlo_eq, hcur_eq]
  · exact Set.subset_union_left
  · have hbkt : topBktAt P θ keyStart len hkl_le k = b := by
      dsimp only [topBktAt]
      exact dite_eq_left hk
    obtain ⟨hwf', hcnt', hlow'⟩ := topCntPrefix_writeBitsAt hw_pos hcbw hcb1 hdisj_sc
      hcnt_bd hpos_lt hb_lt hbkt hcur_lt rfl hrp_wf hrp_st hrp_low hcnt
    exact ⟨rfl, hrp_fr, hwf', hrp_rdy.congr_outside le_rfl (fun a _ _ =>
        writeBitsAt_outside hw_pos hpos_lt _ _ (fun ⟨h1, _⟩ => by omega)), hcnt', hlow',
      fun off width hlt hob => (readBitsAt_writeBitsAt_of_disjoint hw_pos
        (by rcases hob with h1 | h2 <;> [right; left] <;> omega) _ _).trans
        (readBitsAt_congr hw_pos hlt hrp_st)⟩

private theorem topRangeCntLoop_iter_spec {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul cntBitOff cntBits
      keyStart len : ℕ} {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_cl : clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w ≤ streamBase)
    (hdisj_sc : scratchBase ≤ streamBase)
    (hseed_bd : seedBitOff + P.routerSeedBits 0 ≤ totalBits)
    (hcb1 : 1 ≤ cntBits) (hcbw : cntBits ≤ w)
    (hcnt_bd : cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ totalBits)
    (hdisj_seed_cnt : seedBitOff + P.routerSeedBits 0 ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ seedBitOff)
    (hlen_lt : len < 2 ^ cntBits)
    (hkl_le : keyStart + len ≤ P.paddedUniv)
    (hfit_kl : Fits w (keyStart + len))
    (hzero : ∀ b < 2 ^ P.branchBits 0,
      readBitsAt streamBase (cntBitOff + b * cntBits) cntBits w s₀.mem = 0) :
    let e : TopRouterRangeEnv :=
      { rp := mkRouterEvalParams P 0 w streamBase seedBitOff clmulBase scratchBase n_clmul
        cnt := ⟨w, streamBase, cntBitOff, cntBits, 2 ^ P.branchBits 0⟩
        branchBits := P.branchBits 0
        maskBranch := 2 ^ P.branchBits 0 - 1
        keyStart := keyStart
        len := len
        nLow1 := P.nLow 1
        nHigh1 := P.nHigh 1 }
    let θ := extractRouterSeed P 0 streamBase seedBitOff n_clmul w s₀.mem
    let S := routerScratchSet w e.rp ∪ Set.Ico streamBase (streamBase + packedWords totalBits 1 w)
    iterationSafe topRangeCntStepProg TopRangeCntStepPre w e len 0 s₀ ∧
    Memory.FramedTriple w s₀ (topRangeCntLoopProg ((e, 0), len))
      (len * (routerRoundCostBound P 0 n_clmul + 6)) S fun _ s' =>
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s' ∧
      (∀ b < 2 ^ P.branchBits 0,
        readBitsAt streamBase (cntBitOff + b * cntBits) cntBits w s'.mem =
          topCntPrefix P θ keyStart len hkl_le len b) ∧
      (∀ a, a < scratchBase → s'.mem a = s₀.mem a) ∧
      (∀ off width, off < totalBits →
        (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ off) →
        readBitsAt streamBase off width w s'.mem = readBitsAt streamBase off width w s₀.mem) := by
  classical
  intro e θ S
  have hcl_le_w : clmulChunkBits n_clmul ≤ w := by
    have := hr.h2bTri_lt
    omega
  let inv (k st : ℕ) (s : Memory.State) : Prop :=
    st = k ∧ s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
    SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s ∧
    (∀ b < 2 ^ P.branchBits 0,
      readBitsAt streamBase (cntBitOff + b * cntBits) cntBits w s.mem =
        topCntPrefix P θ keyStart len hkl_le k b) ∧
    (∀ a, a < scratchBase → s.mem a = s₀.mem a) ∧
    (∀ off width, off < totalBits →
      (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ off) →
      readBitsAt streamBase off width w s.mem = readBitsAt streamBase off width w s₀.mem)
  have hL : iterationSafe topRangeCntStepProg TopRangeCntStepPre w e len 0 s₀ ∧
      Memory.FramedTriple w s₀ (iterate topRangeCntStepProg e len 0)
        ((routerRoundCostBound P 0 n_clmul + 6) * len) S fun _ s' =>
        s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
        SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s' ∧
        (∀ b < 2 ^ P.branchBits 0,
          readBitsAt streamBase (cntBitOff + b * cntBits) cntBits w s'.mem =
            topCntPrefix P θ keyStart len hkl_le len b) ∧
        (∀ a, a < scratchBase → s'.mem a = s₀.mem a) ∧
        (∀ off width, off < totalBits →
          (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ off) →
          readBitsAt streamBase off width w s'.mem = readBitsAt streamBase off width w s₀.mem) :=
    Memory.FramedTriple.iterate (w := w) (s := s₀) (S := S)
      (c := routerRoundCostBound P 0 n_clmul + 6) (n := len) (a₀ := 0) inv
      ⟨rfl, rfl, hwf₀, hr, fun b hb => by
          rw [hzero b hb]
          dsimp only [topCntPrefix]
          simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty],
        fun _ _ => rfl, fun _ _ _ _ => rfl⟩
      (fun k hk st s ⟨hst, hsfr, hswf, hsr, hcnt, hlow, hbits⟩ _ => by
        subst st
        have hseed_eq : extractRouterSeed P 0 streamBase seedBitOff n_clmul w s.mem = θ :=
          extractRouterSeed_congr_bits P
            (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_le_w)
            (fun hdt => ⟨(hr.dt_charBits_lt_w hseed_bd hdt).le,
              (hr.branchBits_lt (lt_of_lt_of_le (by decide) P.two_le_depth)).le⟩)
            fun pos h1 h2 =>
            hbits pos 1 (by omega)
              (by rcases hdisj_seed_cnt with h1' | h2' <;> [left; right] <;> omega)
        obtain ⟨hpre, hft⟩ := topRangeCntStep_framed hsr hswf hdisj_cl hdisj_sc hseed_bd
          hcb1 hcbw hcnt_bd hk hlen_lt hkl_le hfit_kl hseed_eq hcnt
        refine ⟨hpre, hft.mono le_rfl fun st' s' ⟨hst', hfr', hwf', hrdy', hcnt', hlow', hbits'⟩ =>
          ⟨hst', hfr'.trans hsfr, hwf', hrdy', hcnt', fun a ha => (hlow' a ha).trans (hlow a ha),
            fun off width hlt hob => (hbits' off width hlt hob).trans (hbits off width hlt hob)⟩⟩)
      fun _ _ ⟨_, hfr, hwf, hrdy, hcnt, hlow, hbits⟩ _ => ⟨hfr, hwf, hrdy, hcnt, hlow, hbits⟩
  dsimp only [topRangeCntLoopProg]
  refine ⟨hL.1, hL.2.mono (Nat.mul_comm _ _).le fun _ _ h => h⟩

/-- Framed specification of `checkTopRouterRangeGenProg` on `[keyStart, keyStart + len)`. -/
theorem checkTopRouterRange_spec {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul cntBitOff cntBits
      keyStart len : ℕ} {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_cl : clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w ≤ streamBase)
    (hdisj_sc : scratchBase ≤ streamBase)
    (hseed_bd : seedBitOff + P.routerSeedBits 0 ≤ totalBits)
    (hcb1 : 1 ≤ cntBits) (hcbw : cntBits ≤ w)
    (hcnt_bd : cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ totalBits)
    (hdisj_seed_cnt : seedBitOff + P.routerSeedBits 0 ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ seedBitOff)
    (hlen_lt : len < 2 ^ cntBits)
    (hkl_le : keyStart + len ≤ P.paddedUniv)
    (hfit_kl : Fits w (keyStart + len)) :
    let e : TopRouterRangeEnv :=
      { rp := mkRouterEvalParams P 0 w streamBase seedBitOff clmulBase scratchBase n_clmul
        cnt := ⟨w, streamBase, cntBitOff, cntBits, 2 ^ P.branchBits 0⟩
        branchBits := P.branchBits 0
        maskBranch := 2 ^ P.branchBits 0 - 1
        keyStart := keyStart
        len := len
        nLow1 := P.nLow 1
        nHigh1 := P.nHigh 1 }
    let prog := checkTopRouterRangeGenProg e
    let θ := extractRouterSeed P 0 streamBase seedBitOff n_clmul w s₀.mem
    let S := routerScratchSet w e.rp ∪ Set.Ico streamBase (streamBase + packedWords totalBits 1 w)
    let S_prim : Finset (P.PrimId 0) :=
      Finset.univ.image fun i : Fin len =>
        FeistelPerm.mixedDomainEquiv (P.branchBits 0) (P.routerRightUniv 0)
          ⟨keyStart + i.val,
            P.two_pow_branchBits_mul_routerRightUniv_zero.symm ▸
              lt_of_lt_of_le (Nat.add_lt_add_left i.isLt keyStart) hkl_le⟩
    CheckTopRouterRangePre w e s₀ ∧
    Memory.FramedTriple w s₀ prog
      (6 * 2 ^ P.branchBits 0 + len * (routerRoundCostBound P 0 n_clmul + 6)) S fun res s' =>
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s' ∧
      (res = 0 ∨ res = 1) ∧
      (res = 1 ↔ P.IsGoodNodeSeed 0 (.top θ) S_prim) ∧
      (∀ a, a < scratchBase → s'.mem a = s₀.mem a) ∧
      (∀ off width, off < totalBits →
        (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ off) →
        readBitsAt streamBase off width w s'.mem = readBitsAt streamBase off width w s₀.mem) := by
  classical
  intro e prog θ S S_prim
  have hcl_le_w : clmulChunkBits n_clmul ≤ w :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt hr.h2bTri_lt |>.le
  have hfr_st := hr.hfr_st
  have hcv0 : BucketCntValid w totalBits e.cnt s₀ :=
    ⟨rfl, hcb1, hcbw, hr.hfit_tb, hcnt_bd, hfr_st⟩
  obtain ⟨hz_pre, hz_ft⟩ := zeroBucketLoop_spec hcv0 hwf₀
  obtain ⟨_, s₁, _, hs₁_eq, hz_ft_eq, hz_mod, hz_fr, hz_wf, hz_zero, hz_bits⟩ := hz_ft.exists_eq
  have hz_out : ∀ a, a < scratchBase → s₁.mem a = s₀.mem a := fun a ha =>
    hz_mod.2 a (by omega) fun ⟨h1, _⟩ => by
      dsimp only [e] at h1
      omega
  have hr1 : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₁ :=
    hr.congr_outside hz_fr.symm.le fun a _ ha2 =>
      hz_mod.2 a (by omega) fun ⟨h1, _⟩ => by
        dsimp only [e] at h1
        omega
  obtain ⟨hc_safe, hc_ft⟩ := topRangeCntLoop_iter_spec hr1 hz_wf hdisj_cl hdisj_sc hseed_bd
    hcb1 hcbw hcnt_bd hdisj_seed_cnt hlen_lt hkl_le hfit_kl hz_zero
  obtain ⟨_, s₂, _, hs₂_eq, hc_ft_eq, _, hc_fr, hc_wf, hc_rdy, hc_cnt, hc_low, hc_bits⟩ :=
    hc_ft.exists_eq
  have hθ_eq : extractRouterSeed P 0 streamBase seedBitOff n_clmul w s₁.mem = θ :=
    extractRouterSeed_congr_bits P (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_le_w)
      (fun hdt => ⟨(hr.dt_charBits_lt_w hseed_bd hdt).le,
        (hr.branchBits_lt (lt_of_lt_of_le (by decide) P.two_le_depth)).le⟩)
      fun pos h1 h2 => hz_bits pos 1 (by
        dsimp only [e]
        rcases hdisj_seed_cnt with ha | hb <;> [left; right] <;> omega)
  have hcv2 : BucketCntValid w totalBits e.cnt s₂ :=
    ⟨rfl, hcb1, hcbw, hr.hfit_tb, hcnt_bd, hc_fr ▸ hz_fr ▸ hfr_st⟩
  obtain ⟨hb_pre, hb_ft⟩ := checkBucketRangeLoop_spec (r := ⟨e.cnt, e.nLow1, e.nHigh1⟩) hcv2
  obtain ⟨res₂, s₃, _, _, hb_ft_eq, _, hb_st, hb_01, hb_iff⟩ := hb_ft.exists_eq
  refine ⟨⟨hz_pre, hs₁_eq ▸ hc_safe, hs₁_eq ▸ hs₂_eq ▸ hb_pre⟩, ?_⟩
  dsimp only [prog]
  unfold checkTopRouterRangeGenProg
  dsimp only
  framed_triple
  · refine ⟨hb_st ▸ hc_fr.trans hz_fr, hb_st ▸ hc_wf, hb_st ▸ hc_rdy, hb_01, ?_,
      fun a ha => hb_st ▸ (hc_low a ha).trans (hz_out a ha), fun off width hlt hob => by
        rw [hb_st, hc_bits off width hlt hob]
        dsimp only [e] at hz_bits
        exact hz_bits off width hob⟩
    rw [hb_iff]
    have hcnt_eq : ∀ b : Fin (2 ^ P.branchBits 0),
        readBitsAt streamBase (cntBitOff + b.val * cntBits) cntBits w s₂.mem =
          FeistelPerm.bucketLoad (P.routerRound 0 θ) S_prim b := fun b => by
      rw [hc_cnt b.val b.isLt, hθ_eq, ← card_filter_range_eq_bucketLoad P θ keyStart len hkl_le b]
      rfl
    exact ⟨fun h b => (hcnt_eq b) ▸ h b.val b.isLt,
      fun h b hb => (hcnt_eq ⟨b, hb⟩) ▸ h ⟨b, hb⟩⟩
  · dsimp only [e]
    omega

/-! ## Section 2: Uniform Rejection Sampler via `rejectionLoopCode` -/

/-- Pure ghost deterministic memory-cost bound for `checkTopRouterRangeGenProg env`. -/
@[expose] def topRouterTrialBudget (env : TopRouterRangeEnv) : ℕ :=
  6 * env.cnt.numBuckets + env.len * (routerRoundCost env.rp + 6)

/-- `34`-word input record for a single randomized top-level router trial. -/
structure TopRouterTrialInput where
  /-- Deterministic top-level bucket-range checker environment. -/
  env : TopRouterRangeEnv
  /-- Bitstream sampler environment. -/
  sb : SampleBitEnv
  /-- Starting bit offset of the sampled router seed. -/
  seedBitOff : ℕ
  /-- Number of bits to sample (`P.routerSeedBits 0`). -/
  seedBits : ℕ
  deriving DecidableEq

/-- Faithful `34`-word register encoding of `TopRouterTrialInput`. -/
word_enc_structure encTopRouterTrialInput : TopRouterTrialInput where
  env : encTopRouterRangeEnv,
  sb : encSampleBitEnv,
  seedBitOff : wordWords,
  seedBits : wordWords

instance : WordEncoding TopRouterTrialInput := ⟨34, encTopRouterTrialInput⟩

/-- Single randomized trial sampling `seedBits` uniform coins into `[seedBitOff, seedBitOff +
seedBits)` and checking `checkTopRouterRangeGenProg env`. -/
def trialTopRouterRangeGenProg : TopRouterTrialInput → ProbOracleComp Memory.Op.Result ℕ
  | d => do
    let _ ← sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)
    OracleComp.liftRight (checkTopRouterRangeGenProg d.env)

/-- Safety domain for `trialTopRouterRangeGenProg`. -/
@[expose] def TrialTopRouterRangePre (w : ℕ) : TopRouterTrialInput → Memory.State → Prop
  | d, s =>
    SampleBitsLoopPre w ((d.sb, d.seedBitOff), d.seedBits) s ∧
    ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)) s).support →
      CheckTopRouterRangePre w d.env s' ∧
      memoryCost (checkTopRouterRangeGenProg d.env) s' ≤ topRouterTrialBudget d.env

/-- Parameter-free `RealizesRand .exact` certificate for `trialTopRouterRangeGenProg`. -/
theorem realizesRand_trialTopRouterRange :
    RealizesRand .exact trialTopRouterRangeGenProg
      (WordEncoding.encode (α := TopRouterTrialInput))
      (WordEncoding.encode (α := ℕ))
      TrialTopRouterRangePre
      (fun d _ => d.seedBits * 7 + topRouterTrialBudget d.env + 1)
      (fun d _ => d.seedBits) := by
  have hs := realizesRand_sampleBitsLoopGen
  have hc := realizes_checkTopRouterRange.toRand
  realize
  all_goals (
    first
      | exact (fun a s' hsup => (h.2 a s' hsup).1)
      | exact Nat.le_trans (Nat.add_le_add_left
          (pathMax_le_iff (w := w).mpr fun a s' hsup => (h.2 a s' hsup).2) _) (Nat.le_succ _))

private theorem trialTopRouter_step_support {P : TreeSchedule} {r : ℕ}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul cntBitOff cntBits
      keyStart len : ℕ} {x : Data r} {sz : Memory.State}
    (hdisj_cl : clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w ≤ streamBase)
    (hdisj_sc : scratchBase ≤ streamBase)
    (hseed_bd : seedBitOff + P.routerSeedBits 0 ≤ totalBits)
    (hcb1 : 1 ≤ cntBits) (hcbw : cntBits ≤ w)
    (hcnt_bd : cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ totalBits)
    (hdisj_seed_cnt : seedBitOff + P.routerSeedBits 0 ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ seedBitOff)
    (hlen_lt : len < 2 ^ cntBits)
    (hkl_le : keyStart + len ≤ P.paddedUniv)
    (hfit_kl : Fits w (keyStart + len))
    (hsrz : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul sz)
    (hwfz : Memory.WellFormed w sz)
    (hlowz : ∀ a, a < scratchBase → sz.mem a = x.mem a)
    (hbitsz : ∀ off width, off < totalBits → width ≤ w →
      (off + width ≤ seedBitOff ∨ seedBitOff + P.routerSeedBits 0 ≤ off) →
      (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ off) →
      readBitsAt streamBase off width w sz.mem = readBitsAt streamBase off width w x.mem) :
    let env : TopRouterRangeEnv :=
      { rp := mkRouterEvalParams P 0 w streamBase seedBitOff clmulBase scratchBase n_clmul
        cnt := ⟨w, streamBase, cntBitOff, cntBits, 2 ^ P.branchBits 0⟩
        branchBits := P.branchBits 0, maskBranch := 2 ^ P.branchBits 0 - 1
        keyStart := keyStart, len := len, nLow1 := P.nLow 1, nHigh1 := P.nHigh 1 }
    let sb : SampleBitEnv := { w := w, streamBase := streamBase, oneConst := 1 }
    let S_prim : Finset (P.PrimId 0) := Finset.univ.image fun i : Fin len =>
      FeistelPerm.mixedDomainEquiv (P.branchBits 0) (P.routerRightUniv 0)
        ⟨keyStart + i.val, P.two_pow_branchBits_mul_routerRightUniv_zero.symm ▸ (by omega)⟩
    ∀ a s₁, (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoopGenProg ((sb, seedBitOff), P.routerSeedBits 0)) sz).support →
      CheckTopRouterRangePre w env s₁ ∧
      (Memory.spec w).ValidHistory s₁
        ((Memory.spec w).clientHistory s₁ (checkTopRouterRangeGenProg env)) ∧
      memoryCost (checkTopRouterRangeGenProg env) s₁ ≤ topRouterTrialBudget env ∧
      (let s₂ := (Memory.spec 0).clientState s₁ (checkTopRouterRangeGenProg env)
       let res := (Memory.spec 0).clientResult s₁ (checkTopRouterRangeGenProg env)
       s₂.frontier = sz.frontier ∧
       SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₂ ∧
       (res = 0 ∨ res = 1) ∧
       (res = 1 ↔ P.IsGoodNodeSeed 0
         (extractNodeSeed P 0 streamBase seedBitOff n_clmul w s₂.mem) S_prim) ∧
       extractNodeSeed P 0 streamBase seedBitOff n_clmul w s₂.mem =
         extractNodeSeed P 0 streamBase seedBitOff n_clmul w s₁.mem ∧
       (∀ addr < scratchBase, s₂.mem addr = x.mem addr) ∧
       (∀ off width, off < totalBits → width ≤ w →
         (off + width ≤ seedBitOff ∨ seedBitOff + P.routerSeedBits 0 ≤ off) →
         (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ off) →
         readBitsAt streamBase off width w s₂.mem = readBitsAt streamBase off width w x.mem)) := by
  intro env sb S_prim a s₁ hsup₁
  have hcl_le_w : clmulChunkBits n_clmul ≤ w := by
    have := hsrz.h2bTri_lt
    omega
  have hsb_sup := sampleBitsLoop_support (w := w) (env := sb) rfl (P.routerSeedBits 0) seedBitOff sz
    hwfz hseed_bd hsrz.hfr_st
  rw [sampleBitsLoopGenProg_apply] at hsup₁
  obtain ⟨_, hs1_fr, hs1_wf, hs1_out, hs1_bits⟩ := hsb_sup.2 a s₁ hsup₁
  have hs1_rdy : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₁ :=
    hsrz.congr_outside hs1_fr.symm.le fun addr _ _ =>
      hs1_out addr fun ⟨h1, _⟩ => by
        dsimp only [sb] at h1
        omega
  obtain ⟨hc_pre, hc_ft⟩ := checkTopRouterRange_spec hs1_rdy hs1_wf hdisj_cl hdisj_sc
    hseed_bd hcb1 hcbw hcnt_bd hdisj_seed_cnt hlen_lt hkl_le hfit_kl
  have hc_mc : memoryCost (checkTopRouterRangeGenProg env) s₁ ≤ topRouterTrialBudget env := by
    have h1 := memoryCost_eq_totalCost w (checkTopRouterRangeGenProg env) s₁ ▸ hc_ft.cost_le
    dsimp only [topRouterTrialBudget, env]
    rw [routerRoundCost_eq_bound]
    exact h1
  obtain ⟨res₂, s₂, hc_res, hs₂_eq, -, -, hc_fr, -, hc_rdy, hc_01, hc_iff, hc_low, hc_bits⟩ :=
    hc_ft.exists_eq
  have hsb_eq : P.routerSeedBits 0 = P.nodeHashSeedBits 0 := rfl
  have hseed_same : extractNodeSeed P 0 streamBase seedBitOff n_clmul w s₂.mem =
      extractNodeSeed P 0 streamBase seedBitOff n_clmul w s₁.mem :=
    extractNodeSeed_congr_bits P (fun h => absurd rfl h)
      (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_le_w)
      (fun _ hdt => ⟨(hsrz.dt_charBits_lt_w hseed_bd hdt).le,
        (hsrz.branchBits_lt (lt_of_lt_of_le (by decide) P.two_le_depth)).le⟩)
      fun pos hp1 hp2 =>
        hc_bits pos 1 (by omega)
          (by rcases hdisj_seed_cnt with h1 | h2 <;> [left; right] <;> omega)
  dsimp only [env] at hc_pre hc_res hs₂_eq hc_iff hc_low hc_bits
  dsimp only [sb] at hs1_out hs1_bits
  refine ⟨hc_pre, hc_ft.validHistory, hc_mc, ?_, ?_, ?_, ?_, ?_, fun addr hlt => ?_,
    fun off width hlt hkw hob_s hob_c => ?_⟩
  · rw [hs₂_eq]
    exact hc_fr.trans hs1_fr
  · rw [hs₂_eq]
    exact hc_rdy
  · rw [hc_res]
    exact hc_01
  · rw [hc_res, hs₂_eq, hseed_same]
    exact hc_iff
  · rw [hs₂_eq]
    exact hseed_same
  · rw [hs₂_eq, hc_low addr hlt, hs1_out addr (fun ⟨h1, _⟩ => by omega)]
    exact hlowz addr hlt
  · rw [hs₂_eq, hc_bits off width hlt hob_c]
    have hsing :
        readBitsAt streamBase off width w s₁.mem = readBitsAt streamBase off width w sz.mem :=
      readBitsAt_congr_single_bits hkw fun j hj =>
        hs1_bits (off + j) (by rcases hob_s with h1 | h2 <;> [left; right] <;> omega)
    exact hsing.trans (hbitsz off width hlt hkw hob_s hob_c)

/-- Unconditional parameter-free (`¬ReadsWidth`) randomized `Code .standard` rejection sampler
at level `0`: draws a good top-level node seed `g : P.NodeSeed 0` uniformly from
`goodNodeSeeds P 0 S_prim` in expected time
`O(routerSeedBits 0 + len * routerRoundCostBound P 0 n_clmul + 2 ^ branchBits 0)`. -/
theorem exists_sampleTopRouterRange_code :
    ∃ n C : ℕ,
      ∃ emit : ∀ {r : ℕ}, (frontier oneReg : Fin r) →
          (Fin (WordEncoding.width TopRouterTrialInput) → Fin r) →
          (Fin (1 + n + 1) → Fin r) → Code .standard r,
        ∀ {r : ℕ} (frontier oneReg : Fin r)
          (src : Fin (WordEncoding.width TopRouterTrialInput) → Fin r)
          (tmp : Fin (1 + n + 1) → Fin r),
          Function.Injective tmp →
          (∀ i j, src i ≠ tmp j) →
          (∀ j, tmp j ≠ frontier) →
          (∀ i, src i ≠ frontier) →
          oneReg ≠ frontier →
          (∀ i, src i ≠ oneReg) →
          (∀ j, tmp j ≠ oneReg) →
          ¬ (emit frontier oneReg src tmp).ReadsWidth ∧
          ∀ {P : TreeSchedule} (hcr : P.ConcentrationReady)
            {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul
              cntBitOff cntBits keyStart len : ℕ}
            (hdisj_cl : clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
              (2 * clmulChunkBits n_clmul) w ≤ streamBase)
            (hdisj_sc : scratchBase ≤ streamBase)
            (hseed_bd : seedBitOff + P.routerSeedBits 0 ≤ totalBits)
            (hcbw : cntBits ≤ w)
            (hcnt_bd : cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ totalBits)
            (hdisj_seed_cnt : seedBitOff + P.routerSeedBits 0 ≤ cntBitOff ∨
              cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ seedBitOff)
            (hlen_lt : len < 2 ^ cntBits)
            (hkl_le : keyStart + len ≤ P.paddedUniv)
            (hfit_kl : Fits w (keyStart + len))
            (hlo : P.nLow 0 ≤ len) (hhi : len ≤ P.nHigh 0)
            (x : Data r) (hx_b : x.Bounded w),
            let s₀ := memoryState frontier x
            let env : TopRouterRangeEnv :=
              { rp := mkRouterEvalParams P 0 w streamBase seedBitOff
                  clmulBase scratchBase n_clmul
                cnt := ⟨w, streamBase, cntBitOff, cntBits, 2 ^ P.branchBits 0⟩
                branchBits := P.branchBits 0, maskBranch := 2 ^ P.branchBits 0 - 1
                keyStart := keyStart, len := len
                nLow1 := P.nLow 1, nHigh1 := P.nHigh 1 }
            let sb : SampleBitEnv := { w := w, streamBase := streamBase, oneConst := 1 }
            let budget := 6 * 2 ^ P.branchBits 0 + len * (routerRoundCostBound P 0 n_clmul + 6)
            let d : TopRouterTrialInput :=
              { env := env, sb := sb, seedBitOff := seedBitOff, seedBits := P.routerSeedBits 0 }
            let S_prim : Finset (P.PrimId 0) :=
              Finset.univ.image fun i : Fin len =>
                FeistelPerm.mixedDomainEquiv (P.branchBits 0) (P.routerRightUniv 0)
                  ⟨keyStart + i.val,
                    P.two_pow_branchBits_mul_routerRightUniv_zero.symm ▸ (by omega)⟩
            (x.regs ∘ src = WordEncoding.encode d) →
            SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀ →
            ∃ hE : (goodNodeSeeds P 0 S_prim).Nonempty,
            ∃ μ : PMF (Data r),
              ExecCodeDist w (emit frontier oneReg src tmp) x μ
                ((2 * (C * (P.routerSeedBits 0 * 7 + budget + 1 + 1)) + 8 : ℕ) : ℝ≥0∞) ∧
              μ.map (fun y =>
                extractNodeSeed P 0 streamBase seedBitOff n_clmul w y.mem) =
                PMF.uniformOfFinset (goodNodeSeeds P 0 S_prim) hE ∧
              ∀ y ∈ μ.support,
                y.Bounded w ∧
                y.regs frontier = x.regs frontier ∧
                (∀ i, i ≠ frontier → i ≠ oneReg → (∀ j, tmp j ≠ i) →
                  y.regs i = x.regs i) ∧
                SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul
                  (memoryState frontier y) ∧
                P.IsGoodNodeSeed 0
                  (extractNodeSeed P 0 streamBase seedBitOff n_clmul w y.mem) S_prim ∧
                (∀ a < scratchBase, y.mem a = x.mem a) ∧
                (∀ off width, off < totalBits → width ≤ w →
                  (off + width ≤ seedBitOff ∨ seedBitOff + P.routerSeedBits 0 ≤ off) →
                  (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ off) →
                  readBitsAt streamBase off width w y.mem =
                    readBitsAt streamBase off width w x.mem) := by
  classical
  obtain ⟨n, C, emitT, hT⟩ := realizesRand_trialTopRouterRange
  refine ⟨n, C, fun frontier oneReg src tmp => rejectionLoopCode (tmp (Fin.castAdd (n + 1) 0))
    oneReg ((emitT frontier src tmp).mapSimulates .exactStandard), ?_⟩
  intro r frontier oneReg src tmp htmp hdisj htf hsf hof hso hto
  obtain ⟨hnw, hrun⟩ := hT frontier src tmp htmp hdisj htf hsf
  refine ⟨rejectionLoopCode_not_readsWidth fun h =>
    hnw (Code.readsWidth_of_mapSimulates .exactStandard h), ?_⟩
  intro P hcr w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul
    cntBitOff cntBits keyStart len
    hdisj_cl hdisj_sc hseed_bd hcbw hcnt_bd hdisj_seed_cnt hlen_lt hkl_le hfit_kl
    hlo hhi x hx_b s₀ env sb budget d S_prim hin hsr₀
  have hcb1 : 1 ≤ cntBits := Nat.pos_of_ne_zero
    (Nat.one_lt_two_pow_iff.mp (lt_of_le_of_lt (le_trans (P.nLow_pos (Nat.zero_le _)) hlo) hlen_lt))
  have hcard_S : #S_prim = len := by
    rw [Finset.card_image_of_injective _ (fun _ _ hij => Fin.ext (by
      have hv := congrArg Fin.val ((FeistelPerm.mixedDomainEquiv _ _).injective hij)
      dsimp only at hv
      omega)), Finset.card_fin]
  let MemInv : Memory.State → Prop := fun s =>
    SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s ∧
    (∀ a < scratchBase, s.mem a = x.mem a) ∧
    (∀ off width, off < totalBits → width ≤ w →
      (off + width ≤ seedBitOff ∨ seedBitOff + P.routerSeedBits 0 ≤ off) →
      (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits 0 * cntBits ≤ off) →
      readBitsAt streamBase off width w s.mem = readBitsAt streamBase off width w x.mem)
  obtain ⟨hE, μ, hex_loop, hlaw_loop, hsup_loop⟩ := seedSample_rejectionLoop
    (TrialPre := TrialTopRouterRangePre) (CheckPre := CheckTopRouterRangePre) hcr (Nat.zero_le _)
    emitT frontier oneReg src tmp hdisj (htf _) hof hso hto d env x hx_b hin rfl
    (fun _ h1 h2 => ⟨h1, fun a s₁ hs => by
      refine ⟨(h2 a s₁ hs).1, ?_⟩
      dsimp only [topRouterTrialBudget, env]
      rw [routerRoundCost_eq_bound]
      exact (h2 a s₁ hs).2⟩)
    (fun x' hxb hin' hpre' hdv => by
      have hlaw := hrun w d x' hxb hin' hpre' hdv
      dsimp only [d, env, topRouterTrialBudget] at hlaw
      rwa [routerRoundCost_eq_bound] at hlaw)
    hseed_bd (hsr₀.hfit_tb.of_le hseed_bd) hsr₀.hfr_st
    (fun h => absurd rfl h)
    (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt hsr₀.h2bTri_lt |>.le))
    (fun _ _ => (hsr₀.branchBits_lt (lt_of_lt_of_le (by decide) P.two_le_depth)).le)
    S_prim (hcard_S ▸ hlo) (hcard_S ▸ hhi) MemInv ⟨hsr₀, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    (fun _ hwfz ⟨hsrz, hlowz, hbitsz⟩ hfrz a s₁ hs₁ => by
      obtain ⟨hp, hv, hm, hs2_fr, hs2_rdy, hs2_01, hs2_iff, hs2_same, hs2_low, hs2_bits⟩ :=
        trialTopRouter_step_support hdisj_cl hdisj_sc hseed_bd hcb1 hcbw hcnt_bd hdisj_seed_cnt
          hlen_lt hkl_le hfit_kl hsrz hwfz hlowz hbitsz a s₁ hs₁
      dsimp only [topRouterTrialBudget, env] at hm
      rw [routerRoundCost_eq_bound] at hm
      exact ⟨hp, hv, hm, hs2_fr.trans hfrz, ⟨hs2_rdy, hs2_low, hs2_bits⟩, hs2_01, hs2_iff,
        hs2_same⟩)
  exact ⟨hE, μ, hex_loop, hlaw_loop, fun y hy => by
    obtain ⟨hyb, hfr_y, hreg_y, ⟨hrdy_y, hlow_y, hbits_y⟩, hg_y⟩ := hsup_loop y hy
    exact ⟨hyb, hfr_y, hreg_y, hrdy_y, hg_y, hlow_y, hbits_y⟩⟩

/-! ## Section 3: Non-Vacuous Concrete Witness -/

private def topTestSched : TreeSchedule :=
  { univ := 8, valBound := 2, cap := 8, depth := 2, branchBits := fun _ => 1,
    nFloor := fun | 0 => 8 | 1 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl, inner_cap_le := fun _ _ _ => by omega,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => exact Nat.le_succ 1,
    delta_lt_nFloor := fun ℓ _ _ => by match ℓ with | 0 | 1 | 2 => decide | _ + 3 => omega,
    nFloor_step_le := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => omega,
    idBits_step_le := fun ℓ _ _ => by match ℓ with | 0 => omega | 1 => decide | _ + 2 => omega,
    nHigh_le_two_pow_idBits := fun ℓ _ _ => by
      match ℓ with | 0 => omega | 1 | 2 => decide | _ + 3 => omega }

private theorem topTestSched_ready {s₀ : Memory.State} (hfr₀ : s₀.frontier = 512)
    (htab₀ : ClmulTabRep 0 (clmulChunkBits 1) 64 s₀.mem) :
    SeedEvalReady topTestSched 64 4096 64 0 32 1 s₀ := by
  have hsafe {U M : ℕ} (hU : U ≤ 32) (hM : M ≤ 4) :
      ScratchSafeAt 64 4096 64 0 32 1 (effHalfLimbs 1 (trinomialStep U M))
        (effChunkBits 1 (trinomialStep U M)) s₀ := by
    have hcl : Nat.clog 2 (max U 2) ≤ 5 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    have hdeg : 2 * 3 ^ trinomialStep U M ≤ 15 :=
      (trinomialDeg_le_three_mul U M).trans (by omega)
    have hmul := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
    have hhl : effHalfLimbs 1 (trinomialStep U M) ≤ 9 := by
      have hle : effHalfLimbs 1 (trinomialStep U M) ≤ 3 ^ trinomialStep U M :=
        (Nat.le_mul_of_pos_right _ (effChunkBits_pos _ _)).trans_eq hmul
      omega
    have hpk : packedWords (6 * effHalfLimbs 1 (trinomialStep U M))
        (effChunkBits 1 (trinomialStep U M)) 64 ≤ 3 := by
      have hdiv : (6 * 3 ^ trinomialStep U M + 64 - 1) / 64 ≤ 1 :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
      dsimp only [packedWords]
      rw [Nat.mul_assoc, hmul]
      exact Nat.add_le_add_right hdiv 2
    exact ⟨(Nat.mul_le_mul_left 6 hhl).trans_lt (by decide : 6 * 9 < 2 ^ 64),
      le_trans (Nat.add_le_add_left hpk 32) (hfr₀ ▸ (by decide : _ ≤ 512)),
      Or.inl (by decide), Or.inr ((Nat.add_le_add_left hpk 32).trans (by decide : 32 + 3 ≤ 64))⟩
  exact
    { h2bTri_lt := by decide, htab := htab₀, hfit_tb := by decide,
      hfr_st := hfr₀ ▸ by decide, hfr_cl := hfr₀ ▸ by decide, hid1_lt := by decide,
      hnumNodes_fit := by decide,
      hid_tri_ready := fun ℓ _ hℓ => by
        dsimp only [TreeSchedule.idCompRightUniv, topTestSched] at hℓ ⊢
        rcases ℓ with _ | _ | _ | _ <;> first | omega | exact hsafe (by decide) (by decide)
      hrouter_tri_ready := fun ℓ hℓ _ => by
        dsimp only [topTestSched] at hℓ
        rcases ℓ with _ | _ | _ <;> first | exact hsafe (by decide) (by decide) | omega }

private theorem topTestSched_routerSeedBits_le : topTestSched.routerSeedBits 0 ≤ 480 := by
  have hnt : ¬FeistelPerm.childRouterThreshold topTestSched.epsInv topTestSched.alphaInv ≤
      topTestSched.nLow 0 := fun hle => by
    have hn : topTestSched.nLow 0 < 2 ^ 4 := by decide
    rw [FeistelPerm.childRouterThreshold_eq] at hle
    have hD : 4 ≤ 4 * (2 * FeistelPerm.childRouterChars topTestSched.epsInv *
        FeistelPerm.childRouterRep topTestSched.epsInv topTestSched.alphaInv + 1) ^ 2 :=
      Nat.le_mul_of_pos_right 4 (Nat.pow_pos (Nat.succ_pos _))
    have hA : 1 ≤ FeistelPerm.childRouterChars topTestSched.epsInv *
        max topTestSched.alphaInv 1 := by
      rw [FeistelPerm.childRouterChars_eq]
      decide
    refine absurd (lt_of_lt_of_le hn (le_trans ?_ hle)) (lt_irrefl _)
    exact Nat.pow_le_pow_right Nat.two_pos
      ((hD.trans (le_max_right _ _)).trans (Nat.le_mul_of_pos_left _ hA))
  have hhi : FeistelPerm.childRouterHalfInd (topTestSched.nHigh 0) ≤ 16 := by
    have hlog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (by decide : max (topTestSched.nHigh 0) 2 ≤ 2 ^ 4)
    rw [FeistelPerm.childRouterHalfInd_eq]
    omega
  have hcl : Nat.clog 2 (max (topTestSched.routerRightUniv 0) 2) ≤ 5 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
  have hmb : max (topTestSched.branchBits 0) 1 ≤ 4 := by decide
  have hdeg : trinomialDeg (topTestSched.routerRightUniv 0) (topTestSched.branchBits 0) ≤ 15 :=
    (trinomialDeg_le_three_mul _ _).trans (by omega)
  dsimp only [TreeSchedule.routerSeedBits]
  rw [ite_eq_right hnt]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hhi) hdeg).trans (by decide)

private example : ∃ (e : TopRouterRangeEnv) (d : TopRouterTrialInput) (s₀ s₁ : Memory.State),
    CheckTopRouterRangePre 64 e s₀ ∧
    TrialTopRouterRangePre 64 d s₀ ∧
    s₁ = (Memory.spec 0).clientState s₀ (checkTopRouterRangeGenProg e) ∧
    s₁.frontier = s₀.frontier ∧
    ((Memory.spec 0).clientResult s₀ (checkTopRouterRangeGenProg e) = 0 ∨
      (Memory.spec 0).clientResult s₀ (checkTopRouterRangeGenProg e) = 1) := by
  obtain ⟨hfr₀, hwf₀, htab₀⟩ := (initClmulTabGenProg_framedTriple (w := 64) (clmulBase := 0)
    (b_tri := 1) (s₀ := ⟨fun _ => 0, 512⟩)
    ⟨by decide, fun _ => Nat.two_pow_pos 64⟩ (by decide)).post
  set s₀ := (Memory.spec 64).clientState ⟨fun _ => 0, 512⟩
    (initClmulTabGenProg (1, ClmulTabProg.clmulLayout 0 1 64))
  have hready := topTestSched_ready hfr₀ htab₀
  have hseed_le := topTestSched_routerSeedBits_le
  obtain ⟨hc_pre, hc_ft⟩ := checkTopRouterRange_spec (P := topTestSched) (totalBits := 4096)
    (streamBase := 64) (seedBitOff := 0) (clmulBase := 0) (scratchBase := 32) (n_clmul := 1)
    (cntBitOff := 3072) (cntBits := 2) (keyStart := 0) (len := 1) hready hwf₀ (by decide)
    (by decide) (by omega) (by decide) (by decide) (by decide) (Or.inl (by omega)) (by decide)
    (by decide) (by decide)
  obtain ⟨r₀, s₁, hr₀, hs₁_eq, _, _, hs₁_fr, _, _, h01, _⟩ := hc_ft.exists_eq
  let e : TopRouterRangeEnv :=
    { rp := mkRouterEvalParams topTestSched 0 64 64 0 0 32 1
      cnt := ⟨64, 64, 3072, 2, 2 ^ topTestSched.branchBits 0⟩
      branchBits := topTestSched.branchBits 0, maskBranch := 2 ^ topTestSched.branchBits 0 - 1
      keyStart := 0, len := 1, nLow1 := topTestSched.nLow 1, nHigh1 := topTestSched.nHigh 1 }
  let d : TopRouterTrialInput := { env := e, sb := ⟨64, 64, 1⟩, seedBitOff := 0, seedBits := 16 }
  have htr_pre : TrialTopRouterRangePre 64 d s₀ := by
    refine ⟨⟨4096, rfl, by decide, by decide, hready.hfr_st⟩, fun a s' hs' => ?_⟩
    rw [sampleBitsLoopGenProg_apply] at hs'
    obtain ⟨_, hs'_fr, hs'_wf, hs'_out, _⟩ := (sampleBitsLoop_support (w := 64) (env := ⟨64, 64, 1⟩)
      rfl 16 0 s₀ hwf₀ (by decide) hready.hfr_st).2 a s' hs'
    have hcl64 : packedWords (2 ^ (2 * clmulChunkBits 1)) (2 * clmulChunkBits 1) 64 ≤ 64 :=
      by decide
    have hs'_rdy := hready.congr_outside hs'_fr.symm.le fun addr _ h2 =>
      hs'_out addr fun ⟨h1, _⟩ => by
        dsimp only at h1
        omega
    obtain ⟨hsp_pre, hsp_ft⟩ := checkTopRouterRange_spec (P := topTestSched) (totalBits := 4096)
      (streamBase := 64) (seedBitOff := 0) (clmulBase := 0) (scratchBase := 32) (n_clmul := 1)
      (cntBitOff := 3072) (cntBits := 2) (keyStart := 0) (len := 1) hs'_rdy hs'_wf (by decide)
      (by decide) (by omega) (by decide) (by decide) (by decide) (Or.inl (by omega)) (by decide)
      (by decide) (by decide)
    have hmc := memoryCost_eq_totalCost 64 (checkTopRouterRangeGenProg e) s' ▸ hsp_ft.cost_le
    dsimp only [topRouterTrialBudget, d, e]
    rw [routerRoundCost_eq_bound]
    exact ⟨hsp_pre, hmc⟩
  rw [← hr₀] at h01
  exact ⟨e, d, s₀, s₁, hc_pre, htr_pre, hs₁_eq.symm, hs₁_fr, h01⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleTop
end
