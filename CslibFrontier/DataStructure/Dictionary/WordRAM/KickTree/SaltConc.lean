/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2Conc
public import CslibFrontier.Probability.KWiseIndependent.SaltSearch
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Salted Intra-Bucket Search Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (pure mathematics only, without `Memory.Prog` compilation). Building atop
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2Conc` and
`CslibFrontier.Probability.KWiseIndependent.SaltSearch`, this module establishes:

1. **Salt search budget & mini-table sizing**: `sMaxKick`, `sMaxKick_lt_two_pow_bCharWhp`,
   `bktTableExp_cap_cond`, and `two_mul_sMaxKick_le_kIndepKick`.
2. **Salted intra-bucket search primitives**: `kickFullSaltHash`, `kickSaltHash`,
   `kickSaltCollisionFree`, `kickMinValidSalt`, `supMinValidSalt`, and
   `nonOverflowSPrefBuckets`.
3. **Failure & bit-length concentration (`Seeds 25, 26`)**:
   `toOuterMeasure_saltSearchFail_of_inv_le`, `toOuterMeasure_saltSearchFail_le`,
   `toOuterMeasure_saltBitLenSum_of_inv_le`, `toOuterMeasure_saltBitLenSum_gt_le`, and
   `toOuterMeasure_supSaltLogSum_le` (no `n_max ≤ U` universe assumption).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Salt cap and mini-table sizing bounds -/

/-- Salted intra-bucket search cap `4 * (SuccinctWhp.cEff c + 8) * Nat.log 2 n_max`. -/
@[expose] def sMaxKick (c n_max : ℕ) : ℕ :=
  4 * (SuccinctWhp.cEff c + 8) * Nat.log 2 n_max

private theorem sMaxKick_le_slabScale_sq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    sMaxKick c n_max ≤ (slabScale n_max) ^ 2 :=
  (Nat.mul_le_mul (cEff_add_le_slabScale hth) (SuccinctWhp.log_le_scaleWhp n_max)).trans_eq
    (sq _).symm

/-- Above `kickThreshold c`, `sMaxKick c n_max < 2 ^ SuccinctWhp.bCharWhp n_max`. -/
theorem sMaxKick_lt_two_pow_bCharWhp {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    sMaxKick c n_max < 2 ^ SuccinctWhp.bCharWhp n_max := by
  have h640 := bCharWhp_ge_mul_ell hth
  have hell := sixtyFive_le_logLogFactor hth
  exact ((sMaxKick_le_slabScale_sq hth).trans_eq (Nat.pow_mul 2 _ 2).symm).trans_lt
    (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

/-- For any bucket size `m ≤ z2CapKick c n_max`, `bktTableExp m` fits in `bCharWhp n_max` bits
and provides at least `4 * m ^ 2` mini-table cells. -/
theorem bktTableExp_cap_cond {c n_max m : ℕ} (hth : kickThreshold c ≤ n_max)
    (hm : m ≤ z2CapKick c n_max) :
    bktTableExp m ≤ SuccinctWhp.bCharWhp n_max ∧ 4 * m ^ 2 ≤ 2 ^ bktTableExp m := by
  refine ⟨?_, ?_⟩
  · have hell := sixtyFive_le_logLogFactor hth
    have h640 := bCharWhp_ge_mul_ell hth
    have hL2 := two_le_slabScale n_max
    have hcl : Nat.clog 2 (max m 2) ≤ Dynamic.logLogFactor n_max * 2 :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr <|
        (max_le (hm.trans (z2CapKick_le_slabScale_sq hth)) (by nlinarith)).trans_eq
          (Nat.pow_mul 2 _ 2).symm
    unfold bktTableExp
    omega
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact Nat.zero_le _
    · exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hm_pos (by decide : 2 ≤ 3))).trans
        (bktTableCells_bounds hm_pos).1

/-- Above `kickThreshold c`, `2 * sMaxKick c n_max ≤ kIndepKick n_max`. -/
theorem two_mul_sMaxKick_le_kIndepKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * sMaxKick c n_max ≤ kIndepKick n_max :=
  ((Nat.mul_le_mul (two_le_slabScale n_max) (sMaxKick_le_slabScale_sq hth)).trans_eq
    Nat.pow_succ'.symm).trans (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide))

private theorem mConc_mul_sMax_z2Cap_le_kIndepKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * mConc c n_max * (sMaxKick c n_max * z2CapKick c n_max) ≤ kIndepKick n_max :=
  (Nat.mul_le_mul_left _
    ((Nat.mul_le_mul (sMaxKick_le_slabScale_sq hth) (z2CapKick_le_slabScale_sq hth)).trans_eq
      (by ring : _ = 1 * (slabScale n_max) ^ 4))).trans
    (mConc_mul_scale_pow_le_kIndepKick hth (a := 1) (p := 4) (by decide) (by decide))

/-! ## Section 2: Salted intra-bucket search primitives -/

/-- Full-width (`bCharWhp n_max` bits) salted intra-bucket hash from seed coordinate `j`. -/
@[expose] def kickFullSaltHash (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) : ℕ × Fin U → Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
  fun p =>
    ⟨evalSingleSeed c U n_max j θ p.1 p.2.val (SuccinctWhp.bCharWhp n_max),
      Nat.and_two_pow_sub_one_lt _ _⟩

/-- Power-of-two salted mini-table hash for a bucket of cardinality `m`, masked to
`bktTableExp m` bits from seed coordinate `j`. -/
@[expose] def kickSaltHash (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (m : ℕ) : ℕ × Fin U → Fin (bktTableCells m) :=
  maskSaltHash (bktTableExp m) (kickFullSaltHash c U n_max j θ)

/-- Salt `s` avoids all distinct-key collisions on `B` under `kickSaltHash ... (#B)`. -/
@[expose] def kickSaltCollisionFree (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) (s : ℕ) : Prop :=
  SaltCollisionFree (kickSaltHash c U n_max j θ (#B)) B s

/-- Smallest collision-free salt `s < sMaxKick c n_max` on `B` under seed `j`, or
`sMaxKick c n_max` if none exists. -/
@[expose] noncomputable def kickMinValidSalt (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) : ℕ :=
  minValidSalt (kickSaltHash c U n_max j θ (#B)) B (sMaxKick c n_max)

/-- Supremum of `kickMinValidSalt` over all multi-item subsets `B' ⊆ B` (`2 ≤ #B'`) using
cardinality-dependent table width `bktTableExp (#B')`. -/
@[expose] noncomputable def supMinValidSalt (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) : ℕ :=
  supMinValidSaltMasked bktTableExp (kickFullSaltHash c U n_max j θ) B (sMaxKick c n_max)

/-- Multi-item non-overflowing Zone-1 `sPref` buckets (`2 ≤ #B ≤ bktCapKick n_max`) in `Z_pot`. -/
@[expose] noncomputable def nonOverflowSPrefBuckets (c U n_max : ℕ)
    (θ : KickSeedPrefix c U n_max 32) (Z_pot : Finset (Fin U)) : Finset (Finset (Fin U)) :=
  ((Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) ×
      Fin (cubbySize n_max))).image
    fun (f, cl, sp) => sPrefBucket c U n_max θ Z_pot f cl sp).filter
    fun B => 2 ≤ #B ∧ #B ≤ bktCapKick n_max

/-! ## Section 3: Salt-search failure bounds (`Seeds 25, 26`) -/

private theorem card_attach_filter_mem {α : Type*} [DecidableEq α] {W B : Finset α}
    (hB : B ⊆ W) : #(W.attach.filter fun u => u.val ∈ B) = #B := by
  rw [Finset.filter_attach (· ∈ B) W, Finset.card_map, Finset.card_attach,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB]

private theorem minValidSalt_attach_filter_eq {α : Type*} [DecidableEq α] {b e sMax : ℕ}
    {W B : Finset α} (hB : B ⊆ W) {g : ℕ × W → Fin (2 ^ b)} {f : ℕ × α → Fin (2 ^ b)}
    (heq : ∀ s < sMax, ∀ u : W, g (s, u) = f (s, u.val)) :
    minValidSalt (maskSaltHash e g) (W.attach.filter fun u => u.val ∈ B) sMax =
      minValidSalt (maskSaltHash e f) B sMax :=
  minValidSalt_eq_of_scf_iff fun s hs =>
    ⟨fun hcf u hu v hv huv => by
      simpa only [maskSaltHash, heq s hs] using
        hcf ⟨u, hB hu⟩ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩)
          ⟨v, hB hv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩)
          (fun h => huv (congrArg Subtype.val h)),
     fun hcf u hu v hv huv => by
      simpa only [maskSaltHash, heq s hs] using
        hcf u.val (Finset.mem_filter.mp hu).2 v.val (Finset.mem_filter.mp hv).2
          (fun h => huv (Subtype.ext h))⟩

private theorem toOuterMeasure_saltSeed_of_fiber {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max) (j : Fin 32)
    (Ev : KickSeedPrefix c U n_max 32 → Prop)
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      ∃ (W_set : Finset (Fin U))
        (EvBot : (ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) → Prop),
        #W_set ≤ 8 * n_max ∧
        (∀ sj (g : ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)),
          (∀ s < sMaxKick c n_max, ∀ u : W_set,
            g (s, u) = kickFullSaltHash c U n_max j (Function.update θ₀ j sj) (s, u.val)) →
          Ev (Function.update θ₀ j sj) → EvBot g) ∧
        ∀ {BotJ : Type} [Fintype BotJ]
          (H : BotJ → ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)),
          IsKWiseIndependentHash kDeg
            (fun t (p : Fin (sMaxKick c n_max) × W_set) => H t (p.1.val, p.2)) →
          ∀ [DecidablePred (fun t : BotJ => EvBot (H t))],
            (dens ({t : BotJ | EvBot (H t)} : Finset BotJ) : ℝ) ≤
              1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure {θ | Ev θ} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine toOuterMeasure_kickSeed_of_bot_dens_le hth hk le_rfl j
    (fun s => ⟨s.val, s.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩)
    (fun _ _ h => Fin.ext (Fin.mk.inj h)) _ fun θ₀ => ?_
  obtain ⟨W_set, EvBot, hW, hEv, hbot⟩ := hfib θ₀
  let lift (g : Fin (sMaxKick c n_max) × (W_set.image toW0) →
      Fin (2 ^ SuccinctWhp.bCharWhp n_max)) (p : ℕ × W_set) :=
    if hs : p.1 < sMaxKick c n_max then
      g (⟨p.1, hs⟩, ⟨toW0 p.2.val, Finset.mem_image_of_mem _ p.2.property⟩)
    else ⟨0, Nat.two_pow_pos _⟩
  refine ⟨W_set.image toW0, fun g => EvBot (lift g), Finset.card_image_le.trans hW,
    fun sj hsj => hEv sj _ (fun s hs u => ?_) hsj, fun {BotJ} _ H₀ hh_ind _ => ?_⟩
  · apply Fin.ext
    simp only [lift, hs, ↓reduceDIte, maskLowBits, kickFullSaltHash]
    rw [evalSingleSeed_eq_evalSalted j _ (hs.trans (sMaxKick_lt_two_pow_bCharWhp hth))
      (w := u.val.val) (toW0 u.val).isLt, Function.update_self]
    rfl
  · refine hbot (fun t => lift (H₀ t)) ?_
    have hcomp := hh_ind.comp
      (e := fun p : Fin (sMaxKick c n_max) × W_set =>
        (p.1, ⟨toW0 p.2.val, Finset.mem_image_of_mem _ p.2.property⟩))
      fun _ _ h => Prod.ext (Prod.mk.inj h).1
        (Subtype.ext (Fin.ext (congrArg (fun q => q.2.val.val) h)))
    convert hcomp using 1
    funext t p
    simp only [lift, p.1.isLt, ↓reduceDIte, Fin.eta]

/-- **Invariant salt-search failure bound (`Seeds 25, 26`)**: for any `j`-invariant bucket family
`BucketsOf` (`≤ 2 * n_max` buckets, each of size `≤ z2CapKick c n_max`), the probability that any
bucket fails to find a collision-free salt `< sMaxKick c n_max` is at most
`1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_saltSearchFail_of_inv_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (BucketsOf : KickSeedPrefix c U n_max 32 → Finset (Finset (Fin U)))
    (hB_inv : ∀ θ s, BucketsOf (Function.update θ j s) = BucketsOf θ)
    (hB_card : ∀ θ, #(BucketsOf θ) ≤ 2 * n_max)
    (hB_cap : ∀ θ, ∀ B ∈ BucketsOf θ, #B ≤ z2CapKick c n_max)
    (hU_le : ∀ θ, #((BucketsOf θ).biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ∃ B ∈ BucketsOf θ, kickMinValidSalt c U n_max j θ B = sMaxKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hlog := log_ge_of_kickThreshold hth
  have hm_le : mConc c n_max ≤ 2 * sMaxKick c n_max :=
    (Nat.mul_le_mul (by omega : SuccinctWhp.cEff c + 6 ≤ 4 * (SuccinctWhp.cEff c + 8))
      (by omega : Nat.log 2 n_max + 1 ≤ 2 * Nat.log 2 n_max)).trans_eq (by
        unfold sMaxKick
        ring)
  have hpow4 : ((1 : ℝ) / 4) ^ sMaxKick c n_max ≤
      1 / (((2 * n_max : ℕ) : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :=
    calc ((1 : ℝ) / 4) ^ sMaxKick c n_max
        = ((1 : ℝ) / 2) ^ (2 * sMaxKick c n_max) := by
          rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, ← pow_mul]
      _ ≤ ((1 : ℝ) / 2) ^ mConc c n_max :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le
      _ ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) / 2 := by
          linarith [two_mul_half_pow_mConc_le hth]
      _ = _ := by
          rw [div_div, Nat.cast_mul, Nat.cast_ofNat]
          ring
  refine toOuterMeasure_saltSeed_of_fiber hth (two_mul_sMaxKick_le_kIndepKick hth) j _ fun θ₀ => ?_
  let W_set := (BucketsOf θ₀).biUnion id
  let B' (B : Finset (Fin U)) : Finset W_set := W_set.attach.filter fun u => u.val ∈ B
  have hB_sub : ∀ B ∈ BucketsOf θ₀, B ⊆ W_set := fun B hB => Finset.subset_biUnion_of_mem id hB
  refine ⟨W_set, fun g => ∃ B ∈ BucketsOf θ₀,
    minValidSalt (maskSaltHash (bktTableExp #B) g) (B' B) (sMaxKick c n_max) = sMaxKick c n_max,
    hU_le θ₀, fun sj g hg ⟨B, hB, hm⟩ => ?_, fun {BotJ} _ H hh_ind _ => ?_⟩
  · rw [hB_inv θ₀ sj] at hB
    exact ⟨B, hB, (minValidSalt_attach_filter_eq (hB_sub B hB) hg).trans hm⟩
  · refine dens_union_le_inv_256 (M := 2 * n_max) (by omega) (BucketsOf θ₀) (hB_card θ₀) _
      (fun B => {t : BotJ | minValidSalt (maskSaltHash (bktTableExp #B) (H t)) (B' B)
        (sMaxKick c n_max) = sMaxKick c n_max})
      (fun t ht => by
        obtain ⟨B, hB, heq⟩ := (Finset.mem_filter.mp ht).2
        exact ⟨B, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩) fun B hB => ?_
    obtain ⟨hle, hcells⟩ := bktTableExp_cap_cond hth (hB_cap θ₀ B hB)
    refine (dens_minValidSalt_eq_sMax_le (H := fun t => maskSaltHash (bktTableExp #B) (H t))
      (hh_ind.maskLowBits hle) (B' B) ?_
      ((Fintype.card_fin _).symm ▸ Nat.two_pow_pos _)).trans hpow4
    rwa [card_attach_filter_mem (hB_sub B hB), Fintype.card_fin]

/-- Fixed-family salt-search failure bound on any disjoint or general collection `Buckets` of
at most `2 * n_max` buckets of cardinality `≤ z2CapKick c n_max`. -/
theorem toOuterMeasure_saltSearchFail_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (Buckets : Finset (Finset (Fin U))) (hB_card : #Buckets ≤ 2 * n_max)
    (hB_cap : ∀ B ∈ Buckets, #B ≤ z2CapKick c n_max)
    (hU_le : #(Buckets.biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ∃ B ∈ Buckets, kickMinValidSalt c U n_max j θ B = sMaxKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) :=
  toOuterMeasure_saltSearchFail_of_inv_le hth j (fun _ => Buckets) (fun _ _ => rfl)
    (fun _ => hB_card) (fun _ => hB_cap) (fun _ => hU_le)

/-! ## Section 4: `2m`-th moment salted bit-length sums & subset-supremum bound -/

private theorem saltConc_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let D := 4 * Dynamic.logLogFactor n_max
    let μ : ℝ := 4 * (n_max : ℝ) / (D : ℝ)
    0 < D ∧ sMaxKick c n_max + 1 ≤ 2 ^ D ∧ 1 ≤ z2CapKick c n_max ∧
      2 * (mConc c n_max : ℝ) ≤ 3 * μ ∧ 0 < μ ∧ μ * (D : ℝ) = 4 * (n_max : ℝ) ∧
      (μ + μ) * (D : ℝ) = 8 * (n_max : ℝ) ∧
      2 * (3 * (mConc c n_max : ℝ) * μ / μ ^ 2) ^ mConc c n_max ≤
        1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  intro D μ
  have hell := sixtyFive_le_logLogFactor hth
  have hD_pos : 0 < D := by omega
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hμ_pos : 0 < μ := by positivity
  have hsD : sMaxKick c n_max + 1 ≤ 2 ^ D := by
    have hL4 : 4 ≤ (slabScale n_max) ^ 2 := Nat.pow_le_pow_left (two_le_slabScale n_max) 2
    have hsq : (slabScale n_max) ^ 2 + 1 ≤ (slabScale n_max) ^ 4 := by
      nlinarith [show (slabScale n_max) ^ 4 = (slabScale n_max) ^ 2 * (slabScale n_max) ^ 2 by ring]
    exact (Nat.add_le_add_right (sMaxKick_le_slabScale_sq hth) 1).trans
      (hsq.trans_eq (by rw [slabScale, ← Nat.pow_mul, mul_comm]))
  have h6m_nat : 6 * mConc c n_max * D ≤ 4 * n_max := by
    have h24 : 24 * mConc c n_max * Dynamic.logLogFactor n_max ≤ (slabScale n_max) ^ 3 :=
      (Nat.mul_le_mul (mConc_scaled_le_slabScale_sq hth (by decide))
        Nat.lt_two_pow_self.le).trans_eq (Nat.pow_succ _ 2).symm
    have h3 := (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide : 3 ≤ 12)).trans
      (slabScale_pow12_le_nMax hth)
    linarith [show 6 * mConc c n_max * D = 24 * mConc c n_max * Dynamic.logLogFactor n_max by ring]
  have h6m_le : 6 * (mConc c n_max : ℝ) ≤ μ :=
    (le_div_iff₀ (Nat.cast_pos.mpr hD_pos)).mpr (by exact_mod_cast h6m_nat)
  have hμD : μ * (D : ℝ) = 4 * (n_max : ℝ) :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hrat : 3 * (mConc c n_max : ℝ) * μ / μ ^ 2 ≤ 1 / 2 := by
    rw [sq, mul_div_mul_right _ _ hμ_pos.ne', div_le_div_iff₀ hμ_pos (by norm_num)]
    linarith
  refine ⟨hD_pos, hsD, Nat.succ_le_of_lt (by
    unfold z2CapKick
    positivity), by linarith, hμ_pos, hμD, by linarith, ?_⟩
  exact (by gcongr : _ ≤ 2 * ((1 : ℝ) / 2) ^ mConc c n_max).trans
    ((two_mul_half_pow_mConc_le hth).trans (inv_256_pow_five_le_four hth))

private theorem pairwiseDisjoint_attach_filter_mem {α : Type*} [DecidableEq α] {W : Finset α}
    {Buckets : Finset (Finset α)}
    (hdisj : (Buckets : Set (Finset α)).PairwiseDisjoint id) :
    (Buckets : Set (Finset α)).PairwiseDisjoint fun B => W.attach.filter fun u => u.val ∈ B :=
  fun _ h1 _ h2 hne => Finset.disjoint_left.mpr fun _ hu1 hu2 =>
    Finset.disjoint_left.mp (hdisj h1 h2 hne)
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2

/-- **Invariant salted bit-length sum bound (`Seeds 25, 26`)**: for any `j`-invariant pairwise
disjoint family `BucketsOf θ` (`≤ 2 * n_max` buckets, each of size `≤ z2CapKick c n_max`),
`∑ B ∈ BucketsOf θ, Nat.log 2 (kickMinValidSalt ... B + 1) ≤ 8 * n_max` outside probability
`1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_saltBitLenSum_of_inv_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (BucketsOf : KickSeedPrefix c U n_max 32 → Finset (Finset (Fin U)))
    (hB_inv : ∀ θ s, BucketsOf (Function.update θ j s) = BucketsOf θ)
    (hB_disj : ∀ θ, (BucketsOf θ : Set (Finset (Fin U))).PairwiseDisjoint id)
    (hB_card : ∀ θ, #(BucketsOf θ) ≤ 2 * n_max)
    (hB_cap : ∀ θ, ∀ B ∈ BucketsOf θ, #B ≤ z2CapKick c n_max)
    (hU_le : ∀ θ, #((BucketsOf θ).biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | 8 * n_max < ∑ B ∈ BucketsOf θ, Nat.log 2 (kickMinValidSalt c U n_max j θ B + 1)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let D := 4 * Dynamic.logLogFactor n_max
  let μ : ℝ := 4 * (n_max : ℝ) / (D : ℝ)
  obtain ⟨hD_pos, hsD, hcap_pos, hmμ, hμ_pos, hμD, h8n, hpow⟩ := saltConc_moment_budget hth
  refine toOuterMeasure_saltSeed_of_fiber hth (mConc_mul_sMax_z2Cap_le_kIndepKick hth) j _
    fun θ₀ => ?_
  let W_set := (BucketsOf θ₀).biUnion id
  let B' (B : Finset (Fin U)) : Finset W_set := W_set.attach.filter fun u => u.val ∈ B
  have hB_sub : ∀ B ∈ BucketsOf θ₀, B ⊆ W_set := fun B hB => Finset.subset_biUnion_of_mem id hB
  have hB'_cap : ∀ B ∈ BucketsOf θ₀, #(B' B) ≤ z2CapKick c n_max := fun B hB =>
    (card_attach_filter_mem (hB_sub B hB)).le.trans (hB_cap θ₀ B hB)
  refine ⟨W_set, fun g => (μ + μ) * (D : ℝ) < ∑ B ∈ BucketsOf θ₀,
      (Nat.log 2 (minValidSalt (maskSaltHash (bktTableExp #(B' B)) g) (B' B)
        (sMaxKick c n_max) + 1) : ℝ),
    hU_le θ₀, fun sj g hg hsj => ?_, fun {BotJ} _ H hh_ind _ => ?_⟩
  · rw [hB_inv θ₀ sj] at hsj
    rw [h8n, Finset.sum_congr rfl fun B hB => by
      rw [card_attach_filter_mem (hB_sub B hB), minValidSalt_attach_filter_eq (hB_sub B hB) hg]]
    exact_mod_cast hsj
  · have hI_le : (#(BucketsOf θ₀) : ℝ) ≤ μ * (D : ℝ) := by
      rw [hμD]
      exact_mod_cast (hB_card θ₀).trans (by omega : 2 * n_max ≤ 4 * n_max)
    convert (dens_sum_log_minValidSalt_gt_le (one_le_mConc c n_max) hD_pos hsD hh_ind le_rfl
      hcap_pos (BucketsOf θ₀) B' hB'_cap (pairwiseDisjoint_attach_filter_mem (hB_disj θ₀))
      (fun B hB => bktTableExp_cap_cond hth (hB'_cap B hB)) hI_le hmμ hμ_pos
      (maskExp := bktTableExp)).trans hpow

/-- Fixed-family salted bit-length sum bound for any pairwise disjoint bucket collection `Buckets`
(`#Buckets ≤ 2 * n_max`, each `≤ z2CapKick c n_max`). -/
theorem toOuterMeasure_saltBitLenSum_gt_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (Buckets : Finset (Finset (Fin U)))
    (hB_disj : (Buckets : Set (Finset (Fin U))).PairwiseDisjoint id)
    (hB_card : #Buckets ≤ 2 * n_max) (hB_cap : ∀ B ∈ Buckets, #B ≤ z2CapKick c n_max)
    (hU_le : #(Buckets.biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | 8 * n_max < ∑ B ∈ Buckets, Nat.log 2 (kickMinValidSalt c U n_max j θ B + 1)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) :=
  toOuterMeasure_saltBitLenSum_of_inv_le hth j (fun _ => Buckets) (fun _ _ => rfl)
    (fun _ => hB_disj) (fun _ => hB_card) (fun _ => hB_cap) (fun _ => hU_le)

private theorem nonOverflowSPrefBuckets_props {c U n_max : ℕ}
    (θ : KickSeedPrefix c U n_max 32) (Z_pot : Finset (Fin U)) (hZ : #Z_pot ≤ 2 * n_max) :
    let Bk := nonOverflowSPrefBuckets c U n_max θ Z_pot
    (Bk : Set (Finset (Fin U))).PairwiseDisjoint id ∧
    (∀ B ∈ Bk, B ⊆ Z_pot ∧ #B ≤ bktCapKick n_max) ∧
    ∑ B ∈ Bk, (#B + 1) ≤ 4 * n_max := by
  intro Bk
  have hmem : ∀ B ∈ Bk, B ⊆ Z_pot ∧ #B ≤ bktCapKick n_max := fun B hB => by
    obtain ⟨himg, _, hcap⟩ := Finset.mem_filter.mp hB
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨Finset.filter_subset _ _, hcap⟩
  have hdisj : (Bk : Set (Finset (Fin U))).PairwiseDisjoint id := fun B₁ h1 B₂ h2 hne =>
    Finset.disjoint_left.mpr fun u hu1 hu2 => by
      obtain ⟨⟨f₁, cl₁, sp₁⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
      obtain ⟨⟨f₂, cl₂, sp₂⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
      obtain ⟨_, hf1, hcl1, hsp1⟩ := Finset.mem_filter.mp hu1
      obtain ⟨_, hf2, hcl2, hsp2⟩ := Finset.mem_filter.mp hu2
      exact hne (by rw [Fin.ext (hf1.symm.trans hf2), Fin.ext (hcl1.symm.trans hcl2),
        Fin.ext (hsp1.symm.trans hsp2)])
  refine ⟨hdisj, hmem, ?_⟩
  calc ∑ B ∈ Bk, (#B + 1)
      ≤ ∑ B ∈ Bk, 2 * #B := Finset.sum_le_sum fun B hB => by
        obtain ⟨_, h2, _⟩ := Finset.mem_filter.mp hB
        omega
    _ = 2 * #(Bk.biUnion id) := by simp only [← Finset.mul_sum, Finset.card_biUnion hdisj, id_eq]
    _ ≤ 2 * #Z_pot := Nat.mul_le_mul_left 2
        (Finset.card_le_card (Finset.biUnion_subset.mpr fun B hB => (hmem B hB).1))
    _ ≤ 4 * n_max := by omega

/-- **High-probability subset-supremum salt bit-length sum bound (`Seed 25`)**: for any
candidate set `Z_pot` (`#Z_pot ≤ 2 * n_max`), the sum of `Nat.log 2 (supMinValidSalt ... + 1)`
across all non-overflowing multi-item Zone-1 `sPref` buckets is at most `8 * n_max` outside
probability `1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_supSaltLogSum_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z_pot : Finset (Fin U)) (hZ : #Z_pot ≤ 2 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | 8 * n_max < ∑ B ∈ nonOverflowSPrefBuckets c U n_max θ Z_pot,
        Nat.log 2 (supMinValidSalt c U n_max 25 θ B + 1)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let D := 4 * Dynamic.logLogFactor n_max
  let μ : ℝ := 4 * (n_max : ℝ) / (D : ℝ)
  obtain ⟨hD_pos, hsD, hcap_pos, hmμ, hμ_pos, hμD, h8n, hpow⟩ := saltConc_moment_budget hth
  refine toOuterMeasure_saltSeed_of_fiber hth (mConc_mul_sMax_z2Cap_le_kIndepKick hth) 25 _
    fun θ₀ => ?_
  let Bk := nonOverflowSPrefBuckets c U n_max θ₀ Z_pot
  let B' (B : Finset (Fin U)) : Finset Z_pot := Z_pot.attach.filter fun u => u.val ∈ B
  obtain ⟨hdisj, hmem, hSum⟩ := nonOverflowSPrefBuckets_props θ₀ Z_pot hZ
  have hB'_card : ∀ B ∈ Bk, #(B' B) = #B := fun B hB => card_attach_filter_mem (hmem B hB).1
  refine ⟨Z_pot, fun g => (μ + μ) * (D : ℝ) < ∑ B ∈ Bk,
      (Nat.log 2 (supMinValidSaltMasked bktTableExp g (B' B) (sMaxKick c n_max) + 1) : ℝ),
    by omega, fun s25 g hg hs25 => ?_, fun {BotJ} _ H hh_ind _ => ?_⟩
  · have hBk_inv : nonOverflowSPrefBuckets c U n_max (Function.update θ₀ 25 s25) Z_pot = Bk := by
      simp only [Bk, nonOverflowSPrefBuckets, sPrefBucket,
        encodeKey_update_eq (j := 25) (by decide) θ₀ s25]
    rw [hBk_inv] at hs25
    dsimp only
    rw [h8n, Finset.sum_congr rfl fun B hB => by
      rw [supMinValidSaltMasked_eq_of_bij bktTableExp _
        (kickFullSaltHash c U n_max 25 (Function.update θ₀ 25 s25)) (B' B) B _ Subtype.val
        (fun _ hu => (Finset.mem_filter.mp hu).2) Subtype.val_injective
        (fun v hv => ⟨⟨v, (hmem B hB).1 hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩,
          rfl⟩) (fun s hs u _ => hg s hs u)]]
    exact_mod_cast hs25
  · have hI_le : ∑ B ∈ Bk, ((#(B' B) : ℝ) + 1) ≤ μ * (D : ℝ) := by
      rw [hμD, Finset.sum_congr rfl fun B hB => by rw [hB'_card B hB]]
      exact_mod_cast hSum
    convert (dens_sum_log_supMinValidSalt_gt_le (one_le_mConc c n_max) hD_pos hsD hh_ind le_rfl
      hcap_pos Bk B'
      (fun B hB => (hB'_card B hB).le.trans ((hmem B hB).2.trans (bktCapKick_le_z2CapKick hth)))
      (pairwiseDisjoint_attach_filter_mem hdisj) (fun _ _ hm' => bktTableExp_cap_cond hth hm')
      hI_le hmμ hμ_pos (maskExp := bktTableExp)).trans hpow

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
