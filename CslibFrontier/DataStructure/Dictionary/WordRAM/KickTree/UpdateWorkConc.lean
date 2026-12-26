/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc
import Batteries.Data.Nat.Bitwise.Lemmas
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Bucket-Rebuild Work for Salted `k`-Kick Trees

Final pure probability layer of the STOC 2022 `k`-kick tree concentration stack tracked in #5186
(no `Memory.Prog` compilation, no `n_max ≤ U` universe assumption). Building atop
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc`, this module establishes
`O(1)` expected bucket-rebuild work bounds under single-seed resampling:

1. **Subset-supremum work primitive**: `bktSubWork` and `le_bktSubWork`.
2. **Single-bucket expected salt trials**: `expect_minValidSalt_succ_le` (`≤ 3`).
3. **Zone-1 & Zone-2 expected rebuild work**: `expect_sPrefUpdateWork_z2Cap_le` (`≤ 13500`),
   `expect_sPrefUpdateWork_le` (`≤ 13500`), and `expect_z2UpdateWork_le` (`≤ 160`).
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

/-! ## Section 1: Subset-supremum work primitive & single-bucket expected trials -/

/-- Worst-case `(#B') ^ 3 * (kickMinValidSalt B' + 1)` across all multi-item subsets `B' ⊆ B`
(`2 ≤ #B'`). -/
@[expose] noncomputable def bktSubWork (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) : ℕ :=
  (B.powerset.filter fun B' => 2 ≤ #B').sup fun B' =>
    (#B') ^ 3 * (kickMinValidSalt c U n_max j θ B' + 1)

/-- Any multi-item subset `B' ⊆ B` (`2 ≤ #B'`) has `(#B') ^ 3 * (kickMinValidSalt B' + 1)` bounded
by `bktSubWork B`. -/
theorem le_bktSubWork {c U n_max : ℕ} (j : Fin 32) (θ : KickSeedPrefix c U n_max 32)
    {B' B : Finset (Fin U)} (hsub : B' ⊆ B) (h2 : 2 ≤ #B') :
    (#B') ^ 3 * (kickMinValidSalt c U n_max j θ B' + 1) ≤ bktSubWork c U n_max j θ B :=
  Finset.le_sup (f := fun B' => (#B') ^ 3 * (kickMinValidSalt c U n_max j θ B' + 1))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, h2⟩)

private theorem expect_seed_bad_top_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max)
    (g : SingleKickSeed c U n_max → ℝ) {G_max : ℕ} {B_good : ℝ}
    (hB_nn : 0 ≤ B_good) (hg_le : ∀ s, g s ≤ (G_max : ℝ))
    (hG_bound : G_max ≤ 256 * n_max ^ (SuccinctWhp.cEff c + 4))
    (hgood : ∀ (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
      (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)),
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) W α t1 →
      𝔼 t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max), g ⟨α, t1, t2⟩ ≤ B_good) :
    𝔼 s : SingleKickSeed c U n_max, g s ≤ B_good + 1 := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let D := 256 * n_max ^ (SuccinctWhp.cEff c + 4)
  have hD_pos : (0 : ℝ) < D := by positivity
  let e := BitPackedDoubleTabulation.Seed.equivTopBot
    (w₀ := SuccinctWhp.w0Whp U) (c_tab := cTabKick c) (d := dTabKick c)
    (b_char := SuccinctWhp.bCharWhp n_max) (M_out := SuccinctWhp.bCharWhp n_max)
  let Good (p : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
      DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)) : Prop :=
    BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) W p.1 p.2
  have hbad : (𝔼 p, if ¬ Good p then (1 : ℝ) else 0) ≤ 1 / (D : ℝ) := by
    rw [← Fintype.expect_comp_fst (β := DoubleTabBotSeed (dTabKick c)
          (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)),
      ← Fintype.expect_equiv e (fun s => if ¬ Good (e s).1 then (1 : ℝ) else 0) _ (fun _ => rfl),
      Fintype.expect_boole, Finset.nnratCast_dens]
    let Bad : Set (SingleKickSeed c U n_max) := {s | ¬ Good (e s).1}
    change ((Finset.univ.filter (· ∈ Bad)).card : ℝ) / Fintype.card _ ≤ _
    rw [← Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal Bad]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((toOuterMeasure_not_goodTop_single_le hth W hW).trans_eq (by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos hD_pos, ENNReal.ofReal_natCast]))
  calc 𝔼 s : SingleKickSeed c U n_max, g s
      = 𝔼 p, 𝔼 t2, g (e.symm (p, t2)) := by
        rw [Fintype.expect_equiv e _ (fun q => g (e.symm q))
          (fun s => congrArg g (e.symm_apply_apply s).symm), Fintype.expect_prod_type]
    _ ≤ 𝔼 p, (B_good + (G_max : ℝ) * if ¬ Good p then 1 else 0) :=
        Finset.expect_le_expect fun p _ => by
          by_cases hp : Good p
          · simp only [hp, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
            exact hgood p.1 p.2 hp
          · simp only [hp, not_false_eq_true, ↓reduceIte, mul_one]
            exact ((Finset.expect_le_expect fun _ _ => hg_le _).trans_eq
              (Fintype.expect_const _)).trans (le_add_of_nonneg_left hB_nn)
    _ = B_good + (G_max : ℝ) * 𝔼 p, (if ¬ Good p then (1 : ℝ) else 0) := by
        rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.mul_expect]
    _ ≤ B_good + (G_max : ℝ) * (1 / (D : ℝ)) := by gcongr
    _ ≤ B_good + 1 := by
        gcongr
        rw [mul_one_div, div_le_one hD_pos]
        exact Nat.cast_le.mpr hG_bound

private theorem expect_salt_bucket_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) (f : KickSeedPrefix c U n_max 32 → ℕ)
    (fR : (ℕ × B → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) → ℕ) {B_good : ℝ} (hB_nn : 0 ≤ B_good)
    (hf_le : ∀ θ, f θ ≤ sMaxKick c n_max)
    (hf_eq : ∀ θ, f θ = fR (fun p => kickFullSaltHash c U n_max j θ (p.1, p.2.val)))
    (havg : ∀ {Bot : Type} [Fintype Bot]
          (H : Bot → ℕ × B → Fin (2 ^ SuccinctWhp.bCharWhp n_max)),
      IsKWiseIndependentHash (2 * sMaxKick c n_max)
        (fun t2 (p : Fin (sMaxKick c n_max) × B) => H t2 (p.1.val, p.2)) →
      (∑ t2, ((fR (H t2) + 1 : ℕ) : ℝ)) / Fintype.card Bot ≤ B_good) :
    𝔼 sd : SingleKickSeed c U n_max,
      ((f (Function.update θ₀ j sd) + 1 : ℕ) : ℝ) ≤ B_good + 1 := by
  have hL12 := slabScale_pow12_le_nMax hth
  have hL_pos := slabScale_pos n_max
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hW : #(B.image toW0) ≤ 8 * n_max := by
    have h2 := (z2CapKick_le_slabScale_sq hth).trans
      (Nat.pow_le_pow_right hL_pos (by decide : 2 ≤ 12))
    exact Finset.card_image_le.trans (by omega)
  have hsmax : sMaxKick c n_max + 1 ≤ 256 * n_max ^ (SuccinctWhp.cEff c + 4) := by
    have h28 : 2 * sMaxKick c n_max ≤ n_max ^ (SuccinctWhp.cEff c + 4) :=
      (two_mul_sMaxKick_le_kIndepKick hth).trans <|
        ((Nat.pow_le_pow_right hL_pos (by decide : 28 ≤ 12 * 4)).trans_eq
          (Nat.pow_mul _ 12 4)).trans <|
        (Nat.pow_le_pow_left hL12 4).trans (Nat.pow_le_pow_right hn_pos (by omega))
    have h1 : 1 ≤ n_max ^ (SuccinctWhp.cEff c + 4) := Nat.one_le_pow _ _ hn_pos
    omega
  refine expect_seed_bad_top_le hth (B.image toW0) hW _ hB_nn
    (G_max := sMaxKick c n_max + 1)
    (fun sd => Nat.cast_le.mpr (Nat.add_le_add_right (hf_le _) 1)) hsmax fun α t1 hp => ?_
  let H (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (p : ℕ × B) :=
    kickFullSaltHash c U n_max j (Function.update θ₀ j ⟨α, t1, t2⟩) (p.1, p.2.val)
  have hh : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t2 (p : Fin (sMaxKick c n_max) × B) => H t2 (p.1.val, p.2)) := by
    have hcomp := (evalSalted_goodTop_kWise hth (two_mul_sMaxKick_le_kIndepKick hth) _ hp).comp
      (e := fun p : Fin (sMaxKick c n_max) × B =>
        (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩,
          ⟨toW0 p.2.val, Finset.mem_image_of_mem _ p.2.property⟩))
      fun _ _ h => Prod.ext (Fin.ext (congrArg (fun q => q.1.val) h))
        (Subtype.ext (Fin.ext (congrArg (fun q => q.2.val.val) h)))
    convert hcomp using 1
    ext t2 ⟨s, u⟩
    simp only [H, kickFullSaltHash]
    rw [evalSingleSeed_eq_evalSalted j _ (s.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth))
      (w := u.val.val) (toW0 u.val).isLt, Function.update_self, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Fin.isLt _)]
    rfl
  rw [Finset.expect_congr rfl fun t2 _ => by rw [hf_eq], Fintype.expect_eq_sum_div_card]
  exact havg H hh

/-- **Expected single-bucket salted search trials (`≤ 3`)**: holding all seeds other than `j`
fixed at `θ₀`, for any bucket `B` (`#B ≤ z2CapKick c n_max`), the expected trial count
`kickMinValidSalt ... B + 1` over `Seed j` is at most `3`. -/
theorem expect_minValidSalt_succ_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) :
    𝔼 sd : SingleKickSeed c U n_max,
      ((kickMinValidSalt c U n_max j (Function.update θ₀ j sd) B + 1 : ℕ) : ℝ) ≤ 3 := by
  obtain ⟨hle, hcells⟩ := bktTableExp_cap_cond hth hB_cap
  refine (expect_salt_bucket_le hth j θ₀ B hB_cap
    (fun θ => kickMinValidSalt c U n_max j θ B)
    (fun h => minValidSalt (maskSaltHash (bktTableExp #B) h) (Finset.univ : Finset B)
      (sMaxKick c n_max))
    (B_good := 2) (by norm_num) (fun _ => minValidSalt_le _ B _)
    (fun _ => minValidSalt_eq_of_scf_iff fun _ _ =>
      ⟨fun hcf u _ v _ huv => hcf u.val u.property v.val v.property (fun h => huv (Subtype.ext h)),
       fun hcf u hu v hv huv => hcf ⟨u, hu⟩ (Finset.mem_univ _) ⟨v, hv⟩ (Finset.mem_univ _)
         (fun h => huv (congrArg Subtype.val h))⟩)
    fun {Bot} _ H hh => avg_minValidSalt_succ_le_two
      (H := fun t2 : Bot => maskSaltHash (bktTableExp #B) (H t2))
      (hh.maskLowBits hle) Finset.univ
      (by rwa [Finset.card_univ, Fintype.card_coe, Fintype.card_fin])
      ((Fintype.card_fin _).symm ▸ Nat.two_pow_pos _)).trans_eq (by norm_num)

private theorem expect_salt_factor_out {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (BOf : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (Cond : KickSeedPrefix c U n_max 32 → Prop) [DecidablePred Cond]
    (hB_inv : ∀ θ sd, BOf (Function.update θ j sd) = BOf θ)
    (hC_inv : ∀ θ sd, Cond (Function.update θ j sd) ↔ Cond θ)
    (hB_bounds : ∀ θ, Cond θ → 2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      if Cond θ then (bktSubWork c U n_max j θ (BOf θ) : ℝ) else 0) ≤
      𝔼 θ : KickSeedPrefix c U n_max 32,
        if Cond θ then 3 * (#(BOf θ) : ℝ) ^ 4 else 0 := by
  refine (Fintype.expect_expect_update _ j).symm.trans_le
    ((Finset.expect_le_expect fun θ₀ _ => ?_).trans_eq (Fintype.expect_expect_update _ j))
  by_cases hC : Cond θ₀
  · obtain ⟨hB2, hB_cap⟩ := hB_bounds θ₀ hC
    simp only [hB_inv θ₀, hC_inv θ₀, hC, ↓reduceIte, Fintype.expect_const]
    have hsup : 𝔼 sd : SingleKickSeed c U n_max,
        ((supMinValidSalt c U n_max j (Function.update θ₀ j sd) (BOf θ₀) + 1 : ℕ) : ℝ) ≤
        (#(BOf θ₀) : ℝ) + 2 + 1 :=
      expect_salt_bucket_le hth j θ₀ (BOf θ₀) hB_cap
        (fun θ => supMinValidSalt c U n_max j θ (BOf θ₀))
        (fun h => supMinValidSaltMasked bktTableExp h (Finset.univ : Finset (BOf θ₀))
          (sMaxKick c n_max))
        (by positivity) (fun _ => supMinValidSaltMasked_le bktTableExp _ _ _)
        (fun _ => (supMinValidSaltMasked_eq_of_bij bktTableExp _ _ Finset.univ (BOf θ₀) _
          Subtype.val (fun u _ => u.property) Subtype.val_injective
          (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ _ _ => rfl)).symm)
        fun {_} _ H hh => by
          simpa only [Finset.card_univ, Fintype.card_coe] using
            avg_sup_minValidSalt_succ_le_add_two hh (Finset.univ : Finset (BOf θ₀)) fun m _ hm =>
              bktTableExp_cap_cond hth
                ((by simpa only [Finset.card_univ, Fintype.card_coe] using hm :
                  m ≤ #(BOf θ₀)).trans hB_cap)
    have hpt (sd : SingleKickSeed c U n_max) :
        (bktSubWork c U n_max j (Function.update θ₀ j sd) (BOf θ₀) : ℝ) ≤
          (#(BOf θ₀) : ℝ) ^ 3 *
            ((supMinValidSalt c U n_max j (Function.update θ₀ j sd) (BOf θ₀) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Finset.sup_le fun B' hB' => Nat.mul_le_mul
        (Nat.pow_le_pow_left (Finset.card_le_card (Finset.mem_powerset.mp
          (Finset.mem_filter.mp hB').1)) 3)
        (Nat.add_le_add_right (Finset.le_sup (f := fun Q' =>
          minValidSalt (maskSaltHash (bktTableExp #Q') _) Q' (sMaxKick c n_max)) hB') 1)
    calc _ ≤ (#(BOf θ₀) : ℝ) ^ 3 *
            𝔼 sd, ((supMinValidSalt c U n_max j (Function.update θ₀ j sd)
              (BOf θ₀) + 1 : ℕ) : ℝ) :=
          (Finset.expect_le_expect fun sd _ => hpt sd).trans_eq (Finset.mul_expect _ _ _).symm
      _ ≤ (#(BOf θ₀) : ℝ) ^ 3 * ((#(BOf θ₀) : ℝ) + 2 + 1) := by gcongr
      _ ≤ 3 * (#(BOf θ₀) : ℝ) ^ 4 := by
          exact_mod_cast (Nat.mul_le_mul_left (#(BOf θ₀) ^ 3)
            (by omega : #(BOf θ₀) + 2 + 1 ≤ 3 * #(BOf θ₀))).trans_eq (by ring)
  · simp only [hC_inv θ₀, hC, ↓reduceIte, le_refl]

/-! ## Section 2: Fourth-moment bucket bound & Zone-1 expected rebuild work -/

private theorem card_le_one_add_hashHit {α β γ : Type*} [DecidableEq β]
    [DecidableEq γ] {K : ℕ} {Z B : Finset α} {x : α} (inPre : α → β) (offset : α → ℕ)
    (hinj : ∀ u₁ u₂, inPre u₁ = inPre u₂ → offset u₁ = offset u₂ → u₁ = u₂)
    (emb : ↥(Z.filter fun u => inPre u ≠ inPre x) → γ) (proj : γ → β)
    (hproj : ∀ u, proj (emb u) = inPre u.val) (h : β → Fin K) (s : Fin K)
    (hs : s.val = offset x ^^^ (h (inPre x)).val)
    (hmem : ∀ u ∈ B, u ≠ x → u ∈ Z ∧ (offset u ^^^ (h (inPre u)).val) = s.val)
    [DecidablePred fun z => hashHitIndicator (fun u => offset u.val)
      (Z.filter fun u => inPre u ≠ inPre x).attach emb s z (h (proj z))] :
    #B ≤ 1 + #{z ∈ (Z.filter fun u => inPre u ≠ inPre x).attach.image emb |
      hashHitIndicator (fun u => offset u.val)
        (Z.filter fun u => inPre u ≠ inPre x).attach emb s z (h (proj z))} := by
  classical
  let Zhit := (Z.filter fun u => inPre u ≠ inPre x).attach.filter fun u =>
    (offset u.val ^^^ (h (inPre u.val)).val) = s.val
  have hsub : B ⊆ insert x (Zhit.image Subtype.val) := fun u hu =>
    (eq_or_ne u x).elim (fun he => Finset.mem_insert.mpr (Or.inl he)) fun hne => by
      obtain ⟨huZ, hxor⟩ := hmem u hu hne
      have hnp : inPre u ≠ inPre x := fun heq => hne (hinj u x heq (Nat.xor_left_inj.mp
        (show offset u ^^^ (h (inPre x)).val = _ by rw [← heq, hxor, hs, heq])))
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨u, mem_filter.mpr ⟨huZ, hnp⟩⟩, mem_filter.mpr ⟨mem_attach _ _, hxor⟩, rfl⟩)
  refine (Finset.card_le_card hsub).trans (((Finset.card_insert_le x _).trans_eq
    (Nat.add_comm _ 1)).trans (Nat.add_le_add_left (Finset.card_image_le.trans ?_) 1))
  refine Finset.card_le_card_of_injOn emb (fun u hu => mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_attach _ _), u, mem_attach _ _, rfl,
      (hproj u).symm ▸ (mem_filter.mp hu).2⟩) fun u₁ hu₁ u₂ hu₂ heq => ?_
  have hp := (hproj u₁).symm.trans ((congrArg proj heq).trans (hproj u₂))
  have hx := (mem_filter.mp hu₁).2.trans (mem_filter.mp hu₂).2.symm
  exact Subtype.ext (hinj u₁.val u₂.val hp (Nat.xor_left_inj.mp (by rwa [hp] at hx)))

private theorem expect_xor_bucket_fiber_le {c U n_max kExp μ : ℕ}
    (hth : kickThreshold c ≤ n_max) (salt : Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (hkExp : kExp ≤ SuccinctWhp.bCharWhp n_max) (hZ_cap : μ * 2 ^ kExp ≤ 7 * n_max)
    (Z : Finset (Fin U)) (x : Fin U)
    (inPre : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U)) (offset : Fin U → ℕ)
    (hoff : ∀ u, offset u < 2 ^ kExp)
    (hinj : ∀ u₁ u₂, inPre u₁ = inPre u₂ → offset u₁ = offset u₂ → u₁ = u₂)
    (Cond : SingleKickSeed c U n_max → Prop) [DecidablePred Cond]
    (B : SingleKickSeed c U n_max → Finset (Fin U))
    (hcond : ∀ sd, Cond sd → #Z ≤ μ * 2 ^ kExp ∧ #(B sd) ≤ z2CapKick c n_max)
    (hmem : ∀ sd, Cond sd → ∀ u ∈ B sd, u ≠ x → u ∈ Z ∧
      (offset u ^^^ (maskLowBits kExp (BitPackedDoubleTabulation.evalSalted
        (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c)
        (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
        (2 ^ SuccinctWhp.bCharWhp n_max) sd (salt, inPre u))).val) =
      (offset x ^^^ (maskLowBits kExp (BitPackedDoubleTabulation.evalSalted
        (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c)
        (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
        (2 ^ SuccinctWhp.bCharWhp n_max) sd (salt, inPre x))).val)) :
    (𝔼 sd : SingleKickSeed c U n_max, if Cond sd then 3 * (#(B sd) : ℝ) ^ 4 else 0) ≤
      3 * (1 + 15 * (μ : ℝ) + 25 * (μ : ℝ) ^ 2 + 10 * (μ : ℝ) ^ 3 + (μ : ℝ) ^ 4) + 1 := by
  classical
  by_cases hZ : #Z ≤ μ * 2 ^ kExp
  · have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
    let W := (insert x Z).image inPre
    have h4 := ((Nat.pow_le_pow_left (z2CapKick_le_slabScale_sq hth) 4).trans
      ((Nat.pow_mul _ 2 4).symm.trans_le (Nat.pow_le_pow_right (slabScale_pos n_max)
        (by decide : 8 ≤ 12)))).trans (slabScale_pow12_le_nMax hth)
    have hpn : n_max ≤ n_max ^ (SuccinctWhp.cEff c + 4) := Nat.le_self_pow (by omega) n_max
    refine expect_seed_bad_top_le hth W
      (Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (by omega))) _
      (G_max := 3 * (z2CapKick c n_max) ^ 4) (by positivity) (fun sd => by
        split_ifs with hC
        · exact_mod_cast Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (hcond sd hC).2 4)
        · positivity) (by omega) fun α t1 hp => ?_
    have hh := ((evalSalted_goodTop_kWise hth
      ((by decide : 4 + 1 ≤ 2 ^ 28).trans (Nat.pow_le_pow_left (two_le_slabScale n_max) 28))
      W hp).comp (e := fun z : W => (salt, z)) (fun _ _ h => (Prod.mk.inj h).2)).maskLowBits hkExp
    let x₀ : W := ⟨inPre x, Finset.mem_image_of_mem _ (Finset.mem_insert_self x Z)⟩
    let Zd := Z.filter fun u => inPre u ≠ inPre x
    let emb : Zd → {z : W // z ≠ x₀} := fun u =>
      ⟨⟨inPre u.val, mem_image_of_mem _ (mem_insert_of_mem (mem_filter.mp u.property).1)⟩,
        fun h => (mem_filter.mp u.property).2 (congrArg Subtype.val h)⟩
    let P (y₀ : Fin (2 ^ kExp)) := hashHitIndicator (fun u : Zd => offset u.val) Zd.attach emb
      ⟨offset x ^^^ y₀.val, Nat.xor_lt_two_pow (hoff x) y₀.isLt⟩
    have hfib := expect_bucket_fourth_pow_fib_le hh le_rfl x₀ (Zd.attach.image emb) P
      (μ := (μ : ℝ)) fun y₀ => by
        rw [sum_expect_hashHitIndicator_eq (fun u : Zd => offset u.val) (fun u => hoff u.val)
          Zd.attach emb (fun u₁ _ u₂ _ he hs =>
            Subtype.ext (hinj u₁.val u₂.val (congrArg (fun z => z.val.val) he) hs)) _,
          Finset.card_attach, div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))]
        exact_mod_cast (Finset.card_filter_le Z _).trans hZ
    refine (Finset.expect_le_expect fun t2 _ => ?_).trans
      ((Finset.mul_expect _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hfib (by norm_num)))
    split_ifs with hC
    · gcongr
      exact card_le_one_add_hashHit inPre offset hinj emb (fun z => z.val.val) (fun _ => rfl)
        (fun w => maskLowBits kExp (BitPackedDoubleTabulation.evalSalted _ _ (redBitsKick c n_max)
          _ _ _ _ (2 ^ SuccinctWhp.bCharWhp n_max) ⟨α, t1, t2⟩ (salt, w)))
        ⟨_, Nat.xor_lt_two_pow (hoff x) (Fin.isLt _)⟩ rfl (hmem ⟨α, t1, t2⟩ hC)
    · positivity
  · refine (Finset.expect_le_expect fun sd _ => ?_).trans_eq (Fintype.expect_const _)
    exact (ite_eq_right fun h => hZ (hcond sd h).1).trans_le (by positivity)

private theorem sPref_same_bucket_imp {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (θ : KickSeedPrefix c U n_max 32)
    (u x : Fin U)
    (hf : facOfSeed0 hs5 (θ 0) u = facOfSeed0 hs5 (θ 0) x)
    (hc : cLoc01Seed hs5 (θ 0) (θ 1) u = cLoc01Seed hs5 (θ 0) (θ 1) x)
    (hsp : (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref) :
    (uSlotOf n_max u ^^^ (maskSaltedSeed2 (θ 2)
      ⟨inPre01Seed hs5 (θ 0) (θ 1) u, inPre01Seed_lt hth hkey (θ 0) (θ 1) u⟩).val) =
    (uSlotOf n_max x ^^^ (maskSaltedSeed2 (θ 2)
      ⟨inPre01Seed hs5 (θ 0) (θ 1) x, inPre01Seed_lt hth hkey (θ 0) (θ 1) x⟩).val) := by
  rw [encodeKey_sPref_eq_prePerm hth θ u, encodeKey_sPref_eq_prePerm hth θ x, hf, hc] at hsp
  have heq := congrArg Fin.val ((intraNREquiv c U n_max θ _).injective (Fin.ext hsp))
  have hmask (v : Fin U) :
      (uSlotOf n_max v ^^^ evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) v)
        (cubbyExp n_max)) % cubbySize n_max =
      uSlotOf n_max v ^^^ (maskSaltedSeed2 (θ 2)
        ⟨inPre01Seed hs5 (θ 0) (θ 1) v, inPre01Seed_lt hth hkey (θ 0) (θ 1) v⟩).val := by
    rw [evalSingleSeed_eq_evalSalted 2 θ (Nat.two_pow_pos _)
      (inPre01Seed_lt hth hkey (θ 0) (θ 1) v)]
    exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (uSlotOf_lt n_max v)
      (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)))
  exact (hmask u).symm.trans (heq.trans (hmask x))

/-- **Expected Zone-1 bucket-rebuild subset work (`z2CapKick` capacity, all `U`)**: for the
indicator-truncated (gated) work that equals `bktSubWork 25 B` when
`cubbyLoad ≤ 6 * cubbySize n_max`, `2 ≤ #B`, and `#B ≤ z2CapKick c n_max` and `0` otherwise, the
unnormalized expectation `𝔼[bktSubWork 25 B · 𝟙_{Cond}]` is at most `13500` (without dividing by
`ℙ[Cond]` or requiring `0 < ℙ[Cond]`). -/
theorem expect_sPrefUpdateWork_z2Cap_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      (let S := SOf (θ 0) (θ 1)
       let x := xOf (θ 0) (θ 1)
       let B := {u ∈ insert x S |
          (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
          (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
          (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
       if #{u ∈ S | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
            (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal} ≤
            6 * cubbySize n_max ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         (bktSubWork c U n_max 25 θ B : ℝ) else 0)) ≤ 13500 := by
  have hs5 := bkt_hs5 hth
  have h25 (θ : KickSeedPrefix c U n_max 32) (sd : SingleKickSeed c U n_max) :
      Function.update θ 25 sd 0 = θ 0 ∧ Function.update θ 25 sd 1 = θ 1 :=
    ⟨by update_simp, by update_simp⟩
  refine (expect_salt_factor_out hth 25 _ _
    (fun θ sd => by
      simp only [(h25 θ sd).1, (h25 θ sd).2, encodeKey_update_eq (j := 25) (by decide) θ sd])
    (fun θ sd => by
      simp only [(h25 θ sd).1, (h25 θ sd).2, encodeKey_update_eq (j := 25) (by decide) θ sd])
    fun _ h => h.2).trans ?_
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · have h640 := bCharWhp_ge_mul_ell hth
    have hK_le : 2 ^ cubbyExp n_max ≤ n_max := (cubbySize_eq_slabScale_pow n_max).trans_le
      ((Nat.pow_le_pow_right (slabScale_pos n_max) (by decide : 6 ≤ 12)).trans
        (slabScale_pow12_le_nMax hth))
    refine (Fintype.expect_expect_update _ 2).symm.trans_le
      ((Finset.expect_le_expect fun θ₀ _ => ?_).trans_eq (Fintype.expect_const _))
    let x := xOf (θ₀ 0) (θ₀ 1)
    let Z := {u ∈ SOf (θ₀ 0) (θ₀ 1) |
      facOfSeed0 hs5 (θ₀ 0) u = facOfSeed0 hs5 (θ₀ 0) x ∧
      cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) u = cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) x}
    have h0 (s2 : SingleKickSeed c U n_max) : Function.update θ₀ 2 s2 0 = θ₀ 0 := by update_simp
    have h1 (s2 : SingleKickSeed c U n_max) : Function.update θ₀ 2 s2 1 = θ₀ 1 := by update_simp
    have h2 (s2 : SingleKickSeed c U n_max) : Function.update θ₀ 2 s2 2 = s2 := by update_simp
    refine (expect_xor_bucket_fiber_le (kExp := cubbyExp n_max) (μ := 6) hth
      ⟨0, Nat.two_pow_pos _⟩ (show 6 * Dynamic.logLogFactor n_max ≤ _ by omega) (by omega) Z x
      (fun u => ⟨inPre01Seed hs5 (θ₀ 0) (θ₀ 1) u, inPre01Seed_lt hth hkey (θ₀ 0) (θ₀ 1) u⟩)
      (uSlotOf n_max) (uSlotOf_lt n_max) (inPre01Seed_disj_and_inj hth hkey (θ₀ 0) (θ₀ 1)).2 _ _
      (fun s2 ⟨hcub, _, hcap⟩ => ⟨by
        simpa only [Z, x, cubbySize, h0 s2, h1 s2, encodeKey_fac_eq_facOfSeed0 hs5,
          encodeKey_cLocal_eq_cLoc01Seed hth] using hcub, hcap⟩)
      fun s2 _ u hu hne => ?_).trans (by norm_num)
    obtain ⟨hu_ins, hf, hc, hsp⟩ := Finset.mem_filter.mp hu
    rw [h0 s2, h1 s2] at hu_ins hf hc hsp
    rw [encodeKey_fac_eq_facOfSeed0 hs5, encodeKey_fac_eq_facOfSeed0 hs5] at hf
    rw [encodeKey_cLocal_eq_cLoc01Seed hth, encodeKey_cLocal_eq_cLoc01Seed hth] at hc
    have hxor := sPref_same_bucket_imp hth hkey hs5 (Function.update θ₀ 2 s2) u x hf hc hsp
    simp only [h0 s2, h1 s2, h2 s2] at hf hc hxor
    exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hu_ins).resolve_left hne, hf, hc⟩, hxor⟩
  · refine (Finset.expect_le_expect fun θ _ => ?_).trans_eq (Fintype.expect_const _)
    split_ifs
    · obtain ⟨hf, hcl, _, hr, _⟩ := valid_encodeKey hth θ (xOf (θ 0) (θ 1))
      have h2 := sPrefLoad_le_two_of_lt_keyBits hth (not_le.mp hkey) θ
        (insert (xOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1))) ⟨_, hf⟩ ⟨_, hcl⟩ ⟨_, hr⟩
      exact_mod_cast (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2 4)).trans (by decide)
    · norm_num

/-- **Expected Zone-1 bucket-rebuild subset work (`bktCapKick` capacity, all `U`)**: for the
indicator-truncated (gated) work that equals `bktSubWork 25 B` when
`cubbyLoad ≤ 6 * cubbySize n_max`, `2 ≤ #B`, and `#B ≤ bktCapKick n_max` and `0` otherwise, the
unnormalized expectation `𝔼[bktSubWork 25 B · 𝟙_{Cond}]` is at most `13500` (without dividing by
`ℙ[Cond]` or requiring `0 < ℙ[Cond]`). -/
theorem expect_sPrefUpdateWork_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      (let S := SOf (θ 0) (θ 1)
       let x := xOf (θ 0) (θ 1)
       let B := {u ∈ insert x S |
          (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
          (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
          (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
       if #{u ∈ S | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
            (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal} ≤
            6 * cubbySize n_max ∧ 2 ≤ #B ∧ #B ≤ bktCapKick n_max then
         (bktSubWork c U n_max 25 θ B : ℝ) else 0)) ≤ 13500 := by
  refine (Finset.expect_le_expect fun θ _ => ?_).trans
    (expect_sPrefUpdateWork_z2Cap_le hth SOf xOf)
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · obtain ⟨hcub, hlo, hhi⟩ := h1
    exact absurd ⟨hcub, hlo, hhi.trans (bktCapKick_le_z2CapKick hth)⟩ h2
  · positivity
  · exact le_rfl

/-! ## Section 3: Zone-2 expected bucket-rebuild work (`O(1)` updates) -/

private theorem z2BucketOf_eq_imp_fac_and_sub {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (u x : Fin U)
    (hb : z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ x) :
    (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
      (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) =
      (z2HashOf c U n_max θ x &&& (2 ^ z2SubBits n_max - 1)) := by
  have hpack_lt (v : Fin U) :
      (encodeKey c U n_max θ v).fac |||
        ((z2HashOf c U n_max θ v &&& (2 ^ z2SubBits n_max - 1)) <<< SuccinctWhp.bWhp n_max) <
        numZ2Buckets n_max := by
    have hf : (encodeKey c U n_max θ v).fac < 2 ^ SuccinctWhp.bWhp n_max :=
      (valid_encodeKey hth θ v).1
    have hsb := Nat.and_two_pow_sub_one_lt (z2HashOf c U n_max θ v) (z2SubBits n_max)
    rw [Nat.or_shiftLeft_eq_add_mul hf, numZ2Buckets, ← facBits_add_z2SubBits_eq hth, Nat.pow_add]
    exact (Nat.add_lt_add_right hf _).trans_le
      ((by ring : _ = 2 ^ SuccinctWhp.bWhp n_max * (_ + 1)).trans_le (Nat.mul_le_mul_left _ hsb))
  exact or_shift_inj (valid_encodeKey hth θ u).1 (valid_encodeKey hth θ x).1 (by
    simpa only [z2BucketOf, Fin.ext_iff, Nat.mod_eq_of_lt (hpack_lt u),
      Nat.mod_eq_of_lt (hpack_lt x)] using hb)

/-- **Expected Zone-2 bucket-rebuild subset work (`≤ 160`, all `U`)**: for any `(24, 26)`-invariant
Zone-2 candidate set `Z2Of θ` and target key `xOf θ`, for the indicator-truncated (gated) work that
equals `bktSubWork 26 B` when facility load `≤ 4 * (slabScale n_max) ^ 10` and
`2 ≤ #B ≤ z2CapKick c n_max` and `0` otherwise, the unnormalized expectation
`𝔼[bktSubWork 26 B · 𝟙_{Cond}]` is at most `160` (without dividing by `ℙ[Cond]` or requiring
`0 < ℙ[Cond]`). -/
theorem expect_z2UpdateWork_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2_24 : ∀ θ sd, Z2Of (Function.update θ 24 sd) = Z2Of θ)
    (hZ2_26 : ∀ θ sd, Z2Of (Function.update θ 26 sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (Function.update θ 24 sd) = xOf θ)
    (hx_26 : ∀ θ sd, xOf (Function.update θ 26 sd) = xOf θ) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      (let x := xOf θ
       let B := {u ∈ insert x (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ x}
       if #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac} ≤
            4 * (slabScale n_max) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         (bktSubWork c U n_max 26 θ B : ℝ) else 0)) ≤ 160 := by
  obtain ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  have hSB : 2 ^ z2SubBits n_max = 4 * (slabScale n_max) ^ 10 := by
    unfold z2SubBits slabScale
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10]
    ring
  have hL10 := (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide : 10 ≤ 12)).trans
    (slabScale_pow12_le_nMax hth)
  let BOf (θ : KickSeedPrefix c U n_max 32) : Finset (Fin U) :=
    {u ∈ insert (xOf θ) (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ (xOf θ)}
  let Cond (θ : KickSeedPrefix c U n_max 32) : Prop :=
    #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf θ)).fac} ≤
      4 * (slabScale n_max) ^ 10 ∧ 2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max
  have hB_inv : ∀ θ sd, BOf (Function.update θ 26 sd) = BOf θ := fun θ sd => by
    simp only [BOf, hZ2_26 θ sd, hx_26 θ sd,
      z2BucketOf_update_eq (by decide : (26 : Fin 32) ≠ 0) (by decide : (26 : Fin 32) ≠ 24) θ sd]
  refine (expect_salt_factor_out hth 26 BOf Cond hB_inv
    (fun θ sd => by
      simp only [Cond, hB_inv θ sd, hZ2_26 θ sd, hx_26 θ sd,
        encodeKey_update_eq (j := 26) (by decide) θ sd])
    fun _ h => h.2).trans ?_
  refine (Fintype.expect_expect_update _ 24).symm.trans_le
    ((Finset.expect_le_expect fun θ₀ _ => ?_).trans_eq (Fintype.expect_const _))
  let Z := {u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac = (encodeKey c U n_max θ₀ (xOf θ₀)).fac}
  refine (expect_xor_bucket_fiber_le (kExp := z2SubBits n_max) (μ := 1) hth ⟨3, hs3⟩ hsub_le_b
    (by omega) Z (xOf θ₀) toW0 (fun _ => 0) (fun _ => Nat.two_pow_pos _)
    (fun _ _ h _ => Fin.ext (Fin.mk.inj h))
    (fun s24 => Cond (Function.update θ₀ 24 s24)) (fun s24 => BOf (Function.update θ₀ 24 s24))
    (fun s24 ⟨hfac, _, hcap⟩ => ⟨by
      simpa only [Z, one_mul, hSB, hZ2_24 θ₀ s24, hx_24 θ₀ s24,
        encodeKey_update_eq (j := 24) (by decide) θ₀ s24] using hfac, hcap⟩)
    fun s24 _ u hu hne => ?_).trans (by norm_num)
  obtain ⟨hu_ins, hb⟩ := Finset.mem_filter.mp hu
  rw [hZ2_24 θ₀ s24, hx_24 θ₀ s24] at hu_ins
  rw [hx_24 θ₀ s24] at hb
  obtain ⟨hf, hsub⟩ := z2BucketOf_eq_imp_fac_and_sub hth _ u (xOf θ₀) hb
  rw [encodeKey_update_eq (j := 24) (by decide) θ₀ s24 u,
    encodeKey_update_eq (j := 24) (by decide) θ₀ s24 (xOf θ₀)] at hf
  have hmask (v : Fin U) : z2HashOf c U n_max (Function.update θ₀ 24 s24) v =
      (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s24 (⟨3, hs3⟩, toW0 v)).val :=
    by
      rw [z2HashOf, evalSingleSeed_eq_evalSalted 24 _ hs3 (w := v.val) (toW0 v).isLt,
        Function.update_self, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Fin.isLt _)]
      rfl
  exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hu_ins).resolve_left hne, hf⟩, by
    simpa only [Nat.zero_xor, maskLowBits, hmask] using hsub⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
