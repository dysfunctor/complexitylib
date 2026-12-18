/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.InitialPilotDetector
import CslibFrontier.Computability.LogSpaceDerandomization.FineProductMean

/-!
# Direct first positive pilot correction and RAW allocation

The deterministic `pilotCorrection` constructor applies the bounded scalar cutoff and the
newly completed initial maximum directly to the completed RAW call, without invoking the
stochastic incoming-gate preparation or `HierarchyPilotStability`. This module isolates the
direct constructor, its uniform range, fourth-root stability, RAW walk allocation, allocated
single-bin accuracy, and canonical target identification from the normalized child in
`InitialPilotCorrection`.

## Main definitions

* `initialPilotMaximum`: the clipped running maximum of zero and the computed detector.
* `initialPilotCorrection`: the direct first positive pilot constructor.
* `initialPilotRawSteps`: positive finite RAW walk allocation from the dense input moment.

## Main results

* `initialPilotCorrection_mem_Icc`: uniform range for arbitrary computed children.
* `initialPilotCorrection_constants`, `initialPilotCorrection_root_moment`: fourth-root error
  paid by the completed RAW and detector calls.
* `initialPilotRaw_allocated`: full-coordinate walk payment against the literal RAW mean.
* `initialPilotCorrection_accuracy`: allocated accuracy from genuine completed lower calls.
* `initialTrueCorrection_eq_canonical`: canonical target of the first direct correction.
-/
public section
noncomputable section
open Finset Cslib Cslib.Probability
open scoped BigOperators
namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix
attribute [local instance] Classical.propDecidable
variable {P J : ℕ} [Fact P.Prime]

/-- Initial maximum, after the actual source-aware detector has completed.
The detector's RAW allocation may differ from that of the parent RAW child. -/
@[expose] def initialPilotMaximum
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ) (detectorSteps : ℕ) :=
  PilotRowRecipe.maximum 0
    (initialPilotDetector HP D R bin ks kt kb ss st cutoff h C detectorSteps)

/-- The deterministic first positive pilot constructor, in matrix units. This is the
literal direct constructor of `hierarchyTaskEval`, distinct from its normalized child. -/
@[expose] def initialPilotCorrection
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ)
    (rawSteps detectorSteps : ℕ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  rate kt * HP.toHierarchyParams.atomCutoff
    (initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps σ x y / rate kt) *
      HP.γ (initialPilotMaximum HP D R bin ks kt kb ss st cutoff h C detectorSteps y)

/-- The direct first correction remains bounded for arbitrary signed computed children. -/
theorem initialPilotCorrection_mem_Icc
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ)
    (rawSteps detectorSteps : ℕ) (σ : Environment P J) (x y : ZMod P) :
    initialPilotCorrection HP D R bin ks kt kb ss st cutoff h C rawSteps detectorSteps σ x y ∈
      Set.Icc 0 (rate kt * HP.Q HP.toHierarchyParams.atomCap) := by
  unfold initialPilotCorrection
  exact ⟨by positivity, (mul_le_of_le_one_right (by positivity) (HP.γ_le_one _)).trans
    (by gcongr; exact HP.toHierarchyParams.atomCutoff_le _)⟩

/-- Global root constants for the direct pilot constructor are fixed before the
prime, rates, requests and child functions. Only the scalar source cutoff is clipped. -/
theorem initialPilotCorrection_constants
    (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ Lq Lg : ℝ, 0 ≤ Lq ∧ 0 ≤ Lg ∧ ∀ a b m n : ℝ,
      |(HP.toHierarchyParams.atomCutoff a * HP.γ m) ^ (4⁻¹ : ℝ) -
        (HP.toHierarchyParams.atomCutoff b * HP.γ n) ^ (4⁻¹ : ℝ)| ≤
      Lq * |a - b| + Lg * |m - n| := by
  obtain ⟨Lq, hq⟩ := HP.Q_root
  obtain ⟨⟨Lg, hg⟩, _⟩ := HP.cutoff_roots HP.γ (by simp)
  let B := HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ)
  refine ⟨Lq, B * Lg, Lq.coe_nonneg, mul_nonneg
    (Real.rpow_nonneg (HP.Q_nonneg _) _) Lg.coe_nonneg, ?_⟩
  intro a b m n
  have hc : |min HP.toHierarchyParams.atomCap (max 0 a) -
      min HP.toHierarchyParams.atomCap (max 0 b)| ≤ |a - b| :=
    (abs_min_sub_min_le_max _ _ _ _).trans <| max_le (by simp) <| by
      rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0
  have hq' : |HP.toHierarchyParams.atomCutoff a ^ (4⁻¹ : ℝ) -
      HP.toHierarchyParams.atomCutoff b ^ (4⁻¹ : ℝ)| ≤ Lq * |a - b| := by
    have h := hq.dist_le_mul (min HP.toHierarchyParams.atomCap (max 0 a))
      (min HP.toHierarchyParams.atomCap (max 0 b))
    simp only [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hc Lq.coe_nonneg)
  have hg' := hg.dist_le_mul m n
  simp only [Real.dist_eq] at hg'
  have hb : HP.toHierarchyParams.atomCutoff b ^ (4⁻¹ : ℝ) ≤ B :=
    Real.rpow_le_rpow (HP.toHierarchyParams.atomCutoff_nonneg _)
      (HP.toHierarchyParams.atomCutoff_le _) (by norm_num)
  have hm : HP.γ m ^ (4⁻¹ : ℝ) ≤ 1 :=
    Real.rpow_le_one (HP.γ_nonneg _) (HP.γ_le_one _) (by norm_num)
  rw [Real.mul_rpow (HP.toHierarchyParams.atomCutoff_nonneg _) (HP.γ_nonneg _),
    Real.mul_rpow (HP.toHierarchyParams.atomCutoff_nonneg _) (HP.γ_nonneg _)]
  have he : HP.toHierarchyParams.atomCutoff a ^ (4⁻¹ : ℝ) * HP.γ m ^ (4⁻¹ : ℝ) -
      HP.toHierarchyParams.atomCutoff b ^ (4⁻¹ : ℝ) * HP.γ n ^ (4⁻¹ : ℝ) =
      (HP.toHierarchyParams.atomCutoff a ^ (4⁻¹ : ℝ) -
        HP.toHierarchyParams.atomCutoff b ^ (4⁻¹ : ℝ)) * HP.γ m ^ (4⁻¹ : ℝ) +
      HP.toHierarchyParams.atomCutoff b ^ (4⁻¹ : ℝ) *
        (HP.γ m ^ (4⁻¹ : ℝ) - HP.γ n ^ (4⁻¹ : ℝ)) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (HP.γ_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (HP.toHierarchyParams.atomCutoff_nonneg _) _)]
  exact add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) hm).trans hq')
    ((mul_le_mul hb hg' (abs_nonneg _) (Real.rpow_nonneg (HP.Q_nonneg _) _)).trans_eq
      (by ring))

/-- Error of the literal direct constructor is paid by its two genuine completed
children. The initial maximum is assembled here, rather than assumed accurate. -/
theorem initialPilotCorrection_root_moment
    (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ Lq Lg : ℝ, 0 ≤ Lq ∧ 0 ≤ Lg ∧
    ∀ (P J : ℕ) [Fact P.Prime] (D : ZMod P) (R : RoleProfile J)
      (bin ks kt kb : ℕ) (ss st : List (ZMod P))
      (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ)
      (rawSteps detectorSteps : ℕ),
    let X := X R.source (side P ks) (CopyPadding.identifier D ss)
    let Y := Y R.terminal (side P kt) (CopyPadding.identifier D st)
    let M := PilotRowRecipe.maximum 0 (initialTrueDetector HP D R ks kt ss st C)
    let target := fun (_ : Environment P J) x y =>
      rate kt * HP.toHierarchyParams.atomCutoff (C x y / rate kt) * HP.γ (M y)
    rootDistPow 4 P (rate ks) X Y
      (initialPilotCorrection HP D R bin ks kt kb ss st cutoff h C rawSteps detectorSteps)
      target ≤
    64 * (((rate kt) ^ (4⁻¹ : ℝ) * Lq / rate kt) ^ 4 *
      rowNormPow 4 P (rate ks) X Y (fun σ x y =>
        initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps σ x y - C x y) +
      ((rate kt) ^ (4⁻¹ : ℝ) * Lg) ^ 4 *
        rowNormPow 4 P (rate ks) X Y (fun _ _ y =>
          initialPilotDetector HP D R bin ks kt kb ss st cutoff h C detectorSteps y -
            initialTrueDetector HP D R ks kt ss st C y)) := by
  obtain ⟨Lq, Lg, hq, hg, hc⟩ := initialPilotCorrection_constants HP
  refine ⟨Lq, Lg, hq, hg, ?_⟩
  intro P J inst D R bin ks kt kb ss st cutoff h C rawSteps detectorSteps X Y M target
  let A := initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps
  let d := initialPilotDetector HP D R bin ks kt kb ss st cutoff h C detectorSteps
  let t := initialTrueDetector HP D R ks kt ss st C
  let ar := (rate kt) ^ (4⁻¹ : ℝ) * Lq / rate kt
  let ag := (rate kt) ^ (4⁻¹ : ℝ) * Lg
  let F := fun σ x y => ar * |A σ x y - C x y|
  let G := fun (_ : Environment P J) (_ : ZMod P) y => ag * |d y - t y|
  have har : 0 ≤ ar := by positivity
  have hag : 0 ≤ ag := by positivity
  have hNu : 0 ≤ (P : ℝ) * rate ks := by positivity
  have he (σ : Environment P J) (x y : ZMod P) :
      |initialPilotCorrection HP D R bin ks kt kb ss st cutoff h C rawSteps detectorSteps
        σ x y ^ (4⁻¹ : ℝ) - target σ x y ^ (4⁻¹ : ℝ)| ≤ F σ x y + G σ x y + 0 := by
    have hm := PilotRowRecipe.maximum_stability (0 : ZMod P → ℝ) d 0 t y
    simp only [Pi.zero_apply, sub_self, abs_zero] at hm
    rw [max_eq_right (abs_nonneg (d y - t y))] at hm
    have hh := hc (A σ x y / rate kt) (C x y / rate kt)
      (PilotRowRecipe.maximum 0 d y) (M y)
    rw [← sub_div, abs_div, abs_of_pos (rate_pos kt)] at hh
    have hr (q g : ℝ) (hq : 0 ≤ q) (hg : 0 ≤ g) :
        (rate kt * q * g) ^ (4⁻¹ : ℝ) =
          (rate kt) ^ (4⁻¹ : ℝ) * (q * g) ^ (4⁻¹ : ℝ) := by
      rw [mul_assoc, Real.mul_rpow (rate_pos kt).le (mul_nonneg hq hg)]
    dsimp only [initialPilotCorrection, target]
    rw [hr _ _ (HP.toHierarchyParams.atomCutoff_nonneg _) (HP.γ_nonneg _),
      hr _ _ (HP.toHierarchyParams.atomCutoff_nonneg _) (HP.γ_nonneg _),
      ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (rate_pos kt).le _)]
    apply (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (rate_pos kt).le _)).trans
    have hh' := mul_le_mul_of_nonneg_left hm hg
    dsimp only [F, G, ar, ag]
    have ht := mul_le_mul_of_nonneg_left hh'
      (Real.rpow_nonneg (rate_pos kt).le (4⁻¹ : ℝ))
    change _ ≤ _ at ht
    convert add_le_add_left ht
      ((rate kt) ^ (4⁻¹ : ℝ) * Lq / rate kt * |A σ x y - C x y|) using 1 <;>
      dsimp only [M, t] <;> ring
  have hb := rowNormPow_le_three (X := X) (Y := Y) hNu
    (fun σ x y => initialPilotCorrection HP D R bin ks kt kb ss st cutoff h C
      rawSteps detectorSteps σ x y ^ (4⁻¹ : ℝ) - target σ x y ^ (4⁻¹ : ℝ))
    F G (fun _ _ _ => 0)
    (fun _ _ _ => mul_nonneg har (abs_nonneg _))
    (fun _ _ _ => mul_nonneg hag (abs_nonneg _)) (fun _ _ _ => le_rfl)
    (fun σ x y _ _ => he σ x y)
  have hf : rowNormPow 4 P (rate ks) X Y F =
      ar ^ 4 * rowNormPow 4 P (rate ks) X Y (fun σ x y => A σ x y - C x y) := by
    rw [show F = (fun σ x y => ar * |A σ x y - C x y|) from rfl, rowNormPow_mul har]
    simp only [rowNormPow, abs_abs]
  have hg' : rowNormPow 4 P (rate ks) X Y G =
      ag ^ 4 * rowNormPow 4 P (rate ks) X Y (fun _ _ y => d y - t y) := by
    rw [show G = (fun _ _ y => ag * |d y - t y|) from rfl, rowNormPow_mul hag]
    simp only [rowNormPow, abs_abs]
  have hz : rowNormPow 4 P (rate ks) X Y (fun _ _ _ => (0 : ℝ)) = 0 := by
    simp [rowNormPow]
  simpa only [rootDistPow, hf, hg', hz, add_zero, Nat.cast_ofNat] using hb

/-- Allocate RAW directly from its genuine dense input moment. The tolerance is
chosen before completing the call; no final RAW error is part of the input. -/
@[expose] def initialPilotRawSteps
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ) (ε : ℝ) : ℕ :=
  max 1 (spectralWalkLength (walkContraction J)
    (32 * rowNormPow 4 P (rate ks)
      (X R.source (side P ks) (CopyPadding.identifier D ss))
      (Y R.terminal (side P kt) (CopyPadding.identifier D st))
      (initialPilotRaw HP D R bin ks kt kb ss st cutoff h C)) ε 0)

/-- Any upper bound `M ≥ 0` on the input fourth moment yields a positive walk length
`max 1 (spectralWalkLength (walkContraction J) (32 * M) ε 0)` meeting centered-noise `ε ^ 4`. -/
theorem walk_noise_allocated {V : Type*} [Fintype V]
    (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ) [NeZero Ls] [NeZero Lt] (hs : Ls ≤ P) (ht : Lt ≤ P)
    (a b : V → ZMod P) {N u M ε : ℝ} (hNu : 0 ≤ N * u) (hM : 0 ≤ M) (hε : 0 < ε)
    (F : Environment P J → Matrix V V ℝ)
    (hF : rowNormPow 4 N u (X s Ls a) (Y t Lt b) F ≤ M) :
    let steps := max 1 (spectralWalkLength (walkContraction J) (32 * M) ε 0)
    0 < steps ∧ rowNormPow 4 N u (X s Ls a) (Y t Lt b)
      (fun σ x y => conditionalWalk (X s Ls a) (Y t Lt b)
        (graph s t hst Ls Lt hs ht a b) (fun _ _ => steps) F σ x y -
        rowSliceMean (X s Ls a) (Y t Lt b) F x y) ≤ ε ^ 4 := by
  intro steps
  have hp := walkContraction_payment J
    (mul_nonneg (by norm_num) hM) hε 0 steps (Nat.le_max_right _ _)
  simp only [pow_zero, mul_one] at hp
  refine ⟨lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), ?_⟩
  have hn := noise s t hst Ls Lt hs ht a b hNu steps F
  have hw : 0 ≤ 32 * walkContraction J ^ (2 * steps) :=
    mul_nonneg (by norm_num) (pow_nonneg (walkContraction_pos J).le _)
  exact ((hn.trans (mul_le_mul_of_nonneg_left hF hw)).trans_eq (by ring)).trans hp

/-- The RAW allocation pays the actual full-coordinate walk against its literal mean. -/
theorem initialPilotRaw_allocated
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ) {ε : ℝ} (hε : 0 < ε) :
    let X := X R.source (side P ks) (CopyPadding.identifier D ss)
    let Y := Y R.terminal (side P kt) (CopyPadding.identifier D st)
    let input := initialPilotRaw HP D R bin ks kt kb ss st cutoff h C
    let steps := initialPilotRawSteps HP D R bin ks kt kb ss st cutoff h C ε
    0 < steps ∧ rowNormPow 4 P (rate ks) X Y (fun σ x y =>
      initialPilotWalk HP D R bin ks kt kb ss st cutoff h C steps σ x y -
        rowSliceMean X Y input x y) ≤ ε ^ 4 :=
  walk_noise_allocated R.source R.terminal R.source_terminal (side P ks) (side P kt)
    (side_le P ks) (side_le P kt) (CopyPadding.identifier D ss) (CopyPadding.identifier D st)
    (by positivity) (by positivity) hε _ le_rfl

/-- Positive tolerances for both genuine children are fixed before their calls.
The reference uses the true initial detector, identified with the canonical one below.
The explicit single-bin mean hypotheses are inherited from the computed dense RAW law.
This theorem is for the direct pilot constructor; normalized-child accuracy is separate. -/
theorem initialPilotCorrection_accuracy
    (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ L Lq Lg : ℝ, 0 ≤ L ∧ 0 ≤ Lq ∧ 0 ≤ Lg ∧
    ∀ (P J : ℕ) [Fact P.Prime] (D : ZMod P), D ≠ 0 →
    ∀ (R : RoleProfile J) (H : Horizon P) (bin ks kt : ℕ),
    ks ≤ H.maxExponent → kt ≤ H.maxExponent →
    ∀ (ss st : List (ZMod P)) (cutoff h : ℝ → ℝ)
      (C : Matrix (ZMod P) (ZMod P) ℝ),
    (∀ v, cutoff v ≠ 0 → h v = 1) →
    ∀ η : ℝ, 0 < η → (∀ v, v ≤ η → HP.ρ v = 1) →
    2 * (1 + 32 / η) ≤ HP.K →
    (∀ x y, 0 ≤ C x y) → C *ᵥ 1 ≤ 1 →
    (∀ x y, rate kt * cutoff (C x y / rate kt) = C x y) →
    ∀ π : ℝ, 0 < π →
    (∀ y, π ≤ (dens {t : FrameChannel P 4 1 | frameRetains P 4 (side P kt) t
      (CopyPadding.identifier D st y)} : ℝ)) →
    ∀ ε : ℝ, 0 < ε →
    let payment := 64 * (((rate kt) ^ (4⁻¹ : ℝ) * Lq / rate kt) ^ 4 +
      ((rate kt) ^ (4⁻¹ : ℝ) * Lg) ^ 4)
    let tolerance := ε / (1 + payment)
    let detectorPayment := (P : ℝ) * rate kt / (rate ks * π)
    let rawSteps := initialPilotRawSteps HP D R bin ks kt kt ss st cutoff h C tolerance
    let detectorSteps := initialPilotSteps HP L D R bin kt kt kt ss st cutoff h C
      (tolerance / (1 + detectorPayment))
    0 < rawSteps ∧ 0 < detectorSteps ∧
    rootDistPow 4 P (rate ks)
      (X R.source (side P ks) (CopyPadding.identifier D ss))
      (Y R.terminal (side P kt) (CopyPadding.identifier D st))
      (initialPilotCorrection HP D R bin ks kt kt ss st cutoff h C rawSteps detectorSteps)
      (fun _ x y => rate kt * HP.toHierarchyParams.atomCutoff (C x y / rate kt) *
        HP.γ (PilotRowRecipe.maximum 0 (initialTrueDetector HP D R ks kt ss st C) y)) ≤ ε ^ 4 := by
  obtain ⟨L, hL, hd⟩ := initialPilotDetector_accuracy HP
  obtain ⟨Lq, Lg, hq, hg, hc⟩ := initialPilotCorrection_root_moment HP
  refine ⟨L, Lq, Lg, hL, hq, hg, ?_⟩
  intro P J inst D hD R H bin ks kt hks hkt ss st cutoff h C hkh η hη hρη hK hC hC1
    hcover π hπ hY ε hε payment tolerance detectorPayment rawSteps detectorSteps
  have hp0 : 0 ≤ payment := by dsimp only [payment]; positivity
  have ht : 0 < tolerance := div_pos hε (by linarith)
  obtain ⟨hrs, hr⟩ := initialPilotRaw_allocated HP D R bin ks kt kt ss st cutoff h C ht
  rw [initialPilotRaw_mean_eq_of_cover HP D hD R H bin ks kt hks hkt ss st cutoff h C
    hkh hη hρη hK hC hC1 hcover] at hr
  obtain ⟨hds, he⟩ := hd P J D hD R H bin ks kt hkt ss st cutoff h C hkh η hη hρη hK
    hC hC1 hcover π hπ hY tolerance ht
  refine ⟨hrs, hds, (hc P J D R bin ks kt kt ss st cutoff h C rawSteps detectorSteps).trans ?_⟩
  refine ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity))) (by norm_num)).trans_eq ?_).trans
    (calibrated_fourth_moment hp0 hε)
  dsimp only [payment]; ring

/-- The genuine first correction target is the canonical pilot correction, including
its actual stage rate and newly completed maximum. -/
theorem initialTrueCorrection_eq_canonical
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (hD : D ≠ 0)
    (R : RoleProfile J) (ks kt : ℕ) (ss st : List (ZMod P))
    (C : Matrix (ZMod P) (ZMod P) ℝ)
    (hC : ∀ x y, 0 ≤ C x y) (hCf : ∀ x y, C x y ≤ rate kt) (x y : ZMod P) :
    rate kt * HP.toHierarchyParams.atomCutoff (C x y / rate kt) *
      HP.γ (PilotRowRecipe.maximum 0 (initialTrueDetector HP D R ks kt ss st C) y) =
    pilotCorrection (HP.toHierarchyParams.cutoff (rate kt)) HP.γ
      (columnDetector (canonicalChannel id (rate kt)) (canonicalChannel id (rate kt))
        HP.ϕ HP.ρ HP.J HP.K (rate kt)) C 1 x y := by
  have ht : initialTrueDetector HP D R ks kt ss st C y ≤ 1 := by
    change min 1 (max 0 _) ≤ 1
    exact min_le_left _ _
  rw [PilotRowRecipe.maximum, Pi.zero_apply,
    min_eq_right (max_le zero_le_one (max_le zero_le_one ht))]
  rw [initialTrueDetector_eq_canonical HP D hD R ks kt ss st C,
    HP.toHierarchyParams.atomCutoff_eq (div_nonneg (hC x y) (rate_pos kt).le)
      ((div_le_one (rate_pos kt)).mpr (hCf x y) |>.trans (by
        have := Nat.cast_nonneg (α := ℝ) HP.k; linarith))]
  rw [pilotCorrection_succ_apply, pilotMax_succ, pilotMax_zero]
  simp only [pilotInput, pilotCorrection_zero, zero_mul, add_zero,
    Pi.sup_apply, Pi.zero_apply, HP.toHierarchyParams.cutoff_apply, ← max_assoc, max_self]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
