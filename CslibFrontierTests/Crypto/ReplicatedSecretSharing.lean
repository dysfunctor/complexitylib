/-
Copyright (c) 2026 Abdulrahman Diaa, D-Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, D-Diaa, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Family
import CslibFrontier.Crypto.Protocols.MPC.IKNP
import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Malicious
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Generic
import CslibFrontier.Crypto.Protocols.SecretSharing.Replicated
import CslibFrontier.Crypto.Protocols.SecretSharing.Replicated.PRSS
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Replicated secret sharing, malicious 3PC, and sequential batch OT tests
-/

set_option linter.privateModule false

/-!
## Concrete Witnesses for Replicated / CNF Secret Sharing, Local Multiplication, and PRSS/PRZS

Non-vacuity witnesses exercising:

* `(n = 3, t = 1)` threshold replicated secret sharing over `ZMod 7`: share counts (`C(3, 1) = 3`,
  `C(2, 1) = 2`, alphabet size `49`), exact authorized reconstruction, unqualified perfect privacy,
  zero-communication local multiplication `5 * 4 = 6 (mod 7)`, and exact uniformity on
  `zeroSumSubgroup {0} (ZMod 7)`.
* A genuinely non-threshold 4-party monotone access structure `{{0, 1}, {0, 2}, {1, 2, 3}}` over
  `ZMod 7`: maximal unqualified sets `{{0, 3}, {1, 2}, {1, 3}, {2, 3}}`, heterogeneous per-party
  share counts `(3, 2, 2, 1)`, exact reconstruction, and exact privacy.
* Word-level PRSS and PRZS over `(3, 1)` threshold sharing with a concrete family: exact
  `przsThresholdBoolWeights` values on `T = {0}` and the malformed-query guards of
  `prssWordSecret`, `przsWordShare`, and `przsThresholdIdealOracle`.
-/

section

namespace CslibFrontierTests.Crypto.ReplicatedSecretSharing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

/-- The `(3, 1)` threshold access structure (any 2 of 3 parties reconstruct, any 1 learns
nothing). -/
abbrev witness31Access : AccessStructure (Fin 3) := AccessStructure.threshold (Fin 3) 2

/-- Non-vacuity witness for `(n = 3, t = 1)` over `ZMod 7`: verifies `C(3, 1) = 3` total shares,
`C(2, 1) = 2` shares per party (`|Share| = 49`), authorized reconstruction on `{0, 1}`,
unauthorized privacy on `{0}`, exact zero-communication local multiplication `5 * 4 = 6 (mod 7)`
with `2 * 1 < 3`, and single-hop hidden-set count `1`. -/
theorem witness_threshold_3_1_zmod7 :
    let S := replicatedUniformAccessScheme witness31Access (ZMod 7) (by decide)
    (maxUnqual witness31Access).card = 3 ∧
      (∀ i : Fin 3, ((maxUnqual witness31Access).filter (i ∉ ·)).card = 2) ∧
      (∀ i : Fin 3, Fintype.card (ReplicatedShare witness31Access (ZMod 7) i) = 49) ∧
      (hiddenShares witness31Access ({0} : Finset (Fin 3))).card = 1 ∧
      (∃ (x y : maxUnqual witness31Access → ZMod 7),
        (∑ T : maxUnqual witness31Access, x T) = 5 ∧
        (∑ T : maxUnqual witness31Access, y T) = 4 ∧
        replicatedReconstruct witness31Access ({0, 1} : Finset (Fin 3))
          (fun i => replicatedShareOfAdditive witness31Access x i.val) = 5 ∧
        (∑ i : Fin 3, rssLocalMulShare (n := 3) (t := 1) (by decide) i
          (replicatedShareOfAdditive witness31Access x i)
          (replicatedShareOfAdditive witness31Access y i)) = (6 : ZMod 7)) ∧
      (∀ s₀ s₁ : ZMod 7,
        S.viewDist (uniformOfFintype _) {0} s₀ = S.viewDist (uniformOfFintype _) {0} s₁) := by
  intro S
  have hcard : (maxUnqual witness31Access).card = 3 := by
    simpa [witness31Access] using maxUnqual_threshold_card (n := 3) (t := 1) (by decide)
  have hparty : ∀ i : Fin 3, ((maxUnqual witness31Access).filter (i ∉ ·)).card = 2 := fun i => by
    simpa [witness31Access] using replicated_threshold_partyShare_card (n := 3) (t := 1) i
  have halph : ∀ i : Fin 3, Fintype.card (ReplicatedShare witness31Access (ZMod 7) i) = 49 :=
    fun i => by
      rw [replicated_shareAlphabet_card, hparty i, ZMod.card]
      rfl
  have hhid : (hiddenShares witness31Access ({0} : Finset (Fin 3))).card = 1 := by
    simpa [witness31Access] using
      hiddenShares_threshold_card_eq_one (n := 3) (t := 1) (B := {0}) (by decide)
  let x : maxUnqual witness31Access → ZMod 7 := fun T =>
    if T.val = {0} then 1 else if T.val = {1} then 2 else 2
  let y : maxUnqual witness31Access → ZMod 7 := fun T =>
    if T.val = {0} then 3 else if T.val = {1} then 1 else 0
  have hmu : maxUnqual witness31Access = {{0}, {1}, {2}} := by decide
  have hsumx : ∑ T : maxUnqual witness31Access, x T = 5 := by
    rw [Finset.sum_coe_sort _
      (fun T => if T = {0} then (1 : ZMod 7) else if T = {1} then 2 else 2), hmu]
    decide
  have hsumy : ∑ T : maxUnqual witness31Access, y T = 4 := by
    rw [Finset.sum_coe_sort _
      (fun T => if T = {0} then (3 : ZMod 7) else if T = {1} then 1 else 0), hmu]
    decide
  refine ⟨hcard, hparty, halph, hhid, ⟨x, y, hsumx, hsumy, ?_, ?_⟩, fun s₀ s₁ => ?_⟩
  · rw [replicatedReconstruct_ofAdditive witness31Access x (by decide), hsumx]
  · rw [rss_local_mul_of_two_mul_lt (n := 3) (t := 1) (by decide) x y, hsumx, hsumy]
    decide
  · exact S.viewDist_eq_of_not_authorized (Set.mem_singleton _)
      (show ¬ witness31Access.authorized {0} by decide) s₀ s₁

/-- Non-vacuity witness for ideal PRZS uniformity over `ZMod 7` with `(n = 3, t = 1)` and `B = {0}`:
verifies `Fintype.card (zeroSumSubgroup {0} (ZMod 7)) = 7`, concrete zero-sum membership
`![0, 3, 4] ∈ zeroSumSubgroup {0} (ZMod 7)` vs non-membership
`![1, 3, 3] ∉ zeroSumSubgroup {0} (ZMod 7)`, and exact uniformity on
`zeroSumSubgroup {0} (ZMod 7)`. -/
theorem witness_przsThreshold_ideal_3_1_zmod7 :
    let B : Finset (Fin 3) := {0}
    let T : maxUnqual (AccessStructure.threshold (Fin 3) 2) :=
      ⟨B, mem_maxUnqual_threshold (n := 3) (t := 1) (by decide)⟩
    Fintype.card (zeroSumSubgroup B (ZMod 7)) = 7 ∧
      (![0, 3, 4] : Fin 3 → ZMod 7) ∈ zeroSumSubgroup B (ZMod 7) ∧
      (![1, 3, 3] : Fin 3 → ZMod 7) ∉ zeroSumSubgroup B (ZMod 7) ∧
      (uniformOfFintype (ZMod 7)).map (fun r =>
          (⟨fun i => przsThresholdWeights T i • r,
            ⟨fun i hi => by
                dsimp only
                rw [przsThresholdWeights_eq_zero_of_mem T hi, zero_smul],
              by rw [← Finset.sum_smul, przsThresholdWeights_sum_eq_zero T,
                zero_smul]⟩⟩ : zeroSumSubgroup B (ZMod 7))) =
        uniformOfFintype (zeroSumSubgroup B (ZMod 7)) := by
  intro B _
  refine ⟨?_, ?_, ?_,
    przsThreshold_ideal_eq_uniformZeroSum (t := 1) (G := ZMod 7) (B := B) (by decide)⟩
  · decide
  · decide
  · decide

/-- Minimal authorized generating sets `{{0, 1}, {0, 2}, {1, 2, 3}}` for a 4-party non-threshold
monotone access structure (`P₀` with either `P₁` or `P₂`, or `{P₁, P₂, P₃}` together). -/
def witnessNonThreshGenerators : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 2, 3}}

/-- Non-threshold 4-party monotone access structure generated by `{{0, 1}, {0, 2}, {1, 2, 3}}`. -/
abbrev witnessNonThreshAccess : AccessStructure (Fin 4) :=
  AccessStructure.ofSets (witnessNonThreshGenerators : Set (Finset (Fin 4)))

/-- `witnessNonThreshAccess` is genuinely non-threshold: `{0, 1}` of size `2` is authorized while
`{0, 3}` of size `2` is not. -/
theorem witnessNonThreshAccess_ne_threshold (k : ℕ) :
    witnessNonThreshAccess ≠ AccessStructure.threshold (Fin 4) k := by
  intro h
  have h01 : witnessNonThreshAccess.authorized ({0, 1} : Finset (Fin 4)) := by decide
  have h03 : ¬ witnessNonThreshAccess.authorized ({0, 3} : Finset (Fin 4)) := by decide
  rw [h, AccessStructure.threshold_authorized_iff] at h01 h03
  have hc1 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc3 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
  omega

/-- Non-vacuity witness for the non-threshold 4-party monotone access structure over `ZMod 7`:
verifies exact maximal unqualified sets `{{0, 3}, {1, 2}, {1, 3}, {2, 3}}` (`4` total shares),
heterogeneous per-party share counts `(3, 2, 2, 1)`, authorized reconstruction on `{0, 1}` and
`{1, 2, 3}`, and exact perfect privacy on unauthorized coalitions `{0, 3}` and `{1, 2}`. -/
theorem witness_nonThreshold_4party_zmod7 :
    let S := replicatedUniformAccessScheme witnessNonThreshAccess (ZMod 7) (by decide)
    (∀ k : ℕ, witnessNonThreshAccess ≠ AccessStructure.threshold (Fin 4) k) ∧
      maxUnqual witnessNonThreshAccess = {{0, 3}, {1, 2}, {1, 3}, {2, 3}} ∧
      (maxUnqual witnessNonThreshAccess).card = 4 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((0 : Fin 4) ∉ ·)).card = 3 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((1 : Fin 4) ∉ ·)).card = 2 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((2 : Fin 4) ∉ ·)).card = 2 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((3 : Fin 4) ∉ ·)).card = 1 ∧
      (∀ (r : ReplicatedKey witnessNonThreshAccess (ZMod 7)) (s : ZMod 7),
        S.reconstruct {0, 1} (S.view {0, 1} r s) = s ∧
        S.reconstruct {1, 2, 3} (S.view {1, 2, 3} r s) = s) ∧
      (∀ s₀ s₁ : ZMod 7,
        S.viewDist (uniformOfFintype _) {0, 3} s₀ = S.viewDist (uniformOfFintype _) {0, 3} s₁ ∧
        S.viewDist (uniformOfFintype _) {1, 2} s₀ = S.viewDist (uniformOfFintype _) {1, 2} s₁) := by
  intro S
  refine ⟨witnessNonThreshAccess_ne_threshold, by decide, by decide, by decide, by decide,
    by decide, by decide, fun r s => ?_, fun s₀ s₁ => ?_⟩
  · exact ⟨S.reconstruct_view_eq_secret r s
        (show witnessNonThreshAccess.authorized {0, 1} by decide),
      S.reconstruct_view_eq_secret r s
        (show witnessNonThreshAccess.authorized {1, 2, 3} by decide)⟩
  · exact ⟨S.viewDist_eq_of_not_authorized (Set.mem_singleton _)
        (show ¬ witnessNonThreshAccess.authorized {0, 3} by decide) s₀ s₁,
      S.viewDist_eq_of_not_authorized (Set.mem_singleton _)
        (show ¬ witnessNonThreshAccess.authorized {1, 2} by decide) s₀ s₁⟩

/-- Concrete boundary witness for word-level PRSS/PRZS on `(n = 3, t = 1)` threshold sharing with
the concrete family `fun key _ => key`: the threshold PRZS Boolean weights on `T = {0}` are exactly
`(false, true, true)` for parties `(0, 1, 2)`, and the malformed-query guard returns `[]` for a
length-`1` query at security parameter `2` in `prssWordSecret`, `przsWordShare`, and
`przsThresholdIdealOracle`. -/
theorem witness_word_prss_przs_boundary_3_1
    (keys : maxUnqual witness31Access → BitString 2) (keysVis : List Bool)
    (table : BitString 2 → zeroSumSubgroup ({0} : Finset (Fin 3)) (BitString 2)) (i : Fin 3) :
    let T : maxUnqual (AccessStructure.threshold (Fin 3) 2) :=
      ⟨{0}, mem_maxUnqual_threshold (n := 3) (t := 1) (by decide)⟩
    (przsThresholdBoolWeights T 0, przsThresholdBoolWeights T 1, przsThresholdBoolWeights T 2) =
        (false, true, true) ∧
      prssWordSecret (fun key _ => key) witness31Access 2 keys [true] = [] ∧
      przsWordShare (fun key _ => key) witness31Access (przsThresholdBoolWeights (t := 1)) 2 keys
        i [true] = [] ∧
      przsThresholdIdealOracle (fun key _ => key) ({0} : Finset (Fin 3)) 2 keysVis table i
        [true] = [] := by
  intro T
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [prssWordSecret, przsWordShare, przsThresholdIdealOracle]

end CslibFrontierTests.Crypto.ReplicatedSecretSharing

end

/-!
## Concrete Non-Vacuity and Boundary Witnesses for Active Replicated 3PC

Instantiates `CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.BatchVerify` and
`CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Malicious` on concrete finite-field witnesses
(`F = ZMod 11`, `M = 3`, corrupted party `c = 2`, plus the `M = 0` empty-batch boundary), including
direct evaluations of `malicious3PCRealDet` and `malicious3PCRealJointDet` under honest execution,
Stage-1 error injection, and selective Stage-2 `ρ`-opening tampering.
-/

section

namespace CslibFrontierTests.Crypto.Replicated3PCMalicious

open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Replicated3PC Cslib.Probability
open scoped ENNReal

/-- Concrete `M = 3` input sharings `a` over `ZMod 11` encoding secrets `(3, 5, 7)`. -/
def exampleA : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![1, 2, 0]
  | 1 => ![2, 1, 2]
  | 2 => ![4, 1, 2]

/-- Concrete `M = 3` input sharings `b` over `ZMod 11` encoding secrets `(2, 4, 6)`. -/
def exampleB : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![1, 0, 1]
  | 1 => ![1, 1, 2]
  | 2 => ![2, 2, 2]

/-- Concrete `M = 3` zero-sharings `α` over `ZMod 11` (each summing to `0 mod 11`). -/
def exampleAlpha : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![1, 2, 8]
  | 1 => ![3, 4, 4]
  | 2 => ![5, 1, 5]

/-- Concrete `M = 3` masking sharings `a'` over `ZMod 11`. -/
def exampleA' : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![3, 1, 2]
  | 1 => ![0, 4, 1]
  | 2 => ![2, 3, 5]

/-- Concrete zero-sharing `α'` over `ZMod 11` summing to `0 mod 11`. -/
def exampleAlpha' : RSS3Share (ZMod 11) := ![2, 3, 6]

/-- Concrete active multiplication sharings where corrupted party `c = 2` injects error `e_1 = 3`
into triple `1` while leaving triples `0` and `2` honest. -/
def exampleCShare : Fin 3 → RSS3Share (ZMod 11) := fun m =>
  let honest := rss3MulLocal (exampleA m) (exampleB m) (exampleAlpha m) 2
  rss3MulActive (exampleA m) (exampleB m) (exampleAlpha m) 2
    (if m = 1 then honest + 3 else honest)

/-- Concrete honest masking dot-product sharing `c'` over `ZMod 11`. -/
def exampleC' : RSS3Share (ZMod 11) :=
  rss3DotProd exampleA' exampleB exampleAlpha'

/-- Concrete `Mal3RealRand 3 (ZMod 11)` fixture matching `exampleA'`, `exampleAlpha`,
`exampleAlpha'`, and challenge `r = ![1, 1, 1]` for corrupted party `c = 2`. -/
def exampleRand : Mal3RealRand 3 (ZMod 11) where
  a'View m := partyHold (exampleA' m) 2
  αView m := exampleAlpha m 2
  α'View := exampleAlpha' 2
  challenge := ![1, 1, 1]
  αNext m := exampleAlpha m 0
  a'Hidden m := exampleA' m 1
  α'Next := exampleAlpha' 0

/-- Concrete active adversary for `c = 2` that injects `e_1 = 3` in multiplication `1` and follows
honest opening messages thereafter. -/
def exampleAdv : Mal3Adversary 3 (ZMod 11) where
  mulMsg v1 m :=
    rss3MulLocalOfHold (v1.aView m) (v1.bView m) (v1.αView m) + (if m = 1 then 3 else 0)
  dotMsg v1 := rss3DotProdLocal v1.a'View v1.bView + v1.α'View
  openRhoMsg := (mal3HonestAdversary 2).openRhoMsg
  openTMsg := (mal3HonestAdversary 2).openTMsg

/-- Concrete Stage-2 selective-tampering adversary for `c = 2`: honest in Stage 1 (`e = 0`,
`e_dot = 0`, so `T = 0`), sends true `ρ`-opening shares to honest party `0 = c + 1`, and forges
the `ρ_0`-opening share sent to honest party `1 = c + 2`. -/
def exampleStage2TamperAdv : Mal3Adversary 3 (ZMod 11) where
  mulMsg := (mal3HonestAdversary 2).mulMsg
  dotMsg := (mal3HonestAdversary 2).dotMsg
  openRhoMsg v1 r ρMissing m j :=
    (mal3HonestAdversary 2).openRhoMsg v1 r ρMissing m j + (if j = 1 ∧ m = 0 then 1 else 0)
  openTMsg := (mal3HonestAdversary 2).openTMsg

/-- Opening check on `exampleA 1`: tampered messages from `c = 2` trigger deterministic abort at
both honest parties `0` and `1`, honest opening recovers `5`, and `rss3OpenProtocol` succeeds with
probability `1`. -/
theorem rss3Open_zmod11_witness :
    rss3OpenVerifyActive (exampleA 1) 2 ![9, 7, 0] 0 = none ∧
    rss3OpenVerifyActive (exampleA 1) 2 ![9, 7, 0] 1 = none ∧
    rss3OpenVerifyActive (exampleA 1) 2 (fun j => exampleA 1 (j + 2)) 0 = some 5 ∧
    ((rss3OpenProtocol (ZMod 11)).evalWith noOracleWorld
      (fun i => partyHold (exampleA 1) i)).map Prod.snd =
      PMF.pure (fun _ => some (5 : ZMod 11)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hsec : reconstruct (exampleA 1) = (5 : ZMod 11) := by decide
  simpa [hsec] using rss3OpenProtocol_correct (exampleA 1)

/-- Concrete error extraction on `exampleCShare`: triple `1` carries error `3` while triples `0`
and `2` carry error `0`. -/
theorem mulErr_zmod11_witness :
    mulErr (exampleA 0) (exampleB 0) (exampleCShare 0) = 0 ∧
    mulErr (exampleA 1) (exampleB 1) (exampleCShare 1) = 3 ∧
    mulErr (exampleA 2) (exampleB 2) (exampleCShare 2) = 0 := by
  have hα0 : reconstruct (exampleAlpha 0) = 0 := by decide
  have hα1 : reconstruct (exampleAlpha 1) = 0 := by decide
  have hα2 : reconstruct (exampleAlpha 2) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [exampleCShare]
    rw [mulErr_rss3MulActive _ _ _ hα0 2]
    simp [rss3MulLocal]
  · dsimp only [exampleCShare]
    rw [mulErr_rss3MulActive _ _ _ hα1 2]
    simp [rss3MulLocal]
  · dsimp only [exampleCShare]
    rw [mulErr_rss3MulActive _ _ _ hα2 2]
    simp [rss3MulLocal]

/-- Concrete batched verification soundness witness (`F = ZMod 11`, `M = 3`, `c = 2`): single-check
acceptance is `1 / 11`, rejection is `10 / 11`, and 2-fold parallel acceptance is `(1 / 11) ^ 2`.
-/
theorem batchMulVerify_zmod11_M3_c2 :
    ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) true =
      1 / (11 : ℝ≥0∞) ∧
    ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) false =
      10 / (11 : ℝ≥0∞) ∧
    ((PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).map
      (batchMulVerifyParallel exampleA exampleB exampleCShare
        (fun _ => exampleA') (fun _ => exampleC'))) true = (1 / (11 : ℝ≥0∞)) ^ 2 := by
  have h3ne : (3 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have herrNe : ∃ m₀ : Fin 3,
      mulErr (exampleA m₀) (exampleB m₀) (exampleCShare m₀) ≠ 0 := by
    refine ⟨1, ?_⟩
    rw [mulErr_zmod11_witness.2.1]
    exact h3ne
  have hsound : ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) true =
      1 / (11 : ℝ≥0∞) := by
    simpa [ZMod.card] using
      batchMulVerify_sound_eq exampleA exampleB exampleCShare exampleA' exampleC' herrNe
  have hcatch : ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) false =
      10 / (11 : ℝ≥0∞) := by
    let p := (PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')
    have hsum : p true + p false = 1 := by
      have hts := p.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at hts
      exact hts
    have h11 : (11 : ℝ≥0∞) ≠ 0 := by norm_num
    have hadd : (1 / (11 : ℝ≥0∞)) + (10 / (11 : ℝ≥0∞)) = 1 := by
      rw [← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self h11 (ENNReal.natCast_ne_top 11)
    have hneTop : (1 / (11 : ℝ≥0∞)) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top h11
    have heq : (1 / (11 : ℝ≥0∞)) + p false = (1 / (11 : ℝ≥0∞)) + 10 / (11 : ℝ≥0∞) := by
      calc (1 / (11 : ℝ≥0∞)) + p false = p true + p false := by rw [hsound]
        _ = 1 := hsum
        _ = (1 / (11 : ℝ≥0∞)) + 10 / (11 : ℝ≥0∞) := hadd.symm
    exact (ENNReal.add_right_inj hneTop).mp heq
  have hpar : ((PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).map
      (batchMulVerifyParallel exampleA exampleB exampleCShare
        (fun _ => exampleA') (fun _ => exampleC'))) true = (1 / (11 : ℝ≥0∞)) ^ 2 := by
    simpa [ZMod.card] using
      batchMulVerify_parallel_sound_eq (k := 2) exampleA exampleB exampleCShare
        (fun _ => exampleA') (fun _ => exampleC') herrNe
  exact ⟨hsound, hcatch, hpar⟩

/-- Concrete Stage-2 selective-tampering boundary witness: forging `ρ_0` solely to honest party
`1 = c + 2` (while staying honest in Stage 1 so `T = 0` and sending valid `ρ` to honest party
`0 = c + 1`) sets `tFromPrev = none` and propagates the Stage-2 abort into Stage 3 so both honest
parties reject and output `none`. -/
theorem stage2_tamper_abort_propagates :
    let out := malicious3PCRealDet exampleA exampleB 2 exampleStage2TamperAdv exampleRand
    let joint := malicious3PCRealJointDet exampleA exampleB 2 exampleStage2TamperAdv exampleRand
    out.extractedMulErr 0 = 0 ∧
    out.extractedMulErr 1 = 0 ∧
    out.extractedMulErr 2 = 0 ∧
    out.tFromNext.isSome = true ∧
    out.tFromPrev = none ∧
    out.acceptedNext = false ∧
    out.acceptedPrev = false ∧
    joint.outputNext = none ∧
    joint.outputPrev = none := by
  decide

/-- Concrete Stage-1 cheating evaluation on `exampleRand` (`r = ![1, 1, 1]`): `exampleAdv` injects
exact error `e_1 = 3` (leaving `e_0 = e_2 = 0`), does not cancel `T = 3 ≠ 0`, and causes both
honest parties to reject (`outputNext = none`, `outputPrev = none`). -/
theorem stage1_cheat_rejected_on_exampleRand :
    let out := malicious3PCRealDet exampleA exampleB 2 exampleAdv exampleRand
    let joint := malicious3PCRealJointDet exampleA exampleB 2 exampleAdv exampleRand
    out.extractedMulErr 0 = 0 ∧
    out.extractedMulErr 1 = 3 ∧
    out.extractedMulErr 2 = 0 ∧
    out.extractedDotErr = 0 ∧
    out.acceptedNext = false ∧
    out.acceptedPrev = false ∧
    joint.outputNext = none ∧
    joint.outputPrev = none := by
  decide

/-- Concrete honest execution evaluation on `exampleRand`: both honest parties accept and their
delivered replicated output shares reconstruct the exact products `(6, 9, 9) : ZMod 11` of
`(3, 5, 7)` and `(2, 4, 6)`. -/
theorem honest_exec_delivers_products_on_exampleRand :
    let out := malicious3PCRealDet exampleA exampleB 2 (mal3HonestAdversary 2) exampleRand
    let joint := malicious3PCRealJointDet exampleA exampleB 2 (mal3HonestAdversary 2) exampleRand
    out.acceptedNext = true ∧
    out.acceptedPrev = true ∧
    (joint.outputNext.map fun s =>
      (s 0).1 + (s 0).2 + (mal3HonestAdversary 2).mulMsg out.stage1 0) = some 6 ∧
    (joint.outputNext.map fun s =>
      (s 1).1 + (s 1).2 + (mal3HonestAdversary 2).mulMsg out.stage1 1) = some 9 ∧
    (joint.outputNext.map fun s =>
      (s 2).1 + (s 2).2 + (mal3HonestAdversary 2).mulMsg out.stage1 2) = some 9 := by
  decide

/-- Empty-batch (`M = 0`) boundary check: honest `batchMulVerify` and `malicious3PCReal` accept
with probability `1` even when there are zero multiplication triples. -/
theorem malicious3PC_empty_batch_complete :
    ((PMF.uniformOfFintype (Fin 0 → ZMod 11)).map
      (batchMulVerify Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 exampleAlpha')) true = 1 ∧
    (malicious3PCReal (M := 0) (F := ZMod 11) Fin.elim0 Fin.elim0 0
      (mal3HonestAdversary 0)).map
        (fun o => (o.extractedMulErr, o.extractedDotErr, o.acceptedNext, o.acceptedPrev)) =
      PMF.pure (fun _ => 0, 0, true, true) := by
  have hα' : reconstruct exampleAlpha' = 0 := by decide
  have hdot : dotErr (M := 0) (R := ZMod 11) Fin.elim0 Fin.elim0 exampleAlpha' = 0 := by
    simp [dotErr, hα']
  exact ⟨batchMulVerify_complete Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 exampleAlpha'
      (fun m => m.elim0) hdot,
    malicious3PC_honest_complete Fin.elim0 Fin.elim0 0⟩

end CslibFrontierTests.Crypto.Replicated3PCMalicious

end

/-!
## Tests for the batched transfer from sequential single transfers

A client of `CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential` under module encapsulation.

* The choice-bit convention is checked on two transfers of natural numbers with four distinct
  offered values: the choice bit `true` selects the value offered at `true`, which the sender
  submits as the second component of its pair, and the receiver's output lists the answers in the
  order of the transfers. A transposed pair or a reversed order fails these checks.
* The boundary `k = 0` has the empty schedule, and `k` transfers have `k` oracle rounds.
* In the single-transfer hybrid model every distinguisher has advantage zero against
  `seqBatchOT k M`, for every coalition.
* `semiHonestAdvantage_seqBatchOT_compose_le_mul` is applied to a plain-model single transfer that
  the library already has: the three-message DDH transfer over `ZMod 5`, which is perfectly private
  against a corrupted sender. The batched transfer over it then has advantage zero against a
  corrupted sender, for every number of transfers. So the hypothesis of that theorem is satisfiable
  by a protocol without oracles, and its bound is attained with value zero.
* `seqBatchOT` composes with the fair-coin DDH transfer `ddhOTProbProtocol` of `ddhOTProbFamily` as
  it stands, giving a plain-model protocol for the batched transfer of group elements, and
  `semiHonestAdvantage_seqBatchOT_compose_le` applies to it for any simulators of the DDH transfer.
* With words as values, `seqBatchOT` over any single transfer of words is a transfer subprotocol
  of `Yao.composedProtocol`: it has the input and output types of `batchOTSpec k (List Bool)`.
* With `m`-bit strings as values, `seqBatchOT κ (BitString m)` over any single transfer of `m`-bit
  strings is a subprotocol for the base-transfer oracle of the IKNP extension `iknpProtocol`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
namespace CslibFrontierTests.Crypto.SeqBatchOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped ENNReal

/-- The sender's values in two transfers: transfer `j` offers `10 * j` at `false` and `10 * j + 1`
at `true`. -/
def offers : Fin 2 → Bool → ℕ := fun j b => 10 * j.val + if b then 1 else 0

/-- The receiver's choice bits: `true` in transfer `0` and `false` in transfer `1`. -/
def choices : Fin 2 → Bool := fun j => decide (j = 0)

/-- The input pair of the two transfers. -/
def inputs : (i : Fin 2) → (batchOTSpec 2 ℕ).Query () i :=
  Fin.cases offers fun _ => choices

/-- In transfer `0` the sender submits the pair `(0, 1)`: the value offered at `false` first. -/
example : batchOTQueryAt (0 : Fin 2) 0 (inputs 0) = ((0, 1) : ℕ × ℕ) := rfl

/-- In transfer `1` the sender submits the pair `(10, 11)`. -/
example : batchOTQueryAt (1 : Fin 2) 0 (inputs 0) = ((10, 11) : ℕ × ℕ) := rfl

/-- The receiver submits its choice bits in the order of the transfers. -/
example : batchOTQueryAt (0 : Fin 2) 1 (inputs 1) = true ∧
    batchOTQueryAt (1 : Fin 2) 1 (inputs 1) = false := ⟨rfl, rfl⟩

/-- The single transfers answer `1` (the value at `true` of transfer `0`) and `10` (the value at
`false` of transfer `1`). -/
example : otOutputs (fun s => batchOTQueryAt (0 : Fin 2) s (inputs s)) 1 = (1 : ℕ) ∧
    otOutputs (fun s => batchOTQueryAt (1 : Fin 2) s (inputs s)) 1 = (10 : ℕ) := ⟨rfl, rfl⟩

/-- The execution of `seqBatchOT 2 ℕ` on `inputs` is deterministic, and the receiver outputs `1`
and `10`, in the order of the transfers. -/
example : ((seqBatchOT 2 ℕ).evalWith (otWorld ℕ) inputs).map (fun r => (r.2 1 0, r.2 1 1)) =
    PMF.pure ((1, 10) : ℕ × ℕ) := by
  rw [evalWith_seqBatchOT, PMF.pure_map]
  rfl

/-- No transfers: the schedule is empty. -/
example (M : Type) : seqBatchOTSchedule 0 M = [] := rfl

/-- `k` transfers take `k` oracle rounds. -/
example (k : ℕ) (M : Type) : (seqBatchOTSchedule k M).length = k := List.length_replicate

/-- In the single-transfer hybrid model, every distinguisher has advantage zero against
`seqBatchOT k M`, for every coalition, including both parties and none. -/
example (k : ℕ) (M : Type) (I : Finset (Fin 2)) (x : (i : Fin 2) → (batchOTSpec k M).Query () i)
    (D : ((i : I) → PartyView ((batchOTSpec k M).Query ()) (fun _ => Unit)
        (seqBatchOTSchedule k M) i) × ((i : Fin 2) → (batchOTSpec k M).Answer () i) →
      ProbComp Bool) :
    semiHonestAdvantage (seqBatchOT k M) (otWorld M) (batchOTFunctionality k M) I
      (seqBatchOTSim k M I) x D = 0 :=
  (perfectSemiHonestPrivate_seqBatchOT k M).semiHonestAdvantage_eq_zero I x D

/-- **The batched transfer over the DDH transfer on `ZMod 5`, corrupted sender.** The three-message
DDH transfer is perfectly private against a corrupted sender (`semiHonestAdvantage_ddhOT_sender`),
so the hypothesis of `semiHonestAdvantage_seqBatchOT_compose_le_mul` holds with `ε = 0` for the
coalition `{0}`, for any family of simulators whose sender simulator is `ddhOTSenderSim`. The
plain-model batched transfer of `k` values then has advantage zero against a corrupted sender. -/
example (k : ℕ)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (ZMod 5)) (OTIn (ZMod 5))
      (DDHOTCoins 5) (OTOut (ZMod 5)) J)
    (hS : S₂ {0} = ddhOTSenderSim (1 : ZMod 5) 5)
    (x : (i : Fin 2) → (batchOTSpec k (ZMod 5)).Query () i)
    (D : ((i : ({0} : Finset (Fin 2))) → PartyView ((batchOTSpec k (ZMod 5)).Query ())
        (Schedule.ComposedCoins (fun _ => DDHOTCoins 5) (fun _ => Unit)
          (seqBatchOTSchedule k (ZMod 5)))
        (Schedule.compose (fun _ => ddhOTSchedule (ZMod 5)) (seqBatchOTSchedule k (ZMod 5))) i) ×
      ((i : Fin 2) → (batchOTSpec k (ZMod 5)).Answer () i) → ProbComp Bool) :
    semiHonestAdvantage ((seqBatchOT k (ZMod 5)).compose fun _ => ddhOTProtocol (1 : ZMod 5) 5)
      noOracleWorld (batchOTFunctionality k (ZMod 5)) {0}
      (composeSim (seqBatchOT k (ZMod 5)) (seqBatchOTSim k (ZMod 5) {0}) (fun _ => S₂)) x D =
      0 := by
  have h := semiHonestAdvantage_seqBatchOT_compose_le_mul k (ZMod 5) noOracleWorld
    (ddhOTProtocol (1 : ZMod 5) 5) S₂ {0} 0
    (fun q D' => by rw [hS, semiHonestAdvantage_ddhOT_sender (1 : ZMod 5) 5 q D', ENNReal.coe_zero])
    x D
  rw [mul_zero, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at h
  exact h

/-- **The batched transfer over the fair-coin DDH transfer of `ddhOTProbFamily`.** At every security
parameter `n` and group description `d`, `seqBatchOT` composes with `ddhOTProbProtocol` as it
stands, giving a plain-model protocol for `k` transfers of group elements, and
`semiHonestAdvantage_seqBatchOT_compose_le` bounds its semi-honest advantage by the hybrid bound
over the `k` DDH transfers, for any simulators of the DDH transfer. -/
example (F : PrimeOrderGroupFamily) (k n : ℕ) (d : F.Desc)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → (batchOTSpec k (F.Carrier d)).Query () i)
    (D : ((i : I) → PartyView ((batchOTSpec k (F.Carrier d)).Query ())
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (fun _ => Unit) (seqBatchOTSchedule k (F.Carrier d)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (seqBatchOTSchedule k (F.Carrier d))) i) ×
      ((i : Fin 2) → (batchOTSpec k (F.Carrier d)).Answer () i) → ProbComp Bool) :
    (semiHonestAdvantage ((seqBatchOT k (F.Carrier d)).compose fun _ => F.ddhOTProbProtocol n d)
        noOracleWorld (batchOTFunctionality k (F.Carrier d)) I
        (composeSim (seqBatchOT k (F.Carrier d)) (seqBatchOTSim k (F.Carrier d) I) (fun _ => S₂))
        x D : ℝ≥0∞) ≤
      Composition.replacementBound (otWorld (F.Carrier d)) noOracleWorld
        (fun _ => F.ddhOTProbProtocol n d) (fun _ => S₂) I (seqBatchOT k (F.Carrier d)).steps
        (fun i => (x i, ()))
        (fun res => D (fun i : I => ⟨x i.val, ((), (res.1 i).1), (res.1 i).2⟩, res.2)) :=
  semiHonestAdvantage_seqBatchOT_compose_le k (F.Carrier d) noOracleWorld
    (F.ddhOTProbProtocol n d) S₂ I x D

/-- **The batched transfer of words as the transfer subprotocol of Yao's protocol.** For every
protocol `Sub` for a single transfer of words, `seqBatchOT` over `Sub` has the input and output
types of `batchOTSpec c.evaluatorLen (List Bool)` and so is accepted by `Yao.composedProtocol`. -/
noncomputable example {Fn : Type} (G : Garbling.Scheme Fn) (n : ℕ) (c : Yao.Params G)
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (Sub : Protocol 2 spec₂ sc₂ (OTIn (List Bool)) Coins₂ (OTOut (List Bool))) :=
  Yao.composedProtocol G n c ((seqBatchOT c.evaluatorLen (List Bool)).compose fun _ => Sub)

/-- **The batched transfer as the base transfers of the IKNP extension.** `iknpProtocol H` takes
`batchOTSpec κ (BitString m)` as its base-transfer oracle. For every protocol `Sub` for a single
transfer of `m`-bit strings, `seqBatchOT κ (BitString m)` over `Sub` is a subprotocol for that
oracle, so the composition is a protocol for `m` transfers of values in `L` in the model of
`Sub`. -/
noncomputable example {κ m : ℕ} {L : Type} [AddCommGroup L] (H : Fin m → BitString κ → L)
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (Sub : Protocol 2 spec₂ sc₂ (OTIn (BitString m)) Coins₂ (OTOut (BitString m))) :=
  (iknpProtocol H).compose fun _ => (seqBatchOT κ (BitString m)).compose fun _ => Sub

end CslibFrontierTests.Crypto.SeqBatchOT
