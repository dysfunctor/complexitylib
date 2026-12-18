/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.MPC.ICPAuthenticatedShamir.Concrete
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses for Honest-Dealer ICP-Authenticated Robust Shamir Sharing

Non-redundant finite witnesses for
`CslibFrontier/Crypto/Protocols/MPC/ICPAuthenticatedShamir.lean` and
`CslibFrontier/Crypto/Protocols/MPC/ICPAuthenticatedShamir/Concrete.lean`:

1. **`icAuthWitness5_forgery_satisfiability_and_rejection` (`ZMod 5`, `n = 3, t = 1`, `C = {0}`):**
   - Honest party acceptance (`icAuthAccepted ... 1 = true` and `2 = true`) alongside a concrete
     failing forgery when `b (0, 1) = 2` (rejected by verifier `1`, recovering exact `s = 0`).
   - Concrete **cheating-event satisfiability witness**: when unit keys satisfy `b (0, 1) = 1`
     and `b (0, 2) = 1`, party `0` shifts its share from `0` to `1` with mask `-1`, passing both
     honest verifiers and forcing `icAuthReconstruct` to output a nonzero secret (`≠ 0`) on a
     supported outcome of `icAuthAuthRun`.
2. **`icAuthWitness13_sound_lt_one` (`ZMod 13`, `n = 5, t = 2`, `2 * t + 1 ≤ n < 3 * t + 1`):**
   - Evaluates `icAuth_reconstruct_sound_le` to a concrete `< 1` regime (`≤ 6 / 12 = 1 / 2 < 1`).
3. **Concrete-security amplification, single-forger success probability, threshold breaks, and
   asymptotics:**
   - Single-corrupt honest-verifier threshold amplification (`1 / 24` over `ZMod 13`, `n = 5, t = 2`
     with `C = {0}` vs `1 / 2` worst-case bound) and exact `0` failure for `C = ∅`.
   - Exact `7 / 16` reconstruction failure probability for `icAuthActiveShiftForgeAdv` over `ZMod 5`
     (`n = 3, t = 1`), refuting any `Game.SuccWithin` bound `1 / 3` via `Game.SuccWithin.not_of_lt`.
   - Probability-`1` / advantage-`1` threshold breaks for `t + 1 ≤ |C|` and `n ≤ 2 * t`
     (`n = 2, t = 1`).
   - Asymptotic `Game.Indistinguishable` instantiation over `GaloisField 2 (κ + 3)` with
     `n κ = 2 * κ + 3` and `t κ = κ + 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCICPAuthenticatedShamir

open Cslib.Crypto.Protocols.MPC.ICSignature
open Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir
open Cslib.Crypto.Protocols.SecretSharing

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Explicit 3-party, threshold-1 Shamir parameters over `ZMod 5` (`2 * 1 + 1 ≤ 3 < 3 * 1 + 1`). -/
def icAuthParams5 : Shamir.Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- Explicit 5-party, threshold-2 Shamir parameters over `ZMod 13` (`2 * 2 + 1 ≤ 5 < 3 * 2 + 1`). -/
def icAuthParams13 : Shamir.Params (ZMod 13) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 13)
  point_injective := by decide
  point_nonzero := by decide

/-- Concrete cheating-event satisfiability and rejection boundary witness over `ZMod 5`
(`n = 3, t = 1`, corrupt coalition `C = {0}`, secret `s = 0`):
- With `bBad (0, 1) = 2`, party `0`'s shift forgery fails honest verifier `1`
  (`icAuthAccepted = false`) and `icAuthReconstruct` recovers the exact secret `0`.
- With `bGood _ = 1`, party `0`'s shift forgery fools both honest verifiers `1, 2`
  (`icAuthAccepted = true`) and yields a supported output of `icAuthAuthRun` strictly different from
  the dealt secret `0`. -/
theorem icAuthWitness5_forgery_satisfiability_and_rejection :
    let C : Finset (Fin 3) := {0}
    let sh : Fin 3 → ZMod 5 := Shamir.share icAuthParams5 0 0
    let y : Fin 3 → Fin 3 → ZMod 5 := 0
    let bGood : Fin 3 × Fin 3 → (ZMod 5)ˣ := fun _ => 1
    let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    let bBad : Fin 3 × Fin 3 → (ZMod 5)ˣ := fun ij => if ij.1 = 0 ∧ ij.2 = 1 then u2 else 1
    let adv : ICAuthAdversary (ZMod 5) 3 C :=
      { forgeSigs := fun _ _ _ => ⟨1, fun _ => -1⟩
        forgeVotes := fun _ _ _ _ => false }
    let stGood := icAuthStateOf sh y bGood
    let stBad := icAuthStateOf sh y bBad
    icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 1 = true ∧
      icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 0 = false ∧
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stBad) (icAuthOpenSigs C adv stBad) = 0 ∧
      icAuthAccepted icAuthParams5 (icAuthVotes C adv stGood) 0 = true ∧
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stGood) (icAuthOpenSigs C adv stGood) ≠ 0 ∧
      ∃ s' ∈ (icAuthAuthRun icAuthParams5 C adv 0 0).support, s' ≠ 0 := by
  intro C sh y bGood u2 bBad adv stGood stBad
  have hBad1 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 1 = true :=
    icAuth_honest_always_accepted icAuthParams5 (by decide) C (by decide) adv sh y bBad
      (by decide)
  have hBad2 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 2 = true :=
    icAuth_honest_always_accepted icAuthParams5 (by decide) C (by decide) adv sh y bBad
      (by decide)
  have hBad0 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 0 = false := by
    have hv : Finset.univ.filter (fun j => icAuthVotes C adv stBad j 0 = true) = {2} := by
      have hsh0 : sh 0 = 0 := by simp [sh]
      have hj1 : icAuthVotes C adv stBad 1 0 = false := by
        suffices (1 : ZMod 5) + -2 ≠ 0 by
          simpa [icAuthVotes, icAuthOpenSigs, icAuthStateOf, CheckVec.Verify, C, adv, stBad,
            bBad, u2, hsh0, y] using this
        decide
      ext j
      fin_cases j
      · simp [Finset.mem_filter, icAuthVotes, C, adv]
      · simp [Finset.mem_filter, hj1]
      · simp [Finset.mem_filter, icAuthVotes, icAuthOpenSigs, icAuthStateOf, CheckVec.Verify, C,
          adv, stBad, bBad, sh, y]
    simp [icAuthAccepted, icAuthParams5, hv]
  have hBadSet : icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stBad) = {1, 2} := by
    ext j
    fin_cases j <;> simp [icAuthAcceptedSet, hBad0, hBad1, hBad2]
  have hRecBad :
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stBad)
        (icAuthOpenSigs C adv stBad) = 0 := by
    rw [icAuthReconstruct]
    have hauth : Shamir.authorized icAuthParams5
        (icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stBad)) := by
      rw [hBadSet]
      change icAuthParams5.threshold + 1 ≤ ({1, 2} : Finset (Fin 3)).card
      simp only [icAuthParams5]
      decide
    have hopen :
        (fun i : icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stBad) =>
            (icAuthOpenSigs C adv stBad i.val).val) =
          fun i => Shamir.share icAuthParams5 0 0 i.val := by
      ext ⟨i, hi⟩
      have hi0 : i ∉ C := by
        rw [hBadSet] at hi
        fin_cases i <;> simp_all [C]
      simp [icAuthOpenSigs, stBad, icAuthStateOf, sh, hi0]
    rw [hopen]
    exact Shamir.reconstruct_share_eq_secret icAuthParams5 0 0 hauth
  have hGood0 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stGood) 0 = true := by
    have hsub : ({1, 2} : Finset (Fin 3)) ⊆
        Finset.univ.filter (fun j => icAuthVotes C adv stGood j 0 = true) := by
      intro j hj
      fin_cases j <;>
        simp_all [icAuthVotes, icAuthOpenSigs, icAuthStateOf, CheckVec.Verify, C, adv, stGood,
          bGood, sh, y]
    have hcard : ({1, 2} : Finset (Fin 3)).card ≤
        (Finset.univ.filter (fun j => icAuthVotes C adv stGood j 0 = true)).card :=
      Finset.card_le_card hsub
    have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    rw [h12] at hcard
    dsimp only [icAuthAccepted, icAuthParams5]
    exact decide_eq_true hcard
  have hGood1 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stGood) 1 = true :=
    icAuth_honest_always_accepted icAuthParams5 (by decide) C (by decide) adv sh y bGood (by decide)
  have hGood2 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stGood) 2 = true :=
    icAuth_honest_always_accepted icAuthParams5 (by decide) C (by decide) adv sh y bGood (by decide)
  have hGoodSet : icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stGood) = Finset.univ := by
    ext j
    fin_cases j <;> simp [icAuthAcceptedSet, hGood0, hGood1, hGood2]
  have hRecGood :
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stGood)
        (icAuthOpenSigs C adv stGood) ≠ 0 := by
    rw [icAuthReconstruct]
    let S := icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stGood)
    let i0 : S := ⟨0, by dsimp only [S]; rw [hGoodSet]; exact Finset.mem_univ 0⟩
    have hopen :
        (fun i : S => (icAuthOpenSigs C adv stGood i.val).val) = Pi.single i0 (1 : ZMod 5) := by
      ext ⟨i, hi⟩
      fin_cases i
      · simp [icAuthOpenSigs, adv, C, i0]
      · simp [icAuthOpenSigs, stGood, icAuthStateOf, C, sh, i0]
      · simp [icAuthOpenSigs, stGood, icAuthStateOf, C, sh, i0]
    change Shamir.reconstruct icAuthParams5 S
        (fun i : S => (icAuthOpenSigs C adv stGood i.val).val) ≠ 0
    rw [hopen, Shamir.reconstruct, Shamir.Polynomial.reconstruct_single, one_mul]
    exact Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
      (fun a b hab => Subtype.ext (icAuthParams5.point_injective hab))
      (fun a => icAuthParams5.point_nonzero a.val) i0
  refine ⟨hBad1, hBad0, hRecBad, hGood0, hRecGood,
    icAuthReconstruct icAuthParams5 (icAuthVotes C adv stGood) (icAuthOpenSigs C adv stGood), ?_,
    hRecGood⟩
  rw [icAuthAuthRun, icAuthVectors, PMF.map_comp, PMF.mem_support_map_iff]
  refine ⟨(y, bGood), (PMF.mem_support_iff _ _).mpr ?_, rfl⟩
  rw [Cslib.Probability.PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Concrete `n = 5, t = 2` soundness bound evaluation over `ZMod 13` (`|Fˣ| = 12`):
failure probability is `≤ 6 / 12 = 1 / 2 < 1` (strictly in the non-vacuous `< 1` regime). -/
theorem icAuthWitness13_sound_lt_one (C : Finset (Fin 5)) (hC : C.card ≤ 2)
    (adv : ICAuthAdversary (ZMod 13) 5 C) (s : ZMod 13) :
    ((icAuthRun icAuthParams13 C adv s).toOuterMeasure {s' | s' ≠ s}).toReal ≤ (1 : ℝ) / 2 := by
  have h := icAuth_reconstruct_sound_le icAuthParams13 (by decide) C hC adv s
  rw [ZMod.card 13] at h
  change _ ≤ ((2 * (5 - 2) : ℕ) : ℝ) / ((13 : ℝ) - 1) at h
  exact h.trans (by norm_num)

section ConcreteWitnesses

open Cslib Cslib.Crypto
open scoped NNReal

private def icAuthParamsNoHM : Shamir.Params (ZMod 5) (Fin 2) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- Concrete coalition-size amplification (`n = 5, t = 2` over `ZMod 13`, `|C| = 1`): failure
probability drops by `12x` from `1 / 2` to `1 * 6 / 12 ^ 2 = 1 / 24`. -/
example :
    ((icAuthRun icAuthParams13 ({0} : Finset (Fin 5))
        (icAuthShiftForgeAdv ({0} : Finset (Fin 5)) 0) 0).toOuterMeasure
        {s' | s' ≠ 0}).toReal ≤ (1 : ℝ) / 24 := by
  have h := icAuth_reconstruct_sound_choose_le icAuthParams13 (by decide) ({0} : Finset (Fin 5))
    (by decide) (icAuthShiftForgeAdv ({0} : Finset (Fin 5)) 0) 0
  rw [ZMod.card 13] at h
  have hcard : ({0} : Finset (Fin 5)).card = 1 := by decide
  rw [hcard] at h
  change _ ≤ ((1 * (5 - 1).choose (2 + 1 - 1) : ℕ) : ℝ) / ((13 : ℝ) - 1) ^ (2 + 1 - 1) at h
  rw [show (5 - 1 : ℕ).choose (2 + 1 - 1) = 6 by decide] at h
  exact h.trans (by norm_num)

/-- Concrete empty-coalition soundness (`C = ∅`, `n = 3, t = 1` over `ZMod 5`):
`icAuthReconstruct_succWithin_of_card` at `c = 0` gives exact `0` failure probability. -/
example :
    Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
      (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card = 0)
      (fun _ _ => 0) ∧
      Game.succProbability (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5))
        (icAuthAbstainAdv (fun _ => ∅)) 0) = 0 := by
  have hs := icAuthReconstruct_succWithin_of_card
    (F := fun _ => ZMod 5) (n := fun _ => 3) (fun _ => icAuthParams5)
    (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card = 0)
    (fun _ => by decide) (fun _ => 0) (fun _ => by decide) (fun _ _ _ hw => hw _)
    (fun _ => (0 : ZMod 5))
  have h0 : Game.SuccWithin
      (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
      (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card = 0)
      (fun _ _ => 0) :=
    hs.mono fun _ _ => by simp
  have hp : Game.succProbability (icAuthReconstructGame (fun _ => icAuthParams5)
      (fun _ => (0 : ZMod 5)) (icAuthAbstainAdv (fun _ => ∅)) 0) = 0 :=
    le_antisymm (h0 0 () _ fun _ => by simp [icAuthAbstainAdv]) bot_le
  exact ⟨h0, hp⟩

/-- Single-forger witness over `ZMod 5` (`n = 3, t = 1`, `C = {0}`): `icAuthActiveShiftForgeAdv`
wins `icAuthReconstructGame` with exact probability `1 - (1 - 1 / 4) ^ 2 = 7 / 16 < 1 / 2`,
refuting any `Game.SuccWithin` bound `1 / 3` via `Game.SuccWithin.not_of_lt`. -/
example :
    Game.succProbability (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5))
        (icAuthActiveShiftForgeAdv (fun _ => {0}) (fun _ => 0)) 0) = (7 : ℝ≥0) / 16 ∧
      ¬ Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
        (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card ≤ 1) (fun _ _ => (1 : ℝ≥0) / 3) := by
  have heq := succProbability_icAuthReconstructGame_shiftForgeAdv
    (F := fun _ => ZMod 5) (n := fun _ => 3) (fun _ => icAuthParams5)
    (fun _ => ({0} : Finset (Fin 3))) (fun _ => 0) (fun _ => (0 : ZMod 5)) 0
    (by decide) (by decide) (by decide)
  rw [ZMod.card 5] at heq
  change Game.succProbability _ = 1 - (1 - ((5 : ℝ≥0) - 1)⁻¹) ^ (3 - 1) at heq
  have h5_4 : (5 : ℝ≥0) - 1 = 4 := NNReal.coe_inj.mp (by norm_num)
  have h1_4 : (1 : ℝ≥0) - (4 : ℝ≥0)⁻¹ = 3 / 4 :=
    NNReal.coe_inj.mp (by
      rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num)
  have hval : (1 : ℝ≥0) - (1 - ((5 : ℝ≥0) - 1)⁻¹) ^ (3 - 1) = 7 / 16 := by
    rw [h5_4, h1_4]
    exact NNReal.coe_inj.mp (by
      rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num)
  have hexact : Game.succProbability (icAuthReconstructGame (fun _ => icAuthParams5)
      (fun _ => (0 : ZMod 5)) (icAuthActiveShiftForgeAdv (fun _ => {0}) (fun _ => 0)) 0) =
      (7 : ℝ≥0) / 16 :=
    heq.trans hval
  exact ⟨hexact, Game.SuccWithin.not_of_lt 0 ()
    (icAuthActiveShiftForgeAdv (fun _ => {0}) (fun _ => 0))
    (fun _ => by dsimp [icAuthActiveShiftForgeAdv]; decide)
    (by rw [hexact]; norm_num)⟩

/-- Threshold sharpness breaks (`ZMod 5`):
- `t + 1 = 2` corrupt parties `{0, 1}` break reconstruction (`= 1`) and privacy (`advantage = 1`).
- Non-honest-majority `n = 2, t = 1` with `|C| = 1 ≤ t` breaks reconstruction (`= 1`) under
  `icAuthAbstainAdv` on nonzero secret `s = 1`. -/
example :
    ¬ Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
        (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card ≤ 2) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.IndistinguishableWithin
        (icAuthPrivacyGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
        (icAuthPrivacyGame (fun _ => icAuthParams5) (fun _ => (1 : ZMod 5)))
        (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card ≤ 2) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParamsNoHM) (fun _ => (1 : ZMod 5)))
        (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card ≤ 1) (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Game.SuccWithin.not_of_lt 0 ()
      (icAuthActiveShiftForgeAdv (fun _ => {0, 1}) (fun _ => 0))
      (fun _ => by dsimp [icAuthActiveShiftForgeAdv]; decide) ?_
    rw [succProbability_icAuthReconstructGame_shiftForgeAdv_above_threshold
      (F := fun _ => ZMod 5) (n := fun _ => 3) (fun _ => icAuthParams5)
      _ _ _ 0 (by decide) (by decide)]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 ()
      (icAuthPrivacyReconstructAdv (fun _ => icAuthParams5) (fun _ => {0, 1}) (fun _ => 0))
      (fun _ => by dsimp [icAuthPrivacyReconstructAdv]; decide) ?_
    rw [advantage_icAuthPrivacyGame_reconstructAdv
      (F := fun _ => ZMod 5) (n := fun _ => 3) (fun _ => icAuthParams5)
      _ _ _ 0 (by decide) (by decide)]
    norm_num
  · refine Game.SuccWithin.not_of_lt 0 ()
      (icAuthAbstainAdv (fun _ => {0}))
      (fun _ => by dsimp [icAuthAbstainAdv]; decide) ?_
    rw [succProbability_icAuthReconstructGame_abstainAdv
      (F := fun _ => ZMod 5) (n := fun _ => 2) (fun _ => icAuthParamsNoHM)
      _ _ 0 (by decide) (by decide)]
    norm_num

private noncomputable instance (κ : ℕ) : Fintype (GaloisField 2 (κ + 3)) :=
  Fintype.ofFinite _

private noncomputable instance (κ : ℕ) : DecidableEq (GaloisField 2 (κ + 3)) :=
  Classical.decEq _

private lemma two_mul_add_three_lt_two_pow (κ : ℕ) : 2 * κ + 3 ≤ 2 ^ (κ + 3) - 1 := by
  induction κ with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']
    have hge : 1 ≤ 2 ^ (k + 3) := Nat.one_le_two_pow
    omega

private noncomputable def icAuthGFParams (κ : ℕ) :
    Shamir.Params (GaloisField 2 (κ + 3)) (Fin (2 * κ + 3)) where
  threshold := κ + 1
  threshold_lt_card := by
    rw [Fintype.card_fin]
    omega
  point i :=
    ((Fintype.equivFin {x : GaloisField 2 (κ + 3) // x ≠ 0}).symm
      ⟨i.val, by
        have hcard : Fintype.card {x : GaloisField 2 (κ + 3) // x ≠ 0} = 2 ^ (κ + 3) - 1 := by
          rw [Fintype.card_subtype_compl (fun x : GaloisField 2 (κ + 3) => x = 0),
            Fintype.card_eq_nat_card, GaloisField.card 2 (κ + 3) (by omega),
            Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩]
        rw [hcard]
        exact Nat.lt_of_lt_of_le i.isLt (two_mul_add_three_lt_two_pow κ)⟩).val
  point_injective := by
    intro a b hab
    have hsub := ((Fintype.equivFin {x : GaloisField 2 (κ + 3) // x ≠ 0}).symm.injective
      (Subtype.ext hab))
    exact Fin.ext (Fin.mk.inj hsub)
  point_nonzero := fun i =>
    ((Fintype.equivFin {x : GaloisField 2 (κ + 3) // x ≠ 0}).symm _).property

/-- Zero-free-parameter asymptotic reconstruction soundness over `GaloisField 2 (κ + 3)` with
`n κ = 2 * κ + 3` parties and threshold `t κ = κ + 1`. -/
example :
    ∀ s : (∀ κ, GaloisField 2 (κ + 3)),
      Game.Indistinguishable (icAuthReconstructGame icAuthGFParams s) (fun _ _ => PMF.pure false)
        (fun adv => ∀ᶠ κ in Filter.atTop, (adv.corrupt κ).card ≤ κ + 1) := by
  intro s
  refine icAuthReconstruct_indistinguishable_of_poly icAuthGFParams
    (fun κ => by simp [icAuthGFParams]; omega)
    ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id |>.add (.const 3)) ?_ s
  refine negligible_of_le (negligible_geometric (by norm_num : ((2 : ℝ≥0)⁻¹) < 1)) fun κ => ?_
  have hcard : Fintype.card (GaloisField 2 (κ + 3)) = 2 ^ (κ + 3) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 (κ + 3) (by omega)]
  have hpow : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have hle : 2 ^ κ + 1 ≤ Fintype.card (GaloisField 2 (κ + 3)) := by
    rw [hcard]
    have hmul : 2 ^ (κ + 3) = 8 * 2 ^ κ := by ring
    omega
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (le_tsub_of_add_le_right (by exact_mod_cast hle))

end ConcreteWitnesses

end CslibFrontierTests.Crypto.MPCICPAuthenticatedShamir
