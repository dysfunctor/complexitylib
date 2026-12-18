/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH.ControlConcrete
public import CslibFrontier.Crypto.Computational.ElGamal.MultiUser.Batch
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security and sharpness witnesses for batch multi-user ElGamal

Provides resource-indexed finite-control concrete security bounds (`Game.IndistinguishableWithin`)
and a matching zero-exponent refutation witness for executable `ProbComp` batch multi-user,
multi-challenge group-element ElGamal over `DecodablePrimeOrderGroupFamily`
(`CslibFrontier.Crypto.Computational.ElGamal.MultiUser.Batch`, `#4088`, `#5285`, `#11120`; generic
`PrimeOrderGroupFamily` Multi-DDH finite-control bounds live in
`CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH.ControlConcrete`):

* **Finite-control batch multi-user ElGamal IND-CPA (`WithinMultiUserBatchControl`,
  `multiUserBatchProb_of_controlWithin`, `exists_withinControlProfile_batchToMultiDDH`,
  `multiUserBatchProbControlWithin_of_multiDDH`, `multiUserBatchProbControlWithin_of_ddh`)**: reuses
  `Encryption.StageControlProfile` for two-stage `MultiUserBatchAdversary` attackers, gives
  adversary-independent two-stage wrapper overheads for `batchToMultiDDH` (uniform across challenge
  bits), proves tight two-world transfers from `multiUserBatchProbGame` to `WithinMultiDDHControl`
  and `WithinDDHControl` with zero `users n * challenges n` hybrid loss and fixed overheads hoisted
  outside `d` and `ε`, bounds the additive inverse-order and fair-coin sampling error
  (`multiUserBatchConcreteErr_lt_one`), and recovers uniform strict-PPT IND-CPA.
* **Sharpness and refutation witness (`batchZeroExpAdversary`)**: detects zero key or ephemeral
  exponents (`u₀ = 0` or `v₀ = 0`) on one challenge query `[0, g]`, achieving advantage at least
  `(F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n` (truncated `ℝ≥0` subtraction, strictly positive when
  `2 * F.order (d n) < 2 ^ n`) for any schedule `d` with `1 ≤ users n` and `1 ≤ challenges n`,
  refuting tighter `WithinMultiUserBatchControl` bounds from one hoisted polynomial
  `StageControlProfile` and refuting asymptotic batch multi-user IND-CPA whenever bounded-order
  conditions hold frequently.

## Scope

* Covers finite-control resource accounting for the closed non-adaptive two-stage batch multi-user
  ElGamal game `multiUserBatchProbGame` over `DecodablePrimeOrderGroupFamily`. Asymptotic
  (`Negligible`) adaptive LR-oracle bounds remain in
  `CslibFrontier/Crypto/Computational/ElGamal/MultiUser.lean`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchConcreteErr`: additive inverse-order
  and fair-coin sampling error incurred by reducing executable `multiUserBatchProbGame` to `DDH`
  (excluding the `2 * ε` `DDH` advantage term).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WithinMultiUserBatchControl`: finite-control
  `StageControlProfile` admissibility predicate on `MultiUserBatchAdversary` attackers (whose
  `WithinControlProfile` predicates ignore the security-parameter index `n`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchZeroExpAdversary`: zero-exponent sharpness and
  refutation attacker for `multiUserBatchProbGame`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProb_of_controlWithin`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_withinControlProfile_batchToMultiDDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProbControlWithin_of_multiDDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProbControlWithin_of_ddh`:
  finite-control batch multi-user ElGamal IND-CPA transfers to `MultiDDH` and `DDH` and asymptotic
  recovery.
* Zero-exponent refutations (`inv_order_sub_le_advantage_multiUserBatchProbGame_zeroExp`,
  `not_multiUserBatchProbControlWithin_zeroExp`, `not_indcpa_multiUserBatchProb_of_order_le`):
  concrete zero-exponent advantage lower bound, hoisted-profile `WithinMultiUserBatchControl`
  refutation, and asymptotic frequently-bounded-order refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.5 (Exercise 11.5(a), p. 459; Exercise 11.11, pp. 461–462).
* [M. Bellare, A. Boldyreva, S. Micali, *Public-Key Encryption in a Multi-User Setting: Security
  Proofs and Improvements*, EUROCRYPT 2000][BellareBoldyrevaMicali2000].
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Probability.ControlTime Encryption Game Turing.MultiTapeTM
open PrimeOrderGroupFamily
open scoped ENNReal NNReal

/-! ### Batch reduction additive error regime -/

section BatchErr

/-- Additive inverse-order and fair-coin sampling error incurred by reducing executable
`multiUserBatchProbGame` (with deterministic group schedule `desc`, `u` users, `q` challenges) to
single-instance `DDH` (excluding the `2 * ε` `DDH` advantage term). -/
@[expose] noncomputable def multiUserBatchConcreteErr (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (u q n : ℕ) : ℝ≥0 :=
  2 * ((F.order desc : ℝ≥0)⁻¹ + (2 * u * (1 + 2 * q) : ℝ≥0) / 2 ^ n) +
    2 * ((u + q : ℝ≥0) / 2 ^ n)

/-- Any group of prime order `≥ 3` together with `12 * u * (1 + 2 * q) + 6 * (u + q) < 2 ^ n`
keeps `F.multiUserBatchConcreteErr desc u q n` strictly below `1`. -/
theorem multiUserBatchConcreteErr_lt_one (F : DecodablePrimeOrderGroupFamily) {desc : F.Desc}
    {u q n : ℕ} (hord : 3 ≤ F.order desc)
    (hn : 12 * u * (1 + 2 * q) + 6 * (u + q) < 2 ^ n) :
    F.multiUserBatchConcreteErr desc u q n < 1 := by
  have hqpos : (0 : ℝ≥0) < F.order desc := Nat.cast_pos.mpr (by omega)
  have hord_le : (2 : ℝ≥0) * (F.order desc : ℝ≥0)⁻¹ ≤ 2 / 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ≥0) < 3)]
    exact_mod_cast (by omega : 2 * 3 ≤ 2 * F.order desc)
  have hpow : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n
  have hnum_nat : 3 * (4 * u * (1 + 2 * q) + 2 * (u + q)) < 2 ^ n :=
    (by ring : 3 * (4 * u * (1 + 2 * q) + 2 * (u + q)) = 12 * u * (1 + 2 * q) + 6 * (u + q)) ▸ hn
  have hnum : (3 : ℝ≥0) * (4 * u * (1 + 2 * q) + 2 * (u + q)) < 2 ^ n := by
    exact_mod_cast hnum_nat
  have hsamp_lt : (4 * u * (1 + 2 * q) + 2 * (u + q) : ℝ≥0) / 2 ^ n < 1 / 3 := by
    rw [div_lt_div_iff₀ hpow (by norm_num : (0 : ℝ≥0) < 3)]
    simpa [mul_comm, one_mul] using hnum
  have hrew : F.multiUserBatchConcreteErr desc u q n =
      2 * (F.order desc : ℝ≥0)⁻¹ + (4 * u * (1 + 2 * q) + 2 * (u + q) : ℝ≥0) / 2 ^ n := by
    simp only [multiUserBatchConcreteErr]; ring
  rw [hrew]
  exact (add_lt_add_of_le_of_lt hord_le hsamp_lt).trans_eq (by norm_num)

end BatchErr

/-! ### Finite-control batch multi-user, multi-challenge ElGamal IND-CPA bounds -/

section BatchControl

/-- A two-stage `MultiUserBatchAdversary` over `F` satisfies finite-control `StageControlProfile`
`B` at security parameter `n` when `choose` runs within `B.choose` on `encMultiUserPKInput F` and
`guess` runs within `B.guess` on `encMultiUserGuessInput` (each `WithinControlProfile` ignores its
security-parameter argument `n`). -/
@[expose] def WithinMultiUserBatchControl (F : PrimeOrderGroupFamily) (n : ℕ)
    (B : StageControlProfile) (A : MultiUserBatchAdversary F) : Prop :=
  WithinControlProfile (encMultiUserPKInput F) encMultiUserChoiceOut n B.choose
      (fun x => A.choose x.secParam x.groupParameters x.publicKeys) ∧
    WithinControlProfile encMultiUserGuessInput encBool n B.guess
      (fun x => A.guess x.secParam x.advState x.ciphertexts)

/-- Recover uniform strict-PPT IND-CPA security for executable `multiUserBatchProbGame` from
finite-control `WithinMultiUserBatchControl` bounds whose error surface is negligible for every
polynomially bounded `StageControlProfile`. -/
theorem multiUserBatchProb_of_controlWithin {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {ε : ℕ → StageControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
      (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) := by
  intro A hA
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact negligible_of_le (hneg ⟨B₁, B₂⟩ hB₁ hB₂) fun n =>
    hconc n ⟨B₁, B₂⟩ A ⟨hw₁ n, hw₂ n⟩

private theorem exists_withinControlProfile_batchToMultiDDH_bit
    (F : DecodablePrimeOrderGroupFamily) {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
        (B : StageControlProfile),
        WithinMultiUserBatchControl F.toPrimeOrderGroupFamily n B A →
        WithinMultiDDHControl F.toPrimeOrderGroupFamily n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (F.batchToMultiDDH users challenges A bit) := by
  let encX := F.encMultiDDHInput
  let encC₁ := encMultiUserChoiceOut
  let encPair := encProd encX encC₁
  let encIn₂ := encProd encPair encUnit
  let glue : F.MultiDDHInput × MultiUserChoiceOut → ProbComp Unit := fun _ => pure ()
  let toRawPair : (F.MultiDDHInput × MultiUserChoiceOut) × Unit →
      RawBatchPostIn F.toPrimeOrderGroupFamily :=
    fun w => ⟨rawMultiDDHInput F w.1.1, w.1.2⟩
  let prep₂ : (F.MultiDDHInput × MultiUserChoiceOut) × Unit → MultiUserGuessInput :=
    fun w => (F.batchPostChooseDet users challenges bit (toRawPair w)).2
  let post : ((F.MultiDDHInput × MultiUserChoiceOut) × Unit) × Bool → Bool :=
    fun w => (F.batchPostChooseDet users challenges bit (toRawPair w.1)).1 && w.2
  have hprep₁ := F.computableInPolyTime_multiDDHPKInput
  have hglue : IsPPTOn encPair encUnit glue := by realize_ppt [glue]
  have hdet := F.computableInPolyTime_batchPostChooseDet husers hchallenges bit
  have hrawPair : ComputableInPolyTime toRawPair encIn₂
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) := by
    have hr := (F.computableInPolyTime_rawMultiDDHInput).comp
      ((ComputableInPolyTime.fst encX encC₁).comp (ComputableInPolyTime.fst encPair encUnit))
    have hc := (ComputableInPolyTime.snd encX encC₁).comp
      (ComputableInPolyTime.fst encPair encUnit)
    exact encRawBatchPostIn_mk_polyTime F.toPrimeOrderGroupFamily hr hc
  have hprep₂ : ComputableInPolyTime prep₂ encIn₂ encMultiUserGuessInput :=
    (hdet.comp hrawPair).snd'
  have hpostL : ComputableInPolyTime
      (fun w : ((F.MultiDDHInput × MultiUserChoiceOut) × Unit) × Bool =>
        (F.batchPostChooseDet users challenges bit (toRawPair w.1)).1)
      (encProd encIn₂ encBool) encBool :=
    (hdet.comp (hrawPair.comp (ComputableInPolyTime.fst encIn₂ encBool))).fst'
  have hpost : ComputableInPolyTime post (encProd encIn₂ encBool) encBool :=
    ComputableInPolyTime.bool_and.comp (hpostL.prod (ComputableInPolyTime.snd encIn₂ encBool))
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_twoStage_controlTime hprep₁ hglue hprep₂ hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n A B hA => ?_⟩
  exact (hwrap n B _ _ hA.1 hA.2).congr fun x => by
    simp [batchToMultiDDH, rawMultiDDHInput, glue, toRawPair, prep₂, post, multiDDHPKInput,
      pmf_norm, PMF.map]

/-- Adversary-independent finite-control lift for `F.batchToMultiDDH`: fixed wrapper overheads
`(kGlue, sGlue, c, d)` (depending only on `(F, users, challenges)`, uniform across `n`, `A`, `B`,
and `bit`) lift any `WithinMultiUserBatchControl` adversary to `WithinMultiDDHControl`. -/
theorem exists_withinControlProfile_batchToMultiDDH (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
        (B : StageControlProfile) (bit : Bool),
        WithinMultiUserBatchControl F.toPrimeOrderGroupFamily n B A →
        WithinMultiDDHControl F.toPrimeOrderGroupFamily n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (F.batchToMultiDDH users challenges A bit) := by
  obtain ⟨k0, s0, c0, d0, hc0, hd0, h0⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH_bit husers hchallenges false
  obtain ⟨k1, s1, c1, d1, hc1, hd1, h1⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH_bit husers hchallenges true
  let kGlue := max k0 k1
  let sGlue := max s0 s1
  let c := max c0 c1
  let d := max d0 d1
  refine ⟨kGlue, sGlue, c, d, le_trans hc0 (le_max_left _ _), le_trans hd0 (le_max_left _ _),
    fun n A B bit hA => ?_⟩
  cases bit
  · exact (h0 n A B hA).mono
      (by simp only [twoStageWrapperControlProfile]; omega)
      (by simp only [twoStageWrapperControlProfile]; omega)
      fun _ => twoStageWrapperSteps_le (le_max_left _ _) (le_max_left _ _)
        (fun _ => le_rfl) (fun _ => le_rfl) _
  · exact (h1 n A B hA).mono
      (by simp only [twoStageWrapperControlProfile]; omega)
      (by simp only [twoStageWrapperControlProfile]; omega)
      fun _ => twoStageWrapperSteps_le (le_max_right _ _) (le_max_right _ _)
        (fun _ => le_rfl) (fun _ => le_rfl) _

/-- **Finite-control concrete batch multi-user ElGamal IND-CPA transfer to
`WithinMultiDDHControl`**: tight two-world reduction with zero `users n * challenges n` hybrid loss,
additive fair-coin sampling error `2 * ((users n + challenges n : ℝ≥0) / 2 ^ n)`, and fixed
reduction overheads `(kGlue, sGlue, c, dGlue)` hoisted outside `d` and `ε`. -/
theorem multiUserBatchProbControlWithin_of_multiDDH (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {d : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.multiDDHRealGame (PMF.pure ∘ d) users challenges)
          (F.multiDDHRandomGame (PMF.pure ∘ d) users challenges)
          (WithinMultiDDHControl F.toPrimeOrderGroupFamily) ε →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
          (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
          (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily)
          fun n B =>
            2 * ε n (twoStageWrapperControlProfile kGlue sGlue c dGlue B) +
              2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, htime⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH husers hchallenges
  refine ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun {d ε} hMDDH n B A hA => ?_⟩
  refine (F.advantage_multiUserBatchProbGame_le_multiDDH d users challenges A n).trans ?_
  refine add_le_add ?_ le_rfl
  rw [two_mul]
  exact add_le_add (hMDDH n _ _ (htime n A B false hA)) (hMDDH n _ _ (htime n A B true hA))

/-- **Finite-control concrete batch multi-user ElGamal IND-CPA transfer to `WithinDDHControl`**:
an original `#4088` concrete finite-control transfer built by composing
`multiDDHControlWithin_of_ddh` and `multiUserBatchProbControlWithin_of_multiDDH` (motivated by
[BonehShoup2023], Exercise 11.11, pp. 461–462, and [BellareBoldyrevaMicali2000]). Unlike the
adaptive multi-key oracle game in Exercise 11.11, `multiUserBatchProbGame` is a non-adaptive
two-stage batch game with total `challenges n` cap, `F.isElem`-checked group-element messages,
deterministic group schedule `d : ℕ → F.Desc`, fair-coin `sampleExp` sampling loss, and fixed
reduction overheads `(kGlue, sGlue, c, dGlue, kSamp, sSamp, cSamp, dSamp)` hoisted outside `d` and
`ε`, yielding `2 * ε (...) + F.multiUserBatchConcreteErr (d n) (users n) (challenges n) n`. -/
theorem multiUserBatchProbControlWithin_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∃ kGlue sGlue c dGlue kSamp sSamp cSamp dSamp : ℕ,
      1 ≤ c ∧ 1 ≤ dGlue ∧ 1 ≤ cSamp ∧ 1 ≤ dSamp ∧
      ∀ {d : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.ddhRealGame (PMF.pure ∘ d)) (F.ddhRandomGame (PMF.pure ∘ d))
          (WithinDDHControl F.toPrimeOrderGroupFamily) ε →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
          (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
          (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily)
          fun n B =>
            2 * ε n (samplePrepareControlProfile kSamp sSamp cSamp dSamp
              (twoStageWrapperControlProfile kGlue sGlue c dGlue B)) +
              F.multiUserBatchConcreteErr (d n) (users n) (challenges n) n := by
  obtain ⟨kSamp, sSamp, cSamp, dSamp, hcSamp, hdSamp, hMDDH⟩ :=
    F.toPrimeOrderGroupFamily.multiDDHControlWithin_of_ddh husers hchallenges
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hBM⟩ :=
    F.multiUserBatchProbControlWithin_of_multiDDH husers hchallenges
  refine ⟨kGlue, sGlue, c, dGlue, kSamp, sSamp, cSamp, dSamp, hc, hdGlue, hcSamp, hdSamp,
    fun {d ε} hDDH n B A hA => ?_⟩
  have hbound := hBM (hMDDH hDDH) n B A hA
  dsimp only at hbound
  rw [show (∑' desc, (PMF.pure ∘ d) n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal =
      (F.order (d n) : ℝ≥0)⁻¹ by
    simp [Function.comp_apply, PMF.pure_apply, ENNReal.toNNReal_inv]] at hbound
  dsimp only [multiUserBatchConcreteErr]
  exact hbound.trans_eq (by ring)

end BatchControl

/-! ### Zero-exponent sharpness and refutation witnesses -/

section Refutations

/-- Explicit batch multi-user ElGamal adversary testing whether user `0`'s public key or the first
challenge ciphertext's ephemeral element is the group identity `0`: when either exponent vanishes,
the challenge ciphertext mask vanishes and `(0, g)` reveals the challenge bit. -/
@[expose] def batchZeroExpAdversary (F : PrimeOrderGroupFamily) :
    MultiUserBatchAdversary F where
  choose _ d pks := pure
    ⟨[⟨0, F.encode d 0, F.encode d (F.generator d)⟩],
      encProd encBool (encProd encBits encBits)
        (decide (pks.headD 0 = 0), (F.encode d 0, F.encode d (F.generator d)))⟩
  guess _ st cts := pure <|
    let isZeroPK := decide (undelimit st = encBool true)
    let rest := dropDelimited st
    let encZero := undelimit rest
    let encGen := dropDelimited rest
    let ct := cts.headD []
    (isZeroPK || decide (undelimit ct = encZero)) && decide (dropDelimited ct = encGen)

/-- `batchZeroExpAdversary F` is uniform strict PPT unconditionally for any
`PrimeOrderGroupFamily`. -/
theorem isPPT_batchZeroExpAdversary (F : PrimeOrderGroupFamily) :
    (batchZeroExpAdversary F).IsPPT := by
  constructor
  · let encRaw := encProd encUnary (encProd F.encDesc (encList encBits))
    let toRaw : MultiUserPKInput F → ℕ × F.Desc × List (List Bool) :=
      fun x => (x.secParam, x.groupParameters, x.publicKeys.map (F.encode x.groupParameters))
    have htoRaw : ComputableInPolyTime toRaw (encMultiUserPKInput F) encRaw :=
      ComputableInPolyTime.of_eq fun x => by
        simp only [toRaw, encRaw, encMultiUserPKInput_apply, encProd_apply]
        conv_rhs => rw [encList_eq_encList_bits_map]
        rfl
    let rawChoose : ℕ × F.Desc × List (List Bool) → MultiUserChoiceOut := fun r =>
      let z := F.encode r.2.1 0
      let g := F.encode r.2.1 (F.generator r.2.1)
      let pk0 := r.2.2.headD z
      ⟨[⟨0, z, g⟩], encProd encBool (encProd encBits encBits) (decide (pk0 = z), (z, g))⟩
    have hraw : ComputableInPolyTime rawChoose encRaw encMultiUserChoiceOut := by
      polytime
    have hprog : ComputableInPolyTime (fun x => rawChoose (toRaw x))
        (encMultiUserPKInput F) encMultiUserChoiceOut := hraw.comp htoRaw
    refine hprog.isPPTOn.congr fun x => congrArg PMF.pure ?_
    rcases x with ⟨n, d, pks⟩
    cases pks with
    | nil => simp [rawChoose, toRaw]
    | cons pk₀ _ =>
      simp [rawChoose, toRaw, (F.encode_injective d).eq_iff]
  · have hg : ComputableInPolyTime
        (fun x : MultiUserGuessInput =>
          let isZeroPK := decide (undelimit x.advState = encBool true)
          let rest := dropDelimited x.advState
          let encZero := undelimit rest
          let encGen := dropDelimited rest
          let ct := x.ciphertexts.headD []
          (isZeroPK || decide (undelimit ct = encZero)) && decide (dropDelimited ct = encGen))
        encMultiUserGuessInput encBool := by
      polytime
    exact hg.isPPTOn.congr fun _ => rfl

private theorem prob_multiUserBatchProbGame_zeroExp_false (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ) (n : ℕ) :
    ProbComp.eval
        (F.multiUserBatchProbGame d users challenges
          (batchZeroExpAdversary F.toPrimeOrderGroupFamily) false n) =
      PMF.pure false := by
  simp only [multiUserBatchProbGame, batchZeroExpAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte, undelimit_encProd,
    encBool.injective.eq_iff, decide_eq_true_eq]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ => ?_).trans
    (PMF.bind_const _ _)
  by_cases hval : F.batchQueriesValid (users n) (challenges n) (d n)
      [⟨0, F.encode (d n) 0, F.encode (d n) (F.generator (d n))⟩] = true
  · simp only [hval, ↓reduceIte, List.mapM_cons, List.mapM_nil, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    have hget : ∀ xs : List (F.Carrier (d n)), xs.getD 0 0 = xs.headD 0 := fun xs => by
      cases xs <;> rfl
    rw [hget]
    simp only [F.eval_elGamalEncryptProb_encode, elGamalExplicitCoinPKEWith,
      Protocols.ExplicitCoinPKE.encrypt, add_zero, pmf_norm, Function.comp_def, List.headD_cons]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun k _ => ?_).trans
      (PMF.bind_const _ _)
    refine congrArg PMF.pure (Bool.eq_false_iff.mpr fun h => ?_)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      dropDelimited_encProd, undelimit_encProd_encBits] at h
    have hgen' := F.encode_injective (d n) h.2
    rcases h.1 with h0 | h0
    · rw [h0, smul_zero] at hgen'
      exact F.generator_ne_zero (d n) hgen'.symm
    · have hk0 : (k : ZMod (F.order (d n))) = 0 :=
        (smul_eq_zero_iff_left (F.generator_ne_zero (d n))).mp (F.encode_injective (d n) h0)
      rw [hk0, zero_smul] at hgen'
      exact F.generator_ne_zero (d n) hgen'.symm
  · simp [Bool.eq_false_iff.mpr hval]

private theorem prob_multiUserBatchProbGame_zeroExp_true (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {users challenges : ℕ → ℕ} {n : ℕ}
    (hu : 1 ≤ users n) (hc : 1 ≤ challenges n) :
    ProbComp.eval (F.multiUserBatchProbGame d users challenges
      (batchZeroExpAdversary F.toPrimeOrderGroupFamily) true n) =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun a₀ =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun b₀ =>
          PMF.pure (decide ((a₀ : ZMod (F.order (d n))) = 0 ∨
            (b₀ : ZMod (F.order (d n))) = 0)) := by
  obtain ⟨u, hu'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : users n ≠ 0)
  have hval : F.batchQueriesValid (users n) (challenges n) (d n)
      [⟨0, F.encode (d n) 0, F.encode (d n) (F.generator (d n))⟩] = true := by
    simp [batchQueriesValid, (by omega : 0 < users n), hc, F.isElem_encode]
  simp only [multiUserBatchProbGame, batchZeroExpAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, hval, ↓reduceIte, List.mapM_cons, List.mapM_nil,
    undelimit_encProd, encBool.injective.eq_iff, decide_eq_true_eq]
  rw [hu', ProbComp.eval_replicate_iid, PMF.bind_map]
  simp only [Function.comp_def, List.ofFn_succ, F.eval_elGamalEncryptProb_encode,
    elGamalExplicitCoinPKEWith, Protocols.ExplicitCoinPKE.encrypt, pmf_norm,
    dropDelimited_encProd, undelimit_encProd_encBits]
  have hmarg :
      ((PMF.iid (ProbComp.eval (F.sampleExp n (d n))) (u + 1)).bind fun f =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun b₀ =>
          PMF.pure (decide ((f 0 : ZMod (F.order (d n))) = 0 ∨
            (b₀ : ZMod (F.order (d n))) = 0))) =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun a₀ =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun b₀ =>
          PMF.pure (decide ((a₀ : ZMod (F.order (d n))) = 0 ∨
            (b₀ : ZMod (F.order (d n))) = 0)) := by
    have h := (PMF.bind_map (PMF.iid (ProbComp.eval (F.sampleExp n (d n))) (u + 1))
      (fun v : Fin (u + 1) → ℕ => v 0) fun a₀ =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun b₀ =>
          PMF.pure (decide ((a₀ : ZMod (F.order (d n))) = 0 ∨
            (b₀ : ZMod (F.order (d n))) = 0))).symm
    rwa [Probability.PMF.iid_map_eval] at h
  refine (PMF.bind_congr_on_support _ _ _ fun f _ => ?_).trans hmarg
  rw [bind_pure_comp, show ((Nat.cast : ℕ → ZMod (F.order (d n))) <$>
      (f 0 :: List.ofFn fun i : Fin u => f i.succ)) =
      (f 0 : ZMod (F.order (d n))) :: ((List.ofFn fun i : Fin u => f i.succ).map Nat.cast)
      from rfl]
  simp only [List.map_cons, List.headD_cons, List.getD_cons_zero]
  refine PMF.bind_congr_on_support _ _ _ fun b₀ _ => congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  by_cases ha : (f 0 : ZMod (F.order (d n))) = 0
  · simp [ha]
  · by_cases hb : (b₀ : ZMod (F.order (d n))) = 0
    · simp [hb]
    · simp only [ha, hb, smul_eq_zero_iff_left (F.generator_ne_zero (d n)),
        undelimit_encProd_encBits, false_or, iff_false, not_and]
      exact fun h0 _ =>
        hb ((smul_eq_zero_iff_left (F.generator_ne_zero (d n))).mp (F.encode_injective (d n) h0))

/-- In executable `multiUserBatchProbGame` for any schedule `d` with `1 ≤ users n` and
`1 ≤ challenges n`, `batchZeroExpAdversary F.toPrimeOrderGroupFamily` achieves distinguishing
advantage at least `(F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n` (truncated `ℝ≥0` subtraction, strictly
positive when `2 * F.order (d n) < 2 ^ n` and independent of `users n` and `challenges n`). -/
theorem inv_order_sub_le_advantage_multiUserBatchProbGame_zeroExp
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {users challenges : ℕ → ℕ}
    {n : ℕ} (hu : 1 ≤ users n) (hc : 1 ≤ challenges n) :
    (F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n ≤
      Game.advantage
        (ProbComp.eval
          (F.multiUserBatchProbGame d users challenges
            (batchZeroExpAdversary F.toPrimeOrderGroupFamily) false n))
        (ProbComp.eval
          (F.multiUserBatchProbGame d users challenges
            (batchZeroExpAdversary F.toPrimeOrderGroupFamily) true n)) := by
  rw [F.prob_multiUserBatchProbGame_zeroExp_false d users challenges n, Game.advantage_comm,
    Game.advantage_pure_false]
  let idealTrue : Game := (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β => PMF.pure (decide (α = 0 ∨ β = 0))
  have hid_ge : (F.order (d n) : ℝ≥0)⁻¹ ≤ Game.succProbability idealTrue := by
    rw [Game.succProbability]; dsimp only [idealTrue]
    rw [Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal, ZMod.card,
      inv_eq_one_div, ← mul_div_mul_left 1 _ (Nat.cast_ne_zero.mpr (F.prime_order (d n)).ne_zero),
      mul_one, ← sq]
    exact div_le_div_of_nonneg_right (le_tsub_of_add_le_left
      ((add_le_add_left (by exact_mod_cast (F.prime_order (d n)).one_lt.le :
        (1 : ℝ≥0) ≤ F.order (d n)) _).trans_eq (two_mul _).symm)) (sq_nonneg _)
  have hclose : Game.advantage (ProbComp.eval (F.multiUserBatchProbGame d users challenges
      (batchZeroExpAdversary F.toPrimeOrderGroupFamily) true n)) idealTrue ≤ 2 / 2 ^ n := by
    rw [F.prob_multiUserBatchProbGame_zeroExp_true d hu hc]
    exact F.advantage_bind_sampleExp_pair_le n (d n) fun α β => PMF.pure (decide (α = 0 ∨ β = 0))
  refine tsub_le_iff_right.mpr (hid_ge.trans ?_)
  rw [← Game.advantage_pure_false, ← Game.advantage_pure_false, add_comm _ (2 / 2 ^ n)]
  game_trans using [(Game.advantage_comm _ _).trans_le hclose, le_rfl]

/-- Hoisted finite-control `WithinMultiUserBatchControl` refutation for executable
`multiUserBatchProbGame`: there exists one polynomially bounded `StageControlProfile` `B` covering
`batchZeroExpAdversary F.toPrimeOrderGroupFamily` at every security parameter `m`, refuting any
`Game.IndistinguishableWithin` bound strictly below `(F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n`
(truncated `ℝ≥0` subtraction, strictly positive when `2 * F.order (d n) < 2 ^ n`) whenever
`1 ≤ users n` and `1 ≤ challenges n`. -/
theorem not_multiUserBatchProbControlWithin_zeroExp (F : DecodablePrimeOrderGroupFamily) :
    ∃ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      (∀ m, WithinMultiUserBatchControl F.toPrimeOrderGroupFamily m B
        (batchZeroExpAdversary F.toPrimeOrderGroupFamily)) ∧
      ∀ (d : ℕ → F.Desc) {users challenges : ℕ → ℕ} {ε : ℕ → StageControlProfile → ℝ≥0}
        (n : ℕ), 1 ≤ users n → 1 ≤ challenges n →
        ε n B < (F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n →
        ¬ Game.IndistinguishableWithin
            (fun A k => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false k))
            (fun A k => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true k))
            (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily) ε := by
  have hppt := isPPT_batchZeroExpAdversary F.toPrimeOrderGroupFamily
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hppt.1
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hppt.2
  exact ⟨⟨B₁, B₂⟩, hB₁, hB₂, fun m => ⟨hw₁ m, hw₂ m⟩, fun d users challenges ε n hu hc hlt =>
    Game.IndistinguishableWithin.not_of_lt n ⟨B₁, B₂⟩
      (batchZeroExpAdversary F.toPrimeOrderGroupFamily) ⟨hw₁ n, hw₂ n⟩
      (hlt.trans_le (F.inv_order_sub_le_advantage_multiUserBatchProbGame_zeroExp d hu hc))⟩

/-- Group schedules whose order and non-zero user/challenge counts are frequently bounded
(`∃ᶠ n in Filter.atTop, F.order (d n) ≤ M ∧ 1 ≤ users n ∧ 1 ≤ challenges n`) cannot satisfy
batch multi-user ElGamal IND-CPA. -/
theorem not_indcpa_multiUserBatchProb_of_order_le (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop,
      F.order (d n) ≤ M ∧ 1 ≤ users n ∧ 1 ≤ challenges n) :
    ¬ ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
        Negligible fun n =>
          Game.advantage
            (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
            (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) := by
  intro hind
  obtain ⟨n₀, hn₀⟩ := hfreq.exists
  have hMpos : 0 < M := lt_of_lt_of_le (F.prime_order (d n₀)).pos hn₀.1
  have hneg := hind (batchZeroExpAdversary F.toPrimeOrderGroupFamily)
    (isPPT_batchZeroExpAdversary F.toPrimeOrderGroupFamily)
  have hpow : Negligible fun n : ℕ => (2 : ℝ≥0) / 2 ^ n := by negligible
  refine not_negligible_of_frequently_ge (inv_ne_zero (Nat.cast_ne_zero.mpr hMpos.ne'))
    (hfreq.mono fun n hn => ?_) (hneg.add hpow)
  have hord : (M : ℝ≥0)⁻¹ ≤ (F.order (d n) : ℝ≥0)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (F.prime_order (d n)).pos) (by exact_mod_cast hn.1)
  have hlower := F.inv_order_sub_le_advantage_multiUserBatchProbGame_zeroExp d hn.2.1 hn.2.2
  exact hord.trans (le_tsub_add.trans (add_le_add hlower le_rfl))

end Refutations

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
