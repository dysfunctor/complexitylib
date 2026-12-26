/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.ControlConcrete
public import CslibFrontier.Crypto.Computational.Pairing.SOK
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Finite-control concrete security and refutations for passive single-session SOK

Formalizes an **unregistered single-session, identity-free, zero-corruption passive `KeyExchange`
step** after the single-session reduction of `CslibFrontier/Crypto/Computational/Pairing/SOK.lean`
([BonehShoup2023], Chapter 15 Exercises, Exercise 15.20, printed p. 679 / PDF p. 695; **not** the
cited adaptive multi-party ID-NIKE endpoint, using nonzero target-group ideal key `sokIdealKey` and
arbitrary `setup`), lifting it to concrete finite-control `ControlProfile` resource bounds
(`WithinSOKEavControl`, transferred to/from `WithinDBDHControl`), asymptotic
`EavSecureForTarget` recovery, and unconditional non-vacuity refutations (`#4088`, `#5285`).

Full multi-party ID-NIKE adversaries with `Extract` / `Reveal` queries and random-oracle identity
hashing remain open in `#5739` and `#4894`. `[SakaiOhgishiKasahara2000]` is cited for scheme
attribution only without locally verified SCIS 2000 locators.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.WithinSOKEavControl` (original): finite-control concrete
  admissibility predicate for passive SOK eavesdroppers over `KeyExchange.encEavInput`.
* `Cslib.Crypto.PairingGroupFamily.dbdhToSOKEav` (original): inverse view map sending a Decision
  BDH distinguisher to a passive SOK eavesdropper.
* `Cslib.Crypto.PairingGroupFamily.sokGeneratorTester` (original): uniform strict-PPT eavesdropper
  checking whether `masterPubZero = P.G₀.generator d` and `key = P.pair d aliceShare bobShare`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.isPPT_dbdhToSOKEav`,
  `Cslib.Crypto.PairingGroupFamily.isPPT_sokGeneratorTester`,
  `Cslib.Crypto.PairingGroupFamily.exists_withinDBDHControl_sokEavToDBDH`,
  `Cslib.Crypto.PairingGroupFamily.exists_withinSOKEavControl_dbdhToSOKEav` (original): PPT
  preservation for `dbdhToSOKEav`, PPT certification for `sokGeneratorTester`, and uniform
  `prepareControlProfile` resource lifts between `WithinSOKEavControl` and `WithinDBDHControl`.
* `Cslib.Crypto.PairingGroupFamily.sokKeyExchangeProb_controlWithin_of_dbdh` (original):
  self-contained finite-control passive SOK bound under `WithinDBDHControl` with
  `+ 14 * εDBDH n B₀ + 6 / 2 ^ n` overhead (independent of `setup` and `εDBDH`).
* `Cslib.Crypto.PairingGroupFamily.eavSecure_of_withinSOKEavControl` (original): asymptotic
  recovery of `KeyExchange.EavSecureForTarget` from `WithinSOKEavControl` for any `protocol`
  and `idealKey`.
* `Cslib.Crypto.PairingGroupFamily.dbdh_controlWithin_of_sokKeyExchangeProb` (original): converse
  finite-control `WithinDBDHControl` transfer from `WithinSOKEavControl` SOK security over
  odd-prime setups with `+ 14 * εSOK n B₀ + 34 / 2 ^ n` overhead (independent of `setup`, `εSOK`).
* `Cslib.Crypto.PairingGroupFamily.exists_withinSOKEavControl_sokGeneratorTester`,
  `Cslib.Crypto.PairingGroupFamily.expected_inv_order_le_sokKeyExchange_advantage`,
  `Cslib.Crypto.PairingGroupFamily.expected_inv_order_le_sokKeyExchangeProb_advantage`,
  `Cslib.Crypto.PairingGroupFamily.not_sokKeyExchangeProb_controlWithin_lt`,
  `Cslib.Crypto.PairingGroupFamily.not_sokKeyExchangeProb_eavSecure_const` (original): concrete
  expected-inverse-order lower bounds over odd-prime setups (`2 < P.G₀.order d`), finite-control
  refutation below that threshold, and unconditional fixed odd-prime group `EavSecureForTarget`
  refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.6.3.2 (Attack Game 15.8 & Definition 15.12,
  pp. 649–650) and Chapter 15 Exercises (Exercise 15.20, printed p. 679 / PDF p. 695).
* [R. Sakai, K. Ohgishi, M. Kasahara, *Cryptosystems Based on Pairing*,
  SCIS 2000][SakaiOhgishiKasahara2000].
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open KeyExchange Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (P : PairingGroupFamily)

/-! ### Section 1: Finite-control `WithinSOKEavControl` and two-way DBDH transfers -/

/-- Finite-control concrete admissibility predicate for passive SOK eavesdroppers over
`KeyExchange.encEavInput P.encSOKTranscript P.encSOKKey` (original). -/
abbrev WithinSOKEavControl (n : ℕ) (B : ControlProfile)
    (adversary : KeyExchange.Eavesdropper P.SOKTranscript P.SOKKey) : Prop :=
  WithinControlProfile (encEavInput P.encSOKTranscript P.encSOKKey) encBool n B fun input =>
    adversary input.1 input.2

/-- Inverse view map turning a Decision BDH distinguisher into a passive SOK eavesdropper by
unpacking `SOKTranscript` and `SOKKey` (original). -/
@[expose] def dbdhToSOKEav (distinguisher : P.DBDHDistinguisher) :
    Eavesdropper P.SOKTranscript P.SOKKey :=
  fun n view =>
    distinguisher n view.transcript.groupParameters view.transcript.masterPubZero
      view.transcript.masterPubOne view.transcript.aliceShare view.transcript.bobShare view.key

private def dbdhInputToSOKInput (x : P.DBDHInput) :
    ℕ × View P.SOKTranscript P.SOKKey :=
  (x.secParam,
    ⟨⟨x.groupParameters, x.leftZero, x.leftOne, x.rightZero, x.thirdOne⟩, x.candidateTarget⟩)

private def sokInputToDBDHInput (input : ℕ × View P.SOKTranscript P.SOKKey) :
    P.DBDHInput :=
  ⟨input.1, input.2.transcript.groupParameters, input.2.transcript.masterPubZero,
    input.2.transcript.masterPubOne, input.2.transcript.aliceShare,
    input.2.transcript.bobShare, input.2.key⟩

private theorem computableInPolyTime_dbdhInputToSOKInput :
    ComputableInPolyTime P.dbdhInputToSOKInput
      P.encDBDHInput (encEavInput P.encSOKTranscript P.encSOKKey) := by
  have hkey : ComputableInPolyTime
      (fun x : P.DBDHInput => P.encSOKKey
        ⟨x.groupParameters, x.leftZero, x.leftOne, x.rightZero, x.thirdOne⟩
        x.candidateTarget)
      P.encDBDHInput encBits :=
    P.computableInPolyTime_encSOKKey (by polytime)
  polytime [dbdhInputToSOKInput]

private theorem computableInPolyTime_sokInput_key :
    ComputableInPolyTime
      (fun input : ℕ × View P.SOKTranscript P.SOKKey =>
        P.GT.encode input.2.transcript.groupParameters input.2.key)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
  change ComputableInPolyTime
    (fun input : ℕ × View P.SOKTranscript P.SOKKey =>
      P.encSOKKey input.2.transcript input.2.key) _ _
  fun_prop

private theorem computableInPolyTime_sokInputToDBDHInput :
    ComputableInPolyTime P.sokInputToDBDHInput
      (encEavInput P.encSOKTranscript P.encSOKKey) P.encDBDHInput := by
  have _ := P.computableInPolyTime_sokInput_key
  polytime [sokInputToDBDHInput]

/-- `dbdhToSOKEav` preserves uniform strict PPT (original). -/
theorem isPPT_dbdhToSOKEav {distinguisher : P.DBDHDistinguisher}
    (hD : distinguisher.IsPPT) :
    (P.dbdhToSOKEav distinguisher).IsPPT P.encSOKTranscript P.encSOKKey :=
  IsPPTOn.preprocess hD P.computableInPolyTime_sokInputToDBDHInput

/-- Fixed `prepareControlProfile` resource lift from `WithinSOKEavControl` to
`WithinDBDHControl` for `P.sokEavToDBDH`: reduction overheads `(kGlue, sGlue, c, d)` are
independent of both the eavesdropper and the security parameter `n` (original). -/
theorem exists_withinDBDHControl_sokEavToDBDH :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Eavesdropper P.SOKTranscript P.SOKKey),
        P.WithinSOKEavControl n B adversary →
        P.WithinDBDHControl n (prepareControlProfile kGlue sGlue c d B)
          (P.sokEavToDBDH adversary) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprep⟩ :=
    exists_withinControlProfile_prepare P.computableInPolyTime_dbdhInputToSOKInput
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hadv => ?_⟩
  exact hprep n B (fun input => adversary input.1 input.2) hadv

/-- Fixed `prepareControlProfile` resource lift from `WithinDBDHControl` to
`WithinSOKEavControl` for `P.dbdhToSOKEav` (original). -/
theorem exists_withinSOKEavControl_dbdhToSOKEav :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : P.DBDHDistinguisher),
        P.WithinDBDHControl n B distinguisher →
        P.WithinSOKEavControl n (prepareControlProfile kGlue sGlue c d B)
          (P.dbdhToSOKEav distinguisher) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprep⟩ :=
    exists_withinControlProfile_prepare P.computableInPolyTime_sokInputToDBDHInput
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B distinguisher hdist => ?_⟩
  exact hprep n B _ hdist

/-- **Self-contained concrete finite-control passive SOK transfer under `WithinDBDHControl`**
(original; unregistered single-session, identity-free passive step after [BonehShoup2023],
Exercise 15.20, not the cited adaptive ID-NIKE endpoint, tracking `#5739` and `#4894`):
for fixed overheads `(kGlue, sGlue, c, d)` and a fixed polynomially bounded `ControlProfile` `B₀`
(witnessed in the proof via `dbdhIdentityTest`) independent of `setup` and `εDBDH`, any
`WithinDBDHControl` bound `εDBDH` yields the `WithinSOKEavControl` bound
`εDBDH n (prepareControlProfile kGlue sGlue c d B) + 14 * εDBDH n B₀ + 6 / 2 ^ n` for
`P.sokKeyExchangeProb setup`. -/
theorem sokKeyExchangeProb_controlWithin_of_dbdh :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ {setup : ℕ → PMF P.G₀.Desc} {εDBDH : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
          (WithinDBDHControl P) εDBDH →
        Game.IndistinguishableWithin
          (P.sokKeyExchangeProb setup).realGame
          ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
          (WithinSOKEavControl P)
          (fun n B => εDBDH n (prepareControlProfile kGlue sGlue c d B) +
            14 * εDBDH n B₀ + 6 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := P.exists_withinDBDHControl_sokEavToDBDH
  obtain ⟨B₀, hB₀, hB₀w⟩ := exists_withinControlProfile_of_isPPTOn P.isPPT_dbdhIdentityTest
  refine ⟨kGlue, sGlue, c, d, hc, hd, B₀, hB₀, fun {setup εDBDH} hDBDH n B adversary hadv => ?_⟩
  have hinv : (∑' d', setup n d' * (P.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal ≤ 2 * εDBDH n B₀ :=
    (P.expected_inv_order_le_two_mul_advantage_dbdh setup n).trans
      (mul_le_mul_of_nonneg_left (hDBDH n B₀ P.dbdhIdentityTest (hB₀w n)) zero_le)
  have h1 := (P.advantage_eavGame_sokKeyExchangeProb_le setup adversary n).trans
    (add_le_add (add_le_add (hDBDH n _ _ (hctrl n B adversary hadv)) le_rfl)
      (mul_le_mul_of_nonneg_left hinv zero_le))
  exact h1.trans_eq (by ring)

/-- **Asymptotic recovery of passive `KeyExchange.EavSecureForTarget`** for an arbitrary protocol
`protocol` and ideal key `idealKey` from any `WithinSOKEavControl` bound negligible on
polynomially bounded step profiles (original). -/
theorem eavSecure_of_withinSOKEavControl {P : PairingGroupFamily}
    {protocol : KeyExchange P.SOKTranscript P.SOKKey}
    {idealKey : ℕ → (tr : P.SOKTranscript) → PMF (P.SOKKey tr)}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      protocol.realGame (protocol.idealGame idealKey) (WithinSOKEavControl P) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    protocol.EavSecureForTarget P.encSOKTranscript P.encSOKKey idealKey := by
  intro adversary hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hsec n B adversary (hw n)

/-! ### Section 2: Concrete expected-order lower bound and non-vacuity refutations -/

/-- Uniform strict-PPT eavesdropper testing whether `masterPubZero = P.G₀.generator d` and
`key = P.pair d aliceShare bobShare` (original). -/
@[expose] def sokGeneratorTester : Eavesdropper P.SOKTranscript P.SOKKey :=
  fun _ view =>
    let d := view.transcript.groupParameters
    pure (decide (view.transcript.masterPubZero = P.G₀.generator d) &&
      decide (view.key = P.pair d view.transcript.aliceShare view.transcript.bobShare))

open scoped KeyExchange PairingGroupFamily PrimeOrderGroupFamily in
/-- `sokGeneratorTester` runs in uniform strict PPT (original). -/
theorem isPPT_sokGeneratorTester :
    P.sokGeneratorTester.IsPPT P.encSOKTranscript P.encSOKKey := by
  have henc : IsPPTOn (encEavInput P.encSOKTranscript P.encSOKKey) encBool fun input =>
      let d := input.2.transcript.groupParameters
      pure (decide (P.G₀.encode d input.2.transcript.masterPubZero =
          P.G₀.encode d (P.G₀.generator d)) &&
        decide (P.GT.encode d input.2.key =
          P.pairEncoded (d, P.G₀.encode d input.2.transcript.aliceShare,
            P.G₁.encode d input.2.transcript.bobShare))) := by
    have _ := P.computableInPolyTime_sokInput_key
    realize_ppt
  refine henc.congr fun input => ?_
  simp only [sokGeneratorTester, ProbComp.eval_pure, P.pairEncoded_encode,
    (P.G₀.encode_injective _).eq_iff, (P.GT.encode_injective _).eq_iff]

/-- Finite-control admissibility witness for `sokGeneratorTester` across all `n` (original). -/
theorem exists_withinSOKEavControl_sokGeneratorTester :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, P.WithinSOKEavControl n B P.sokGeneratorTester :=
  exists_withinControlProfile_of_isPPTOn P.isPPT_sokGeneratorTester

private theorem decide_smul_generator_eq_generator (d : P.G₀.Desc) (α : ZMod (P.G₀.order d)) :
    decide (α • P.G₀.generator d = P.G₀.generator d) = decide (α = 1) :=
  decide_eq_decide.mpr (by
    simpa only [one_smul] using (P.G₀.smul_generator_injective d).eq_iff (a := α) (b := 1))

private theorem sokGeneratorTester_real_cond (d : P.G₀.Desc) (α β γ : ZMod (P.G₀.order d)) :
    (decide (α • P.G₀.generator d = P.G₀.generator d) &&
      decide (P.pair d (α • (β • P.G₀.generator d)) (γ • P.G₁.generator d) =
        P.pair d (β • P.G₀.generator d) (γ • P.G₁.generator d))) =
      decide (α = 1) := by
  rw [P.decide_smul_generator_eq_generator]
  by_cases h1 : α = 1
  · simp [h1]
  · simp [h1]

private theorem sokGeneratorTester_ideal_inner_eq (d : P.G₀.Desc) (a : Bool)
    (u : (ZMod (P.G₀.order d))ˣ) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind
        (fun δ => PMF.pure (a && decide ((δ : ZMod (P.G₀.order d)) = (u : ZMod (P.G₀.order d))))) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind
        (fun δ => PMF.pure (a && decide (δ = 1))) := by
  relabel_uniform ← (Equiv.mulRight u) with δ
  refine congrArg (fun b => PMF.pure (a && b)) (decide_eq_decide.mpr ?_)
  exact ⟨fun h => mul_right_cancel ((Units.ext h).trans (one_mul u).symm),
    fun h => congrArg Units.val (h ▸ one_mul u)⟩

private theorem sokGeneratorTester_real_apply_true (d : P.G₀.Desc) (n : ℕ) :
    Game.withSetup (KeyExchange.realView (P.sokExecution d)) (P.sokGeneratorTester n) true =
      ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hprime := P.G₀.prime_order d
  have hsimp : Game.withSetup (KeyExchange.realView (P.sokExecution d)) (P.sokGeneratorTester n) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α => PMF.pure (decide (α = 1)) := by
    simp only [Game.withSetup, KeyExchange.realView, sokExecution, sokGeneratorTester, pmf_norm,
      sokGeneratorTester_real_cond, PMF.bind_const, Units.val_eq_one]
  rw [hsimp, Probability.PMF.bind_pure_decide_eq_apply_true',
    PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient, Nat.totient_prime hprime]

private theorem sokGeneratorTester_ideal_view_eq (d : P.G₀.Desc) (n : ℕ) :
    Game.withSetup (KeyExchange.idealView P.sokIdealKey (P.sokExecution d))
        (P.sokGeneratorTester n) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun δ =>
          PMF.pure (decide ((α : ZMod (P.G₀.order d)) = 1) && decide (δ = 1)) := by
  simp only [Game.withSetup, KeyExchange.idealView, sokExecution, sokIdealKey, sokGeneratorTester,
    pmf_norm, P.pair_smul_generator_smul_generator, P.decide_smul_generator_eq_generator,
    (P.GT.toFamily.smul_generator_injective d).eq_iff]
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    (PMF.bind_congr_on_support _ _ _ fun β _ =>
      (PMF.bind_congr_on_support _ _ _ fun γ _ =>
        P.sokGeneratorTester_ideal_inner_eq d (decide ((α : ZMod (P.G₀.order d)) = 1))
          (β * γ)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)

private theorem sokGeneratorTester_ideal_apply_true (d : P.G₀.Desc) (n : ℕ) :
    Game.withSetup (KeyExchange.idealView P.sokIdealKey (P.sokExecution d))
        (P.sokGeneratorTester n) true =
      ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hprime := P.G₀.prime_order d
  rw [P.sokGeneratorTester_ideal_view_eq]
  simp only [Units.val_eq_one,
    Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true,
    PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient, Nat.totient_prime hprime]

/-- **Concrete expected inverse group-order lower bound on `sokKeyExchange`** (original): over any
setup distribution `setup` supported on odd-prime groups (`2 < P.G₀.order d`),
`(∑' d, setup n d * (P.G₀.order d)⁻¹).toNNReal` is bounded by twice `sokGeneratorTester`'s
distinguishing advantage against `P.sokKeyExchange setup`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem expected_inv_order_le_sokKeyExchange_advantage (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (hodd : ∀ d ∈ (setup n).support, 2 < P.G₀.order d) :
    (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage
          ((P.sokKeyExchange setup).realGame P.sokGeneratorTester n)
          ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) P.sokGeneratorTester n) := by
  simp only [KeyExchange.realGame, KeyExchange.idealGame, sokKeyExchange,
    KeyExchange.withSetup_realView_bind, KeyExchange.withSetup_idealView_bind]
  refine P.G₀.expected_inv_order_le_mul_advantage_bind (setup n) _ _ 2 fun d hd => ?_
  rw [P.sokGeneratorTester_real_apply_true d n, P.sokGeneratorTester_ideal_apply_true d n,
    ENNReal.coe_ofNat, ← mul_assoc]
  have hq3 : 2 < P.G₀.order d := hodd d hd
  have h2inv : (2 : ℝ≥0∞) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ P.G₀.order d - 1))
      zero_le).trans (ENNReal.mul_inv_le_one _)
  have hqinv : (P.G₀.order d : ℝ≥0∞)⁻¹ ≤ ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.sub_le (P.G₀.order d) 1)
  exact (add_le_add
    ((mul_le_mul_of_nonneg_right h2inv zero_le).trans_eq (one_mul _)) hqinv).trans_eq
    (two_mul _).symm

private theorem sokGeneratorTester_real_close (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    Game.advantage ((P.sokKeyExchangeProb setup).realGame P.sokGeneratorTester n)
      ((P.sokKeyExchange setup).realGame P.sokGeneratorTester n) ≤ 1 / 2 ^ n := by
  have hprob : (P.sokKeyExchangeProb setup).realGame P.sokGeneratorTester n =
      (setup n).bind fun d => (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun a =>
        PMF.pure (decide ((a : ZMod (P.G₀.order d)) = 1)) := by
    simp only [KeyExchange.realGame, Game.withSetup, sokKeyExchangeProb, KeyExchange.realView,
      sokExecutionProb, sokGeneratorTester, pmf_norm, sokGeneratorTester_real_cond, PMF.bind_const]
  have hideal : (P.sokKeyExchange setup).realGame P.sokGeneratorTester n =
      (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
        PMF.pure (decide ((α : ZMod (P.G₀.order d)) = 1)) := by
    simp only [KeyExchange.realGame, Game.withSetup, sokKeyExchange, KeyExchange.realView,
      sokExecution, sokGeneratorTester, pmf_norm, sokGeneratorTester_real_cond, PMF.bind_const]
  rw [hprob, hideal]
  exact Game.advantage_bind_le (setup n) _ _ fun d =>
    P.G₀.advantage_bind_sampleNonzeroExp_units_le n d fun α => PMF.pure (decide (α = 1))

private theorem sokGeneratorTester_ideal_close (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    Game.advantage
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) P.sokGeneratorTester n)
      ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) P.sokGeneratorTester n) ≤
      1 / 2 ^ n := by
  have hprob : (P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
      P.sokGeneratorTester n =
      (setup n).bind fun d => (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun a =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun δ =>
          PMF.pure (decide ((a : ZMod (P.G₀.order d)) = 1) && decide (δ = 1)) := by
    simp only [KeyExchange.idealGame, Game.withSetup, sokKeyExchangeProb, KeyExchange.idealView,
      sokExecutionProb, sokIdealKey, sokGeneratorTester, pmf_norm,
      P.pair_smul_generator_smul_generator, P.decide_smul_generator_eq_generator,
      (P.GT.toFamily.smul_generator_injective _).eq_iff]
    refine PMF.bind_congr_on_support _ _ _ fun d _ => ?_
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    refine PMF.bind_congr_on_support _ _ _ fun a _ =>
      (PMF.bind_congr_on_support _ _ _ fun b hb =>
        (PMF.bind_congr_on_support _ _ _ fun c hc =>
          P.sokGeneratorTester_ideal_inner_eq d (decide ((a : ZMod (P.G₀.order d)) = 1))
            (Units.mk0 _ (mul_ne_zero (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hb)
              (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hc)))).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  have hideal : (P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey)
      P.sokGeneratorTester n =
      (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun δ =>
          PMF.pure (decide ((α : ZMod (P.G₀.order d)) = 1) && decide (δ = 1)) := by
    simp only [KeyExchange.idealGame, sokKeyExchange, KeyExchange.withSetup_idealView_bind,
      P.sokGeneratorTester_ideal_view_eq]
  rw [hprob, hideal]
  exact Game.advantage_bind_le (setup n) _ _ fun d =>
    P.G₀.advantage_bind_sampleNonzeroExp_units_le n d fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun δ =>
        PMF.pure (decide (α = 1) && decide (δ = 1))

/-- **Concrete expected inverse group-order lower bound** (original): over any setup distribution
`setup` supported on odd-prime groups (`2 < P.G₀.order d`),
`(∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal` is bounded by twice `sokGeneratorTester`'s
distinguishing advantage against `P.sokKeyExchangeProb setup` plus `4 / 2 ^ n`. -/
theorem expected_inv_order_le_sokKeyExchangeProb_advantage (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (hodd : ∀ d ∈ (setup n).support, 2 < P.G₀.order d) :
    (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage
          ((P.sokKeyExchangeProb setup).realGame P.sokGeneratorTester n)
          ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
            P.sokGeneratorTester n) +
        4 / 2 ^ n := by
  have hideal := P.expected_inv_order_le_sokKeyExchange_advantage setup n hodd
  have hadv : Game.advantage ((P.sokKeyExchange setup).realGame P.sokGeneratorTester n)
        ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) P.sokGeneratorTester n) ≤
      Game.advantage ((P.sokKeyExchangeProb setup).realGame P.sokGeneratorTester n)
        ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
          P.sokGeneratorTester n) + 2 / 2 ^ n := by
    game_trans using
      [Game.advantage_comm _ _ ▸ P.sokGeneratorTester_real_close setup n, le_rfl,
        P.sokGeneratorTester_ideal_close setup n]
  exact hideal.trans ((mul_le_mul_of_nonneg_left hadv zero_le_two).trans (by ring_nf; rfl))

/-- **Converse concrete finite-control transfer** (original): for fixed overheads
`(kGlue, sGlue, c, d)` and a fixed polynomially bounded `ControlProfile` `B₀` (witnessed in the
proof via `sokGeneratorTester`) independent of `setup` and `εSOK`, any `WithinSOKEavControl`
eavesdropper bound `εSOK` for `P.sokKeyExchangeProb setup` over odd-prime setups
(`2 < P.G₀.order d`) implies the `WithinDBDHControl` bound
`εSOK n (prepareControlProfile kGlue sGlue c d B) + 14 * εSOK n B₀ + 34 / 2 ^ n`. -/
theorem dbdh_controlWithin_of_sokKeyExchangeProb :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ {setup : ℕ → PMF P.G₀.Desc} {εSOK : ℕ → ControlProfile → ℝ≥0},
        (∀ n, ∀ d' ∈ (setup n).support, 2 < P.G₀.order d') →
        Game.IndistinguishableWithin
          (P.sokKeyExchangeProb setup).realGame
          ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
          (WithinSOKEavControl P) εSOK →
        Game.IndistinguishableWithin
          (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
          (WithinDBDHControl P)
          (fun n B => εSOK n (prepareControlProfile kGlue sGlue c d B) +
            14 * εSOK n B₀ + 34 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := P.exists_withinSOKEavControl_dbdhToSOKEav
  obtain ⟨B₀, hB₀, hB₀w⟩ := P.exists_withinSOKEavControl_sokGeneratorTester
  refine ⟨kGlue, sGlue, c, d, hc, hd, B₀, hB₀,
    fun {setup εSOK} hodd hSOK n B distinguisher hdist => ?_⟩
  have hrealP : Game.advantage ((P.sokKeyExchange setup).realGame (P.dbdhToSOKEav distinguisher) n)
      ((P.sokKeyExchangeProb setup).realGame (P.dbdhToSOKEav distinguisher) n) ≤ 3 / 2 ^ n := by
    rw [Game.advantage_comm]
    simpa only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView, pmf_norm] using
      P.advantage_bind_sokKeyExchangeProb_le setup n (fun outcome =>
        ProbComp.eval (P.dbdhToSOKEav distinguisher n ⟨outcome.transcript, outcome.aliceKey⟩))
  have hidealP : Game.advantage
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
        (P.dbdhToSOKEav distinguisher) n)
      ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey)
        (P.dbdhToSOKEav distinguisher) n) ≤ 3 / 2 ^ n := by
    simpa only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView, pmf_norm] using
      P.advantage_bind_sokKeyExchangeProb_le setup n (fun outcome =>
        (P.sokIdealKey outcome.transcript).bind fun key =>
          ProbComp.eval (P.dbdhToSOKEav distinguisher n ⟨outcome.transcript, key⟩))
  have hinv : (∑' d', setup n d' * (P.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * εSOK n B₀ + 4 / 2 ^ n :=
    (P.expected_inv_order_le_sokKeyExchangeProb_advantage setup n (hodd n)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hSOK n B₀ P.sokGeneratorTester (hB₀w n)) zero_le)
        le_rfl)
  have hcomb : Game.advantage (P.dbdhRealGame setup distinguisher n)
      (P.dbdhRandomGame setup distinguisher n) ≤
      εSOK n (prepareControlProfile kGlue sGlue c d B) +
        7 * (∑' d', setup n d' * (P.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal + 6 / 2 ^ n := by
    have hdbdhR : Game.advantage (P.dbdhRealGame setup distinguisher n)
        ((P.sokKeyExchange setup).realGame (P.dbdhToSOKEav distinguisher) n) ≤
        3 * (∑' d', setup n d' * (P.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal :=
      Game.advantage_comm _ _ ▸
        P.advantage_realGame_sokKeyExchange_dbdh_le setup (P.dbdhToSOKEav distinguisher) n
    have hdbdhI : Game.advantage
        ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey)
          (P.dbdhToSOKEav distinguisher) n)
        (P.dbdhRandomGame setup distinguisher n) ≤
        4 * (∑' d', setup n d' * (P.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal :=
      P.advantage_idealGame_sokKeyExchange_dbdh_le setup (P.dbdhToSOKEav distinguisher) n
    game_trans using [hdbdhR, hrealP, hSOK n _ _ (hctrl n B distinguisher hdist), hidealP, hdbdhI]
  exact (hcomb.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv zero_le))
    le_rfl)).trans_eq (by ring)

/-- **Concrete finite-control refutation** (original): at any `(n₀, B₀)` where `sokGeneratorTester`
is `WithinSOKEavControl`-admissible and every group in `(setup n₀).support` has odd prime order
(`2 < P.G₀.order d`), no `Game.IndistinguishableWithin` bound `ε` satisfying
`2 * ε n₀ B₀ + 4 / 2 ^ n₀ < (∑' d, setup n₀ d * (P.G₀.order d)⁻¹).toNNReal` can hold. -/
theorem not_sokKeyExchangeProb_controlWithin_lt (setup : ℕ → PMF P.G₀.Desc)
    {n₀ : ℕ} {B₀ : ControlProfile} {ε : ℕ → ControlProfile → ℝ≥0}
    (hodd : ∀ d ∈ (setup n₀).support, 2 < P.G₀.order d)
    (hw : P.WithinSOKEavControl n₀ B₀ P.sokGeneratorTester)
    (hlt : 2 * ε n₀ B₀ + 4 / 2 ^ n₀ <
      (∑' d, setup n₀ d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal) :
    ¬ Game.IndistinguishableWithin
      (P.sokKeyExchangeProb setup).realGame
      ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
      (WithinSOKEavControl P) ε := by
  have hlt_mul : 2 * ε n₀ B₀ < 2 * Game.advantage
      ((P.sokKeyExchangeProb setup).realGame P.sokGeneratorTester n₀)
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey)
        P.sokGeneratorTester n₀) :=
    (add_lt_add_iff_right _).mp
      (hlt.trans_le (P.expected_inv_order_le_sokKeyExchangeProb_advantage setup n₀ hodd))
  exact Game.IndistinguishableWithin.not_of_lt n₀ B₀ P.sokGeneratorTester hw
    (lt_of_mul_lt_mul_left hlt_mul zero_le_two)

/-- **Unconditional fixed-group asymptotic refutation** (original): over any fixed odd-prime
pairing group `d` (`2 < P.G₀.order d`), the fair-coin SOK protocol
`P.sokKeyExchangeProb fun _ => PMF.pure d` fails `KeyExchange.EavSecureForTarget` because
`sokGeneratorTester` achieves non-negligible distinguishing advantage. -/
theorem not_sokKeyExchangeProb_eavSecure_const (d : P.G₀.Desc) (hodd : 2 < P.G₀.order d) :
    ¬ (P.sokKeyExchangeProb fun _ => PMF.pure d).EavSecureForTarget
        P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro hsec
  have hneg := hsec P.sokGeneratorTester P.isPPT_sokGeneratorTester
  have hsum : (∑' d', (PMF.pure d) d' * (P.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
    simp [PMF.pure_apply]
  have hgap : ∀ n : ℕ, (P.G₀.order d : ℝ≥0)⁻¹ ≤
      2 * Game.advantage
          ((P.sokKeyExchangeProb fun _ => PMF.pure d).realGame P.sokGeneratorTester n)
          ((P.sokKeyExchangeProb fun _ => PMF.pure d).idealGame
            (fun _ => P.sokIdealKey) P.sokGeneratorTester n) + 4 / 2 ^ n := fun n =>
    hsum ▸ P.expected_inv_order_le_sokKeyExchangeProb_advantage (fun _ => PMF.pure d) n
      fun d' hd' => (PMF.mem_support_pure_iff _ _).mp hd' ▸ hodd
  have hconst := negligible_of_le ((hneg.const_mul 2).add (negligible_const_div_two_pow 4)) hgap
  exact not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hconst

end Cslib.Crypto.PairingGroupFamily
