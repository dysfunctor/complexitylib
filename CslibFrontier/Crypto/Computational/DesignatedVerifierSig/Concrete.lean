/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Security
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security, finite-control bounds, and sharpness for `DesignatedVerifierSig`

Provides finite-control discrete-logarithm EUF-CMA bounds, non-vacuous `< 1` parameter regimes,
unconditional query-bounded floors, small-key/small-order refutations, and adaptive interactive
non-transferability bounds and bias witnesses complementing
`CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Scheme` and
`CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Security`:

* **Finite-control EUF-CMA bounds and asymptotic recovery (`dvsNativeROMScheme`):**
  - `dvsConcreteError` captures the concrete discrete-log EUF-CMA loss surface matching
    `PrimeOrderGroupFamily.eufCma_dvsNative_pointwise_le`, with no `2 ^ w ≤ F.order d` restriction,
    and `dvsConcreteError_lt_one` verifies an explicit `< 1` regime.
  - `exists_wordEufCmaGame_dvsNative_le_of_controlWithin` unpacks any uniform strict oracle-PPT
    word forger `A` into a compiled saved-coin budget `savedCoinBudget c e keyC keyD n` and
    extracts a finite-control `ControlProfile` `B` existentially *after* `A` and `description` via
    `exists_withinControlProfile_of_isPPTOn` (`WithinDiscreteLogControl`); an explicit `(t, q) ↦ B`
    control-overhead map from an adversary's finite budget remains open under `#4088` and `#5285`.
  - `eufCma_dvsNativeROMScheme_of_controlWithin` recovers asymptotic `ROMSignature.EUFCMA` from
    concrete `WithinDiscreteLogControl` bounds via `discreteLog_of_controlWithin`.
* **Query-bounded EUF-CMA floors, weak-key attacks, and small-order refutations** (original
  concrete witnesses):
  - `succProbability_wordEufCmaGame_dvsNative_zeroQuery_le` bounds any `0`-query (possibly
    uncomputable) forger unconditionally by `(F.order d)⁻¹ + (2 ^ w)⁻¹`, tightening to exact
    `(2 ^ w)⁻¹` when `2 ^ w ≤ F.order d`
    (`succProbability_wordEufCmaGame_dvsNative_zeroQuery_le_of_le`).
  - `dvsZeroQueryForger` (`0` queries) wins with probability at least `(2 ^ w)⁻¹` (exact when
    `2 ^ w ≤ F.order d`), refuting `ROMSignature.EUFCMA` whenever `(2 ^ width ·)⁻¹` is not
    negligible (`not_wordEUFCMA_dvsNative_of_not_negligible`).
  - `dvsZeroKeyForger` (`1` external hash query) exploits degenerate `skS = 0 ∨ skV = 0`
    keys, winning with probability at least `(2 * q - 1) / q ^ 2` under ideal keys and
    `(2 * q - 1) / q ^ 2 - 2 / 2 ^ n` against `dvsNativeROMScheme`, strictly beating the
    `0`-query upper bound `q⁻¹ + (2 ^ w)⁻¹` whenever `2 * q < 2 ^ w` and `n` is large enough.
  - `dvsBruteForger` (`1` external hash query) recovers `skS` via `findExpAux` when
    `F.order (description n) ≤ M`, winning with probability `1` under ideal keys and at least
    `1 - 2 / 2 ^ n` against `dvsNativeROMScheme`.
* **Concrete adaptive interactive non-transferability (`dvsSignOrROOracle`):**
  - `dvsNonTransfer_indistinguishableWithin_of_signQueries` packages
    `advantage_dvsROMSign_simSign_le` as `Game.IndistinguishableWithin` with concrete error
    `6 * Q / 2 ^ n` for `Q` adaptive signing queries and arbitrarily many adaptive RO queries.
  - `dvsOneSignZeroS1Distinguisher` (`1` signing query at fixed `skS = skV = 1` and deterministic
    all-zero RO reply, checking `s₁ = 0`) achieves exact distinguishing advantage
    `((q - M % q) * (M / q)) / M ^ 2` (`M := 2 ^ (n + (encNat q).length)`), strictly positive
    for every `n : ℕ` whenever `3 ≤ q`. Because this advantage is strictly smaller than `1 / M`
    (`< 1 / (q * 2 ^ n)`), it establishes non-zero `sampleExp` bias (refuting exact `ε = 0` for
    arbitrary `reply`, and scaling as `Θ_q(2⁻ⁿ)` at fixed `q`) rather than `Ω(1 / 2 ^ n)`
    uniformly in `q` or against a uniform RO for `w > 0`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.dvsConcreteError`
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsZeroQueryForger`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dvsZeroKeyForger`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dvsBruteForger`
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsNonTransferRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dvsNonTransferSimGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dvsOneSignZeroS1Distinguisher`

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.dvsConcreteError_lt_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_wordEufCmaGame_dvsNative_le_of_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eufCma_dvsNativeROMScheme_of_controlWithin`
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsNative_zeroQuery_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsNative_zeroQuery_le_of_le`
* `Cslib.Crypto.PrimeOrderGroupFamily.not_wordEUFCMA_dvsNative_of_not_negligible`,
  `PrimeOrderGroupFamily.inv_two_pow_le_succProbability_wordEufCmaGame_dvsZeroQueryForger`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsIdeal_dvsZeroKeyForger_ge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsNative_dvsZeroKeyForger_ge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.wordEufCmaGame_dvsIdeal_dvsBruteForger_eq_pure_true`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordEufCmaGame_dvsNative_dvsBruteForger_ge`
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsNonTransfer_indistinguishableWithin_of_signQueries`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_dvsNonTransfer_oneSignZeroS1_eq`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_dvsNonTransfer_oneSignZeroS1_pos`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 10.5 (`DiscreteLog`) and 19.6.1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (F : PrimeOrderGroupFamily)

/-! ### 1. Finite-control discrete-log EUF-CMA bounds and `< 1` regime -/

/-- Concrete discrete-logarithm EUF-CMA security loss for `dvsNativeROMScheme` matching
`eufCma_dvsNative_pointwise_le` at saved-coin query budget `budget`, security parameter `n`,
challenge bit-width `w`, group order `order`, and discrete-logarithm bound `εDL`. -/
@[expose] noncomputable def dvsConcreteError (budget n w order : ℕ) (εDL : ℝ) : ℝ :=
  ((9 * budget + 2 : ℕ) : ℝ) / 2 ^ n + (budget + 1 : ℝ) / 2 ^ w +
    √((budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + (1 / (order : ℝ) + 1 / 2 ^ w))) +
    (2 * budget * budget : ℝ) / order

/-- Explicit non-vacuous `< 1` regime check for `dvsConcreteError`: under `0 < order` and
`0 ≤ εDL`, once the linear, square-root, and collision error terms satisfy the `1 / 8`, `1 / 4`,
and `1 / 8` bounds, `(budget + 1 : ℝ) / 2 ^ w < 1 / 4` follows automatically and
`dvsConcreteError < 1`. -/
theorem dvsConcreteError_lt_one {budget n w order : ℕ} {εDL : ℝ}
    (hord : 0 < order) (hDL : 0 ≤ εDL)
    (h1 : ((9 * budget + 2 : ℕ) : ℝ) / 2 ^ n ≤ 1 / 8)
    (h3 : (budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + (1 / (order : ℝ) + 1 / 2 ^ w)) ≤ 1 / 4)
    (h4 : (2 * budget * budget : ℝ) / order ≤ 1 / 8) :
    dvsConcreteError budget n w order εDL < 1 := by
  have hb1 : (1 : ℝ) ≤ budget + 1 := by exact_mod_cast Nat.succ_pos budget
  have hord_pos : (0 : ℝ) < order := by exact_mod_cast hord
  have hpos : (0 : ℝ) < 2 * (εDL + 1 / 2 ^ n) + 1 / (order : ℝ) := by positivity
  have h2 : (budget + 1 : ℝ) / 2 ^ w < 1 / 4 := by
    have hmul : (budget + 1 : ℝ) / 2 ^ w <
        (budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + (1 / (order : ℝ) + 1 / 2 ^ w)) := by
      have : (budget + 1 : ℝ) / 2 ^ w = (budget + 1 : ℝ) * (1 / 2 ^ w) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  have hsqrt :
      √((budget + 1 : ℝ) * (2 * (εDL + 1 / 2 ^ n) + (1 / (order : ℝ) + 1 / 2 ^ w))) ≤ 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by
      norm_num at *
      linarith⟩
  unfold dvsConcreteError
  linarith

/-- **Existential finite-control concrete EUF-CMA bound for `dvsNativeROMScheme`:** for every
uniform strict oracle-PPT word forger `A`, polynomial-length group schedule `description`, and
polynomial-time challenge width `width`, unpacking `A` gives a compiled saved-coin native machine
and budget `savedCoinBudget c e keyC keyD` and extracts a polynomially bounded `ControlProfile` `B`
(existentially after `A` and `description`, independent of `εDL`; an explicit `(t, q) ↦ B`
overhead map remains open under `#4088` and `#5285`) bounding `wordEufCmaGame` at every `n` by
`dvsConcreteError` for every `WithinDiscreteLogControl` bound `εDL` (with no
`2 ^ width n ≤ F.order (description n)` assumption). -/
theorem exists_wordEufCmaGame_dvsNative_le_of_controlWithin
    {description : ℕ → F.Desc}
    (hDesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hWidth : ComputableInPolyTime width encUnary encUnary)
    {A : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hA : IsOraclePPT (encProd encBits encBits) A) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εDL : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.discreteLogGame fun m => PMF.pure (description m))
          F.WithinDiscreteLogControl εDL →
        ∀ n : ℕ,
          (Game.succProbability (wordEufCmaGame (encBitString (width n))
              (F.dvsNativeROMScheme n (description n) (width n)) (A n)) : ℝ) ≤
            dvsConcreteError (savedCoinBudget c e keyC keyD n) n (width n)
              (F.order (description n)) (εDL n B) := by
  obtain ⟨keyC, keyD, hkeyLen⟩ := F.exists_dvsNativeKeyGen_length_bound description hDesc
  obtain ⟨k, Control, _, machine, c, e, -, hgame⟩ :=
    ROMSignature.exists_eufCmaGame_savedCoinForger hkeyLen hA
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_dvsForkingAdversary machine c e keyC keyD hWidth)
  refine ⟨c, e, keyC, keyD, B, hBpoly, fun {εDL} hDL n => ?_⟩
  obtain ⟨-, hword⟩ := hgame n (BitString (width n)) (encBitString (width n))
    (F.dvsNativeROMScheme n (description n) (width n)) rfl
  rw [hword]
  have hpt := F.eufCma_dvsNative_pointwise_le description machine c e keyC keyD width n
  have hdl : (Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
      (F.dvsForkingAdversary machine c e keyC keyD width) n) : ℝ) ≤ εDL n B :=
    NNReal.coe_le_coe.mpr (hDL n B _ (hBwithin n))
  refine hpt.trans ?_
  unfold dvsConcreteError
  gcongr

/-- **Asymptotic EUF-CMA recovery from finite-control `WithinDiscreteLogControl` bounds:**
if `F.discreteLogGame` obeys a concrete `Game.SuccWithin` bound `εDL` that is negligible for every
polynomially bounded `ControlProfile`, then `dvsNativeROMScheme` satisfies `ROMSignature.EUFCMA`. -/
theorem eufCma_dvsNativeROMScheme_of_controlWithin
    {description : ℕ → F.Desc}
    (hDesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hWidthNeg : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hDL : Game.SuccWithin (F.discreteLogGame fun m => PMF.pure (description m))
      F.WithinDiscreteLogControl εDL)
    (hNeg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.dvsNativeROMScheme n (description n) (width n)) :=
  DiscreteLog.eufCma_dvsNativeROMScheme (F.discreteLog_of_controlWithin hDL hNeg)
    hDesc hWidth hWidthNeg

/-! ### 2. Unconditional `0`-query bounds and guessing sharpness -/

private theorem wordEufCmaGame_dvsEncoded_zeroQuery_eq (d : F.Desc) (w : ℕ)
    (keyLaw : PMF (List Bool × List Bool))
    (randLaw : PMF (DesignatedVerifierSig.Rand (F.order d)))
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hzero : ∀ pk : List Bool, (adv pk).IsQueryBounded 0) :
    wordEufCmaGame (encBitString w) (F.dvsEncodedROMScheme d w keyLaw randLaw) adv =
      keyLaw.bind fun keys =>
        (ProbOracleComp.runWith (fun (_ : Bool × List Bool)
          (st : List (List Bool × BitString w) × List (List Bool)) => PMF.pure ([], st))
          (adv keys.1) ([], [])).bind fun res =>
            (PMF.uniformOfFintype (BitString w)).bind fun c =>
              PMF.pure (F.dvsVerifyBits d res.1.2 (List.ofFn c)) := by
  rw [wordEufCmaGame_eq_handler_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  dsimp only
  let dummyRaw : Bool × List Bool →
      StateT (List (List Bool × BitString w) × List (List Bool)) PMF (List Bool) :=
    fun _ st => PMF.pure ([], st)
  rw [run_interpret_routeWordProgram,
    ProbOracleComp.runWith_of_isQueryBounded_zero _ dummyRaw (hzero pk) ([], [])]
  refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  rw [ProbOracleComp.runWith_eq_run_interpret] at hx
  have hst : x.2 = ([], []) := (hzero pk).run_interpret_invariant dummyRaw
    (fun _ st => st = ([], [])) (fun _ _ h => h)
    (fun _ _ s hs _ s' hsupp => by
      simp only [dummyRaw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
      exact hsupp.2 ▸ hs)
    rfl x.1 x.2 hx
  rcases x with ⟨out, ⟨cache, signed⟩⟩
  rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
  simp only [dvsEncodedROMScheme, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.monad_map_eq_map]
  rw [ROMSignature.run_oracle_of_lookup_eq_none (cache := []) rfl]
  simp only [pmf_norm, List.contains_nil, Bool.not_false, Bool.and_true]

/-- **Unconditional `0`-query EUF-CMA upper bound for `dvsNativeROMScheme`:** every `0`-query
word forger (making neither signing nor hash queries, regardless of runtime) succeeds with
probability at most `(F.order d)⁻¹ + (2 ^ w)⁻¹`, with no `2 ^ w ≤ F.order d` restriction. -/
theorem succProbability_wordEufCmaGame_dvsNative_zeroQuery_le
    (n : ℕ) (d : F.Desc) (w : ℕ)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hzero : ∀ pk : List Bool, (adv pk).IsQueryBounded 0) :
    Game.succProbability (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv) ≤
      (F.order d : ℝ≥0)⁻¹ + (2 ^ w : ℝ≥0)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hle :
      (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv) true ≤
        (((F.order d : ℝ≥0)⁻¹ + (2 ^ w : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [dvsNativeROMScheme, F.wordEufCmaGame_dvsEncoded_zeroQuery_eq d w _ _ adv hzero]
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
      Probability.PMF.bind_apply_le_on_support _ fun x _ => ?_
    let sw := dvsSigWordDecoder.decode x.1.2
    let r : ZMod (F.order d) := ofBits sw.c1Word + ofBits sw.c2Word
    have hfun :
        (fun c : BitString w => F.dvsVerifyBits d x.1.2 (List.ofFn c)) =
          fun c => decide (r = (ofBits (List.ofFn c) : ZMod (F.order d))) := by
      funext c
      rw [Bool.eq_iff_iff, decide_eq_true_iff, dvsVerifyBits, beq_iff_eq,
        ← ZMod.natCast_eq_natCast_iff', Nat.cast_add]
    rw [show ((PMF.uniformOfFintype (BitString w)).bind fun c =>
          PMF.pure (F.dvsVerifyBits d x.1.2 (List.ofFn c))) =
        PMF.map (fun c => decide (r = (ofBits (List.ofFn c) : ZMod (F.order d))))
          (PMF.uniformOfFintype (BitString w)) by
      rw [← PMF.bind_pure_comp]
      congr 1
      funext c
      exact congrArg PMF.pure (congrFun hfun c)]
    exact (bad_dvsChallenge_le (F.order d) w r).trans_eq
      (by simp [one_div, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne (F.order d))),
        ENNReal.coe_inv (pow_ne_zero w two_ne_zero)])
  ennreal_to_nnreal at hle
  simpa [Game.succProbability] using hle

/-- Tighter unconditional `0`-query EUF-CMA upper bound when `2 ^ w ≤ F.order d`: without
modular wrap-around, every `0`-query forger wins with probability at most `(2 ^ w)⁻¹`, matching
`dvsZeroQueryForger`. -/
theorem succProbability_wordEufCmaGame_dvsNative_zeroQuery_le_of_le
    (n : ℕ) (d : F.Desc) (w : ℕ) (hw : 2 ^ w ≤ F.order d)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hzero : ∀ pk : List Bool, (adv pk).IsQueryBounded 0) :
    Game.succProbability (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv) ≤
      (2 ^ w : ℝ≥0)⁻¹ := by
  have hle :
      (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv) true ≤
        (Fintype.card (BitString w) : ℝ≥0∞)⁻¹ := by
    rw [dvsNativeROMScheme, F.wordEufCmaGame_dvsEncoded_zeroQuery_eq d w _ _ adv hzero]
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
      Probability.PMF.bind_apply_le_on_support _ fun x _ => ?_
    have hsub : {c : BitString w | F.dvsVerifyBits d x.1.2 (List.ofFn c) = true}.Subsingleton := by
      intro c₁ hc₁ c₂ hc₂
      simp only [Set.mem_ofPred_eq, dvsVerifyBits, beq_iff_eq,
        ← ZMod.natCast_eq_natCast_iff'] at hc₁ hc₂
      exact (F.challengeEmbedding d hw).injective (hc₁.symm.trans hc₂)
    exact Probability.PMF.uniformOfFintype_bind_pure_apply_true_le hsub
  rw [Game.succProbability, show (2 ^ w : ℝ≥0)⁻¹ =
    ((Fintype.card (BitString w) : ℝ≥0∞)⁻¹).toNNReal by
      simp [BitString, ENNReal.toNNReal_ofNat]]
  exact ENNReal.toNNReal_mono (by simp) hle

/-- Explicit `0`-query uniform strict oracle-PPT word forger outputting an empty message and the
all-zero signature `encDVSSigWord ⟨[], [], [], []⟩`. -/
@[expose] def dvsZeroQueryForger (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) :=
  pure ([], encDVSSigWord ⟨[], [], [], []⟩)

/-- `dvsZeroQueryForger` is uniform strict oracle-PPT. -/
theorem isOraclePPT_dvsZeroQueryForger :
    IsOraclePPT (encProd encBits encBits) dvsZeroQueryForger := by
  realize_ppt [dvsZeroQueryForger]

/-- `dvsZeroQueryForger` issues zero external oracle queries at every `(n, pk)`. -/
theorem isQueryBounded_dvsZeroQueryForger (n : ℕ) (pk : List Bool) :
    (dvsZeroQueryForger n pk).IsQueryBounded 0 :=
  .pure _ 0

/-- **`0`-query guessing lower bound:** `dvsZeroQueryForger` wins `wordEufCmaGame` on
`dvsNativeROMScheme n d w` with probability at least `(2 ^ w)⁻¹` across all `n, d, w` (exact
`(2 ^ w)⁻¹` whenever `2 ^ w ≤ F.order d`). -/
theorem inv_two_pow_le_succProbability_wordEufCmaGame_dvsZeroQueryForger
    (n : ℕ) (d : F.Desc) (w : ℕ) :
    (2 ^ w : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w)
        (dvsZeroQueryForger n)) := by
  have hle :
      (((2 ^ w : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
        (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w)
          (dvsZeroQueryForger n)) true := by
    rw [dvsNativeROMScheme, F.wordEufCmaGame_dvsEncoded_zeroQuery_eq d w _ _ (dvsZeroQueryForger n)
      (isQueryBounded_dvsZeroQueryForger n)]
    refine Probability.PMF.le_bind_apply_on_support _ fun _ _ => ?_
    simp only [dvsZeroQueryForger, ProbOracleComp.runWith_pure, PMF.pure_bind]
    have hzero : F.dvsVerifyBits d (encDVSSigWord ⟨[], [], [], []⟩)
        (List.ofFn (fun _ : Fin w => false)) = true := by
      rw [dvsVerifyBits, dvsSigWordDecoder.decode_enc, List.ofFn_const, ofBits_replicate_false]
      simp [show ofBits [] = 0 from ofBits_replicate_false 0]
    let c0 : BitString w := fun _ => false
    have hterm : (((2 ^ w : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) =
        (PMF.uniformOfFintype (BitString w)) c0 *
          (PMF.pure (F.dvsVerifyBits d (encDVSSigWord ⟨[], [], [], []⟩) (List.ofFn c0))) true := by
      rw [PMF.uniformOfFintype_apply, PMF.pure_apply, hzero, ite_eq_left rfl, mul_one]
      simp [BitString, ENNReal.coe_inv (pow_ne_zero w two_ne_zero)]
    rw [hterm, PMF.bind_apply]
    exact le_tsum (fun c => (PMF.uniformOfFintype (BitString w)) c *
      (PMF.pure (F.dvsVerifyBits d (encDVSSigWord ⟨[], [], [], []⟩) (List.ofFn c))) true) c0
  ennreal_to_nnreal at hle
  simpa [Game.succProbability] using hle

/-- **Necessity of negligible challenge-guessing error:** any `dvsNativeROMScheme` family
whose challenge width does not make `(2 ^ width n)⁻¹` negligible fails `ROMSignature.EUFCMA` via
`dvsZeroQueryForger`. -/
theorem not_wordEUFCMA_dvsNative_of_not_negligible (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (hWidthNeg : ¬ Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ¬ ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.dvsNativeROMScheme n (description n) (width n)) :=
  fun hsec => hWidthNeg <| negligible_of_le
    (hsec.negligible dvsZeroQueryForger isOraclePPT_dvsZeroQueryForger) fun n => by
      simpa [one_div] using F.inv_two_pow_le_succProbability_wordEufCmaGame_dvsZeroQueryForger
        n (description n) (width n)

/-! ### 3. `1`-query weak-key attack and bounded-order brute-force refutations -/

/-- Explicit `1`-hash-query (`0`-signing-query) weak-key forger exploiting degenerate `skS = 0` or
`skV = 0` keys from `dvsNativeKeyGen` by setting commitments `(R₁, R₂) = (0 • g, 0 • g)` and
signing the resulting challenge on whichever public key equals `F.encode d (0 • g)`. -/
@[expose] def dvsZeroKeyForger (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (pkWord : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let d := description n
  let pk := dvsPKDecoder.decode pkWord
  let zeroPk := F.schnorrCommitBits (d, [])
  let c ← List.take (width n) <$>
    ProbOracleComp.query (true, encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, zeroPk, zeroPk, []⟩)
  let cWord := (ofBits c % F.order d).bits
  if pk.pkSWord == zeroPk then
    return ([], encDVSSigWord ⟨cWord, [], [], []⟩)
  else
    return ([], encDVSSigWord ⟨[], [], cWord, []⟩)

/-- Encoding the zero commitment `F.schnorrCommitBits (description p.1, [])` is computable in
polynomial time. -/
private theorem computableInPolyTime_schnorrCommitZero {description : ℕ → F.Desc}
    (hDesc : ComputableInPolyTime description encUnary F.encDesc) :
    ComputableInPolyTime (fun p : ℕ × List Bool => F.schnorrCommitBits (description p.1, []))
      (encProd encUnary encBits) encBits := by
  have hfst : ComputableInPolyTime (fun p : ℕ × List Bool => description p.1)
      (encProd encUnary encBits) F.encDesc :=
    hDesc.comp (ComputableInPolyTime.fst encUnary encBits)
  fun_prop

private theorem schnorrCommitBits_nil_eq_zero (d : F.Desc) :
    F.schnorrCommitBits (d, []) =
      F.encode d ((0 : ZMod (F.order d)) • F.generator d) := by
  have h0 : ([] : List Bool) = F.encScalar d 0 := by
    simp [PrimeOrderGroupFamily.encScalar, encNat]
  rw [h0, F.schnorrCommitBits_encScalar]

/-- `dvsZeroKeyForger` is uniform strict oracle-PPT whenever `description` and `width` are
computable in polynomial time. -/
theorem isOraclePPT_dvsZeroKeyForger {description : ℕ → F.Desc}
    (hDesc : ComputableInPolyTime description encUnary F.encDesc)
    {width : ℕ → ℕ} (hWidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (F.dvsZeroKeyForger description width) := by
  have hcom := F.computableInPolyTime_schnorrCommitZero hDesc
  realize_ppt [dvsZeroKeyForger]

/-- `dvsZeroKeyForger` makes at most `1` external query on every `pk`. -/
theorem isQueryBounded_dvsZeroKeyForger (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pk : List Bool) :
    (F.dvsZeroKeyForger description width n pk).IsQueryBounded 1 := by
  unfold dvsZeroKeyForger
  dsimp only
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ (1 + 0)
  refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1) _)).bind fun _ => ?_
  split_ifs <;> exact .pure _ 0

private theorem closeTo_wordEufCmaGame_dvsIdeal_dvsNative (n : ℕ) (d : F.Desc) (w : ℕ)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    CloseTo
      (wordEufCmaGame (encBitString w)
        (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (F.dvsSampledRand n d)) adv)
      (wordEufCmaGame (encBitString w) (F.dvsNativeROMScheme n d w) adv)
      (2 / 2 ^ n : ℝ≥0) := by
  rw [wordEufCmaGame_eq_handler_bind, wordEufCmaGame_eq_handler_bind, dvsNativeROMScheme]
  exact (F.closeTo_dvsNativeKeyGen n d).bind_left _

private theorem eufCma_oneHash_world_eq_one (d : F.Desc) (w : ℕ)
    (keyLaw : PMF (List Bool × List Bool))
    (randLaw : PMF (DesignatedVerifierSig.Rand (F.order d)))
    (pkS pkV skWord : List Bool) (mkSig : List Bool → List Bool)
    (hcom : ∀ c : List Bool, F.dvsCommitWords d pkS pkV (dvsSigWordDecoder.decode (mkSig c)) =
      (F.schnorrCommitBits (d, []), F.schnorrCommitBits (d, [])))
    (hver : ∀ c : BitString w, F.dvsVerifyBits d (mkSig (List.ofFn c)) (List.ofFn c) = true) :
    let pkWord := encDVSPublicKey ⟨pkS, pkV⟩
    let zeroPk := F.schnorrCommitBits (d, [])
    let pt := encDVSHashQuery ⟨pkS, pkV, zeroPk, zeroPk, []⟩
    let prog : FunctionOracleComp Bool (List Bool × List Bool) := do
      let c ← List.take w <$> ProbOracleComp.query (true, pt)
      return ([], mkSig c)
    ((ProbOracleComp.runWith
        (ROMSignature.handler (F.dvsEncodedROMScheme d w keyLaw randLaw) skWord)
        (routeWordProgram (encBitString w) prog) ([], [])).bind fun forged =>
      ((OracleComp.interpret (ROMSignature.oracle (BitString w))
        ((F.dvsEncodedROMScheme d w keyLaw randLaw).verify pkWord forged.1.1 forged.1.2)).run
          forged.2.1).bind
        fun verified => PMF.pure (verified.1 && !forged.2.2.contains forged.1.1)) =
      PMF.pure true := by
  intro pkWord zeroPk pt prog
  have htake (c : BitString w) : List.take w (List.ofFn c) = List.ofFn c :=
    List.take_of_length_le (by simp)
  rw [show prog = (do
      let c ← List.take w <$> ProbOracleComp.query (true, pt)
      return ([], mkSig c)) from rfl, run_interpret_routeWordProgram,
    ProbOracleComp.runWith_eq_run_interpret]
  simp only [wordQuery, interp_norm, ROMSignature.handler]
  simp only [StateT.run, Functor.map, PMF.monad_bind_eq_bind, Function.comp_def]
  rw [show ROMSignature.oracle (BitString w) pt [] =
      (ROMSignature.oracle (BitString w) pt).run [] from rfl,
    ROMSignature.run_oracle_of_lookup_eq_none (cache := []) rfl]
  simp only [PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, encBitString_apply, htake]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ => ?_
  simp only [dvsEncodedROMScheme, pkWord, dvsPKDecoder.decode_enc]
  let : BEq (List Bool) := instBEqOfDecidableEq
  rw [hcom, show (OracleComp.interpret (ROMSignature.oracle (BitString w))
      ((fun c_1 => F.dvsVerifyBits d (mkSig (List.ofFn c)) (List.ofFn c_1)) <$>
        OracleComp.query (encDVSHashQuery ⟨pkS, pkV, zeroPk, zeroPk, []⟩))) [(pt, c)] =
      ((OracleComp.interpret (ROMSignature.oracle (BitString w))
        ((fun c_1 => F.dvsVerifyBits d (mkSig (List.ofFn c)) (List.ofFn c_1)) <$>
          OracleComp.query pt)).run [(pt, c)]) from rfl,
    OracleComp.run_interpret_map, OracleComp.run_interpret_query,
    show (ROMSignature.oracle (BitString w) pt [(pt, c)] : PMF _) =
      (ROMSignature.oracle (BitString w) pt).run [(pt, c)] from rfl,
    ROMSignature.run_oracle_of_lookup_eq_some
      (by rw [List.lookup_cons_self] : List.lookup pt [(pt, c)] = some c)]
  simp only [pmf_norm, PMF.pure_map, PMF.pure_bind, Prod.map_apply, List.contains_nil,
    Bool.not_false, Bool.and_true, hver c]

/-- **`1`-query weak-key attack lower bound (ideal keys):** under `dvsIdealKeyGen`,
`dvsZeroKeyForger` wins `wordEufCmaGame` with probability at least `(2 * q - 1) / q ^ 2` across
every `n, description, width` (`q := F.order (description n)`). -/
theorem succProbability_wordEufCmaGame_dvsIdeal_dvsZeroKeyForger_ge
    (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ) :
    (2 * (F.order (description n) : ℝ≥0) - 1) / (F.order (description n) : ℝ≥0) ^ 2 ≤
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.dvsEncodedROMScheme (description n) (width n) (F.dvsIdealKeyGen (description n))
          (F.dvsSampledRand n (description n)))
        (F.dvsZeroKeyForger description width n)) := by
  let d := description n
  let q := F.order d
  let w := width n
  have hqpos : 0 < q := (F.prime_order d).pos
  have : NeZero q := ⟨hqpos.ne'⟩
  let gZero : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun skS =>
      (PMF.uniformOfFintype (ZMod q)).bind fun skV => PMF.pure (decide (skS = 0 ∨ skV = 0))
  have hzeroPk := F.schnorrCommitBits_nil_eq_zero d
  have h0enc : F.encode d (0 : F.Carrier d) = F.schnorrCommitBits (d, []) := by
    rw [hzeroPk, zero_smul]
  have h0bits : ofBits [] = 0 := ofBits_replicate_false 0
  have hgame :
      gZero true ≤
        (wordEufCmaGame (encBitString w)
          (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (F.dvsSampledRand n d))
          (F.dvsZeroKeyForger description width n)) true := by
    rw [wordEufCmaGame_eq_handler_bind,
      show (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (F.dvsSampledRand n d)).keyGen =
        F.dvsIdealKeyGen d from rfl]
    simp only [dvsIdealKeyGen, gZero, pmf_norm, Function.comp_def]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun skS _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun skV _ => ?_
    by_cases h0 : skS = 0 ∨ skV = 0
    · simp only [h0, decide_true, PMF.pure_apply, ↓reduceIte]
      let sigB (b : Bool) (c : List Bool) : List Bool :=
        if b then encDVSSigWord ⟨(ofBits c % q).bits, [], [], []⟩
        else encDVSSigWord ⟨[], [], (ofBits c % q).bits, []⟩
      obtain ⟨b, hb⟩ : ∃ b : Bool, if b then skS = 0 else skS ≠ 0 ∧ skV = 0 := by
        by_cases hs : skS = 0
        · exact ⟨true, hs⟩
        · exact ⟨false, hs, h0.resolve_left hs⟩
      have hver (c : BitString w) :
          F.dvsVerifyBits d (sigB b (List.ofFn c)) (List.ofFn c) = true := by
        cases b <;> simp only [sigB, Bool.false_eq_true, ↓reduceIte, dvsVerifyBits,
          dvsSigWordDecoder.decode_enc, ofBits_bits, h0bits, zero_add, add_zero, Nat.mod_mod,
          beq_self_eq_true, q]
      have hcom (c : List Bool) :
          F.dvsCommitWords d (F.encode d (skS • F.generator d)) (F.encode d (skV • F.generator d))
            (dvsSigWordDecoder.decode (sigB b c)) =
            (F.schnorrCommitBits (d, []), F.schnorrCommitBits (d, [])) := by
        rw [F.dvsCommitWords_encode]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb
          simp only [sigB, Bool.false_eq_true, ↓reduceIte, DesignatedVerifierSig.commitOfSig,
            dvsSigOfWords, dvsSigWordDecoder.decode_enc, h0bits, Nat.cast_zero, zero_smul,
            smul_zero, sub_zero, hb.2, h0enc]
        · simp only [↓reduceIte] at hb
          simp only [sigB, ↓reduceIte, DesignatedVerifierSig.commitOfSig, dvsSigOfWords,
            dvsSigWordDecoder.decode_enc, h0bits, Nat.cast_zero, zero_smul, smul_zero, sub_zero, hb,
            h0enc]
      have hforger :
          (F.dvsZeroKeyForger description width n
            (encDVSPublicKey ⟨F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩)) =
            (do
              let c ← List.take w <$> ProbOracleComp.query (true, encDVSHashQuery
                ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d),
                  F.schnorrCommitBits (d, []), F.schnorrCommitBits (d, []), []⟩)
              return ([], sigB b c)) := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb
          have hne : F.encode d (skS • F.generator d) ≠ F.schnorrCommitBits (d, []) := by
            rw [hzeroPk, (F.encode_injective d).ne_iff, (F.smul_generator_injective d).ne_iff]
            exact hb.1
          simp only [dvsZeroKeyForger, dvsPKDecoder.decode_enc, beq_false_of_ne hne,
            Bool.false_eq_true, ↓reduceIte, sigB, d, q, w]
        · simp only [↓reduceIte] at hb
          simp only [dvsZeroKeyForger, dvsPKDecoder.decode_enc, hb, hzeroPk, beq_self_eq_true,
            ↓reduceIte, sigB, d, q, w]
      rw [hforger]
      have hw := congrArg (fun g : Game => g true) (F.eufCma_oneHash_world_eq_one d w
        (F.dvsIdealKeyGen d) (F.dvsSampledRand n d) (F.encode d (skS • F.generator d))
        (F.encode d (skV • F.generator d)) (encDVSSecretKey ⟨F.encScalar d skS,
          F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩)
        (sigB b) hcom hver)
      simp only [PMF.pure_apply, ↓reduceIte] at hw
      exact le_of_eq hw.symm
    · simp [h0]
  rw [show F.order (description n) = Fintype.card (ZMod q) from (ZMod.card q).symm,
    ← Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal (0 : ZMod q) 0]
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hgame

/-- **`1`-query weak-key attack lower bound (`dvsNativeROMScheme`):** via
`closeTo_dvsNativeKeyGen`, `dvsZeroKeyForger` wins `wordEufCmaGame` against `dvsNativeROMScheme`
with probability at least `(2 * q - 1) / q ^ 2 - 2 / 2 ^ n`. -/
theorem succProbability_wordEufCmaGame_dvsNative_dvsZeroKeyForger_ge
    (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ) :
    (2 * (F.order (description n) : ℝ≥0) - 1) / (F.order (description n) : ℝ≥0) ^ 2 -
        2 / 2 ^ n ≤
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.dvsNativeROMScheme n (description n) (width n))
        (F.dvsZeroKeyForger description width n)) := by
  have hclose := F.closeTo_wordEufCmaGame_dvsIdeal_dvsNative n (description n) (width n)
    (F.dvsZeroKeyForger description width n) {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hclose
  ennreal_to_nnreal at hclose
  exact (tsub_le_iff_right.mpr hclose).trans'
    (tsub_le_tsub_right (F.succProbability_wordEufCmaGame_dvsIdeal_dvsZeroKeyForger_ge
      description width n) _)

/-- Explicit `1`-hash-query (`0`-signing-query) brute-force discrete-logarithm forger recovering
`skS` via `F.findExpAux` on `pkS` up to bound `M`, querying `(pkS, pkV, 0 • g, 0 • g, [])`
once, and emitting a valid `c₁`-branch forgery. -/
@[expose] def dvsBruteForger (M : ℕ) (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (pkWord : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let d := description n
  let pk := dvsPKDecoder.decode pkWord
  let skWords := F.findExpAux d pk.pkSWord M
  let zeroPk := F.schnorrCommitBits (d, [])
  let c ← List.take (width n) <$>
    ProbOracleComp.query (true, encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, zeroPk, zeroPk, []⟩)
  let cWord := (ofBits c % F.order d).bits
  let sWord := F.schnorrRespondBits (d, skWords, [], cWord)
  return ([], encDVSSigWord ⟨cWord, sWord, [], []⟩)

/-- `dvsBruteForger` is uniform strict oracle-PPT for each fixed bound `M` when `description`
and `width` are computable in polynomial time. -/
theorem isOraclePPT_dvsBruteForger (M : ℕ) {description : ℕ → F.Desc}
    (hDesc : ComputableInPolyTime description encUnary F.encDesc)
    {width : ℕ → ℕ} (hWidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (F.dvsBruteForger M description width) := by
  have hcom := F.computableInPolyTime_schnorrCommitZero hDesc
  realize_ppt [dvsBruteForger]

/-- `dvsBruteForger` makes at most `1` external query on every public key. -/
theorem isQueryBounded_dvsBruteForger (M : ℕ) (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pk : List Bool) :
    (F.dvsBruteForger M description width n pk).IsQueryBounded 1 := by
  unfold dvsBruteForger
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query _ _)).bind fun _ => .pure _ 0

/-- **Bounded-order EUF-CMA break (ideal keys):** whenever `F.order (description n) ≤ M`,
`dvsBruteForger` wins `wordEufCmaGame` under `dvsIdealKeyGen` with probability `1`
(`PMF.pure true`). -/
theorem wordEufCmaGame_dvsIdeal_dvsBruteForger_eq_pure_true (M : ℕ) (description : ℕ → F.Desc)
    (width : ℕ → ℕ) (n : ℕ) (hM : F.order (description n) ≤ M) :
    wordEufCmaGame (encBitString (width n))
        (F.dvsEncodedROMScheme (description n) (width n) (F.dvsIdealKeyGen (description n))
          (F.dvsSampledRand n (description n)))
        (F.dvsBruteForger M description width n) = PMF.pure true := by
  let d := description n
  let q := F.order d
  let w := width n
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  rw [wordEufCmaGame_eq_handler_bind,
    show (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (F.dvsSampledRand n d)).keyGen =
      F.dvsIdealKeyGen d from rfl]
  simp only [dvsIdealKeyGen, pmf_norm, Function.comp_def]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun skS _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun skV _ => ?_
  have hzeroPk := F.schnorrCommitBits_nil_eq_zero d
  have hsk : (ofBits (F.findExpAux d (F.encode d (skS • F.generator d)) M) : ZMod q) = skS :=
    F.ofBits_findExpAux_eq d skS M (skS.val_lt.le.trans hM)
  have hcom (c : List Bool) :
      F.dvsCommitWords d (F.encode d (skS • F.generator d)) (F.encode d (skV • F.generator d))
        (dvsSigWordDecoder.decode (encDVSSigWord ⟨(ofBits c % q).bits,
          F.schnorrRespondBits (d, F.findExpAux d (F.encode d (skS • F.generator d)) M, [],
            (ofBits c % q).bits),
          [], []⟩)) = (F.schnorrCommitBits (d, []), F.schnorrCommitBits (d, [])) := by
    rw [F.dvsCommitWords_encode]
    simp only [dvsSigWordDecoder.decode_enc, DesignatedVerifierSig.commitOfSig, dvsSigOfWords,
      schnorrRespondBits, ofBits_bits, ZMod.natCast_mod, Nat.cast_mul, hsk,
      hzeroPk, show ofBits [] = 0 from ofBits_replicate_false 0, Nat.cast_zero, zero_add,
      zero_smul, sub_self, mul_smul]
  have hver (c : BitString w) :
      F.dvsVerifyBits d (encDVSSigWord ⟨(ofBits (List.ofFn c) % q).bits,
        F.schnorrRespondBits (d, F.findExpAux d (F.encode d (skS • F.generator d)) M, [],
          (ofBits (List.ofFn c) % q).bits), [], []⟩) (List.ofFn c) = true := by
    rw [dvsVerifyBits, dvsSigWordDecoder.decode_enc]
    simp only [ofBits_bits, show ofBits [] = 0 from ofBits_replicate_false 0, add_zero,
      Nat.mod_mod, beq_self_eq_true, q]
  rw [show F.dvsBruteForger M description width n
      (encDVSPublicKey ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩) =
      (do
        let c ← List.take w <$> ProbOracleComp.query (true, encDVSHashQuery
          ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d),
            F.schnorrCommitBits (d, []), F.schnorrCommitBits (d, []), []⟩)
        return ([], encDVSSigWord ⟨(ofBits c % q).bits,
          F.schnorrRespondBits (d, F.findExpAux d (F.encode d (skS • F.generator d)) M, [],
            (ofBits c % q).bits), [], []⟩)) from by
    simp only [dvsBruteForger, dvsPKDecoder.decode_enc, d, q, w]]
  exact F.eufCma_oneHash_world_eq_one d w (F.dvsIdealKeyGen d) (F.dvsSampledRand n d)
    _ _ _ _ hcom hver

/-- **Bounded-order EUF-CMA break (`dvsNativeROMScheme`):** whenever `F.order (description n) ≤ M`,
`dvsBruteForger` wins `wordEufCmaGame` against `dvsNativeROMScheme` with probability at least
`1 - 2 / 2 ^ n`. -/
theorem succProbability_wordEufCmaGame_dvsNative_dvsBruteForger_ge (M : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ) (n : ℕ) (hM : F.order (description n) ≤ M) :
    1 - 2 / 2 ^ n ≤
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.dvsNativeROMScheme n (description n) (width n))
        (F.dvsBruteForger M description width n)) := by
  have hclose := F.closeTo_wordEufCmaGame_dvsIdeal_dvsNative n (description n) (width n)
    (F.dvsBruteForger M description width n) {true}
  rw [F.wordEufCmaGame_dvsIdeal_dvsBruteForger_eq_pure_true M description width n hM,
    PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    PMF.pure_apply] at hclose
  ennreal_to_nnreal at hclose
  simpa [Game.succProbability] using tsub_le_iff_right.mpr hclose

/-! ### 4. Concrete adaptive interactive non-transferability and `sampleExp` bias witness -/

/-- Real-signer adaptive interactive non-transferability experiment (`dvsSignOrROOracle` backed by
`dvsROMSign` using `skS`). -/
@[expose] noncomputable def dvsNonTransferRealGame (n : ℕ) (d : F.Desc) (w : ℕ)
    (skS skV : ZMod (F.order d)) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (st₀ : Store)
    (D : ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w)) Bool) :
    Game :=
  let skWord := encDVSSecretKey
    ⟨F.encScalar d skS, F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩
  (ProbOracleComp.runWith (dvsSignOrROOracle w reply (F.dvsROMSign n d w skWord)) D st₀).map
    Prod.fst

/-- Verifier-simulated adaptive interactive non-transferability experiment (`dvsSignOrROOracle`
backed by `dvsROMSimSign` using `skV`). -/
@[expose] noncomputable def dvsNonTransferSimGame (n : ℕ) (d : F.Desc) (w : ℕ)
    (skS skV : ZMod (F.order d)) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (st₀ : Store)
    (D : ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w)) Bool) :
    Game :=
  let pkWord := encDVSPublicKey ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩
  (ProbOracleComp.runWith
    (dvsSignOrROOracle w reply (F.dvsROMSimSign n d w (F.encScalar d skV) pkWord)) D st₀).map
    Prod.fst

/-- **Concrete query-bounded interactive non-transferability:** any distinguisher making at most
`Q n r` adaptive signing queries (and arbitrarily many adaptive RO queries to any stateful
`reply`) satisfies `Game.IndistinguishableWithin` with concrete error `6 * Q n r / 2 ^ n`. -/
theorem dvsNonTransfer_indistinguishableWithin_of_signQueries {Resource : Type*}
    (d : F.Desc) (w : ℕ) (skS skV : ZMod (F.order d)) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (st₀ : Store)
    (Within : ℕ → Resource →
      ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w)) Bool → Prop)
    (Q : ℕ → Resource → ℕ)
    (hQ : ∀ n r D, Within n r D →
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (signingCost (M := List Bool) (Query := List Bool))) D (Q n r)) :
    Game.IndistinguishableWithin
      (fun D n => F.dvsNonTransferRealGame n d w skS skV reply st₀ D)
      (fun D n => F.dvsNonTransferSimGame n d w skS skV reply st₀ D)
      Within (fun n r => 6 * (Q n r : ℝ≥0) / 2 ^ n) :=
  fun n r D hW => F.advantage_dvsROMSign_simSign_le n d w (Q n r) skS skV reply st₀ D (hQ n r D hW)

/-- Explicit `1`-signing-query non-transferability distinguisher requesting a signature on `[]` and
checking whether `s1Word` is empty (`s₁ = 0`). -/
@[expose] def dvsOneSignZeroS1Distinguisher (w : ℕ) :
    ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w)) Bool := do
  let sig ← ProbOracleComp.query
    (spec := ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w))
    (Sum.inl ([] : List Bool))
  return (dvsSigWordDecoder.decode sig).s1Word == []

/-- `dvsOneSignZeroS1Distinguisher` makes at most `1` signing query under `signingCost`. -/
theorem isCostBounded_dvsOneSignZeroS1Distinguisher (w : ℕ) :
    (dvsOneSignZeroS1Distinguisher w).IsCostBounded
      (Sum.elim (fun _ => 0) (signingCost (M := List Bool) (Query := List Bool))) 1 := by
  unfold dvsOneSignZeroS1Distinguisher
  exact (ProbOracleComp.isCostBounded_query
    (signingCost (M := List Bool) (Query := List Bool)) (Sum.inl [])).bind fun _ => .pure _ 0

private theorem dvsNonTransfer_oneSignZeroS1_sim (n : ℕ) (d : F.Desc) (w : ℕ) :
    let q := F.order d
    let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)
    (F.dvsNonTransferSimGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
      (dvsOneSignZeroS1Distinguisher w)) true = μ 0 := by
  intro q μ
  have hnil (x : ZMod q) : (F.encScalar d x == []) = decide (x = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, Nat.bits_eq_nil, ZMod.val_eq_zero]
  dsimp only [dvsNonTransferSimGame, dvsOneSignZeroS1Distinguisher]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, dvsSignOrROOracle_inl,
    F.runWith_dvsROMSimSign n d w (F.encScalar d 1) _ []
      (fun (_ : List Bool) (s : Unit) => PMF.pure (fun _ : Fin w => false, s)) ()]
  simp_rw [ProbOracleComp.runWith_pure]
  simp only [pmf_norm, PMF.pure_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    dvsSampledRand, dvsSimSignIdeal, OracleComp.runWith_map, OracleComp.runWith_query,
    Prod.map_apply, id_eq, dvsSimSignWords, dvsSigWordDecoder.decode_enc, hnil, PMF.bind_const]
  rw [show ((F.sampleExp n d).eval.bind fun a => PMF.pure (decide ((a : ZMod q) = 0))) =
      μ.bind fun sSim => PMF.pure (decide (sSim = 0)) from by
    simp only [μ, PMF.bind_map, Function.comp_def]]
  exact Probability.PMF.bind_pure_decide_eq_apply_true' μ 0

private theorem dvsNonTransfer_oneSignZeroS1_real (n : ℕ) (d : F.Desc) (w : ℕ) :
    let q := F.order d
    let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)
    (F.dvsNonTransferRealGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
      (dvsOneSignZeroS1Distinguisher w)) true = ∑ x : ZMod q, μ x * μ x := by
  intro q μ
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  have hof0 : ofBits (List.ofFn (fun _ : Fin w => false)) = 0 := by
    rw [List.ofFn_const, ofBits_replicate_false]
  have hnil (x : ZMod q) : (F.encScalar d x == []) = decide (x = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, Nat.bits_eq_nil, ZMod.val_eq_zero]
  have hsub (cSim : ZMod q) :
      (subModNat (F.order d) 0 cSim.val).bits = F.encScalar d (-cSim) := by
    simpa [ZMod.val_zero, PrimeOrderGroupFamily.encScalar, q] using
      congrArg Nat.bits (subModNat_cast (q := q) 0 cSim)
  have hof (x : ZMod q) : (ofBits (F.encScalar d x) : ZMod q) = x := by
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, ofBits_bits]
  dsimp only [dvsNonTransferRealGame, dvsOneSignZeroS1Distinguisher]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, dvsSignOrROOracle_inl,
    F.runWith_dvsROMSign n d w (F.dvsIdealKeyGen d) _ []
      (fun (_ : List Bool) (s : Unit) => PMF.pure (fun _ : Fin w => false, s)) ()]
  simp_rw [ProbOracleComp.runWith_pure]
  simp only [pmf_norm, dvsEncodedROMScheme, dvsSKDecoder.decode_enc, OracleComp.runWith_map,
    OracleComp.runWith_query, Prod.map_apply, id_eq, PMF.pure_map, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind, dvsSampledRand, hof0, dvsSignWords, dvsSigWordDecoder.decode_enc, hsub,
    schnorrRespondBits_encScalar, hof, mul_one, hnil, PMF.bind_const, ← sub_eq_add_neg,
    sub_eq_zero]
  rw [show ((F.sampleExp n d).eval.bind fun r =>
      (F.sampleExp n d).eval.bind fun cSim =>
        PMF.pure (decide ((r : ZMod q) = (cSim : ZMod q)))) =
      μ.bind fun r => μ.bind fun cSim => PMF.pure (decide (r = cSim)) from by
    simp only [μ, PMF.bind_map, Function.comp_def]]
  simp only [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => congrArg (μ r * ·) ?_
  simp [PMF.pure_apply]

private theorem sampleExp_zero_sub_sum_sq_eq (n : ℕ) (d : F.Desc) (hq3 : 3 ≤ F.order d) :
    let q := F.order d
    let M := 2 ^ (n + (encNat q).length)
    let μ : PMF (ZMod q) := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)
    (μ 0).toReal - ∑ x : ZMod q, (μ x).toReal * (μ x).toReal =
      (((q - M % q) * (M / q) : ℕ) : ℝ) / (M : ℝ) ^ 2 := by
  intro q M μ
  have hqpos : 0 < q := (F.prime_order d).pos
  have : NeZero q := ⟨hqpos.ne'⟩
  have : NeZero M := ⟨pow_ne_zero _ two_ne_zero⟩
  have hmod_pos : 0 < M % q := Nat.pos_of_ne_zero fun h => by
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num)
      ((F.prime_order d).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
    omega
  have hμeq : μ = (PMF.uniformOfFintype (Fin M)).map fun x => (x.val : ZMod q) := by
    simp only [μ, PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.map_comp,
      Function.comp_def, ZMod.natCast_mod, M, q]
  have hμx (x : ZMod q) : (μ x).toReal =
      ((M / q + if x.val < M % q then 1 else 0 : ℕ) : ℝ) / M := by
    simpa [hμeq] using Probability.PMF.toReal_map_natCast_apply M q x
  have hμ0 : (μ 0).toReal = ((M / q + 1 : ℕ) : ℝ) / M := by simp [hμx, hmod_pos]
  have hcomb : (μ 0).toReal - ∑ x : ZMod q, (μ x).toReal * (μ x).toReal =
      ∑ x : ZMod q, (μ x).toReal * ((μ 0).toReal - (μ x).toReal) := by
    conv_lhs =>
      lhs
      rw [← one_mul (μ 0).toReal, ← Probability.PMF.sum_toReal μ, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  have hterm (x : ZMod q) : (μ x).toReal * ((μ 0).toReal - (μ x).toReal) =
      if M % q ≤ x.val then ((M / q : ℕ) : ℝ) / (M : ℝ) ^ 2 else 0 := by
    rw [hμx x, hμ0]
    by_cases hx : M % q ≤ x.val
    · simp only [hx, Nat.not_lt.mpr hx, ↓reduceIte, Nat.add_zero]
      push_cast
      ring
    · have hlt : x.val < M % q := Nat.lt_of_not_ge hx
      simp [hx, hlt]
  have hcard : (Finset.univ.filter (fun x : ZMod q => M % q ≤ x.val)).card = q - M % q := by
    refine (Finset.card_bij (fun (x : ZMod q) _ => (⟨x.val, ZMod.val_lt x⟩ : Fin q))
      (fun x hx => by simpa [Finset.mem_filter] using hx)
      (fun _ _ _ _ h => ZMod.val_injective q (congrArg Fin.val h))
      fun y hy => ⟨(y.val : ZMod q), ?_, Fin.ext (ZMod.val_cast_of_lt y.isLt)⟩).trans
      (Cslib.ForMathlib.Fin.card_filter_le_val (n := q) (M % q))
    simpa [Finset.mem_filter, ZMod.val_cast_of_lt y.isLt] using hy
  rw [hcomb]
  simp_rw [hterm]
  rw [← Finset.sum_filter (p := fun x : ZMod q => M % q ≤ x.val), Finset.sum_const, hcard,
    nsmul_eq_mul, mul_div_assoc', ← Nat.cast_mul, mul_comm (q - M % q)]

/-- **Exact `1`-signing-query non-transferability bias witness:** at fixed `skS = 1, skV = 1` and
deterministic all-zero RO replies `fun _ s => PMF.pure (fun _ => false, s)`,
`dvsOneSignZeroS1Distinguisher` achieves distinguishing advantage `((q - M % q) * (M / q)) / M ^ 2`
where `q := F.order d` and `M := 2 ^ (n + (encNat q).length)` (strictly `< 1 / (q * 2 ^ n)`). -/
theorem advantage_dvsNonTransfer_oneSignZeroS1_eq (n : ℕ) (d : F.Desc) (w : ℕ)
    (hq3 : 3 ≤ F.order d) :
    let q := F.order d
    let M := 2 ^ (n + (encNat q).length)
    Game.advantage
      (F.dvsNonTransferRealGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
        (dvsOneSignZeroS1Distinguisher w))
      (F.dvsNonTransferSimGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
        (dvsOneSignZeroS1Distinguisher w)) =
      (((q - M % q) * (M / q) : ℕ) : ℝ≥0) / (M : ℝ≥0) ^ 2 := by
  intro q M
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    F.dvsNonTransfer_oneSignZeroS1_real n d w, F.dvsNonTransfer_oneSignZeroS1_sim n d w]
  ennreal_to_real
  rw [abs_sub_comm, F.sampleExp_zero_sub_sum_sq_eq n d hq3, abs_of_nonneg (by positivity)]
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
  rfl

/-- **Non-zero `1`-signing-query bias witness:** for every prime-order group with `3 ≤ F.order d`
and every `n : ℕ`, `dvsOneSignZeroS1Distinguisher` at fixed `skS = 1, skV = 1` and the
deterministic all-zero RO reply `fun _ s => PMF.pure (fun _ => false, s)` achieves strictly
positive advantage (`((q - M % q) * (M / q)) / M ^ 2 > 0` by
`advantage_dvsNonTransfer_oneSignZeroS1_eq`), witnessing that exact `ε = 0` fails over arbitrary
handlers `reply` (`Θ_q(2⁻ⁿ)` scaling for fixed `q`). -/
theorem advantage_dvsNonTransfer_oneSignZeroS1_pos (n : ℕ) (d : F.Desc) (w : ℕ)
    (hq3 : 3 ≤ F.order d) :
    0 < Game.advantage
      (F.dvsNonTransferRealGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
        (dvsOneSignZeroS1Distinguisher w))
      (F.dvsNonTransferSimGame n d w 1 1 (fun _ s => PMF.pure (fun _ => false, s)) ()
        (dvsOneSignZeroS1Distinguisher w)) := by
  rw [F.advantage_dvsNonTransfer_oneSignZeroS1_eq n d w hq3]
  set q := F.order d
  set M := 2 ^ (n + (encNat q).length)
  have hprime := F.prime_order d
  have hmod_lt : M % q < q := Nat.mod_lt M hprime.pos
  have hq_lt_M : q < M := by
    have hsz : q < 2 ^ (encNat q).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.lt_size_self q
    exact hsz.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  have hdiv_pos : 0 < M / q := Nat.div_pos hq_lt_M.le hprime.pos
  have hnum_pos : 0 < (q - M % q) * (M / q) := Nat.mul_pos (Nat.sub_pos_of_lt hmod_lt) hdiv_pos
  have hM_pos : (0 : ℝ≥0) < M := by positivity
  exact div_pos (by exact_mod_cast hnum_pos) (pow_pos hM_pos 2)

end Cslib.Crypto.PrimeOrderGroupFamily
