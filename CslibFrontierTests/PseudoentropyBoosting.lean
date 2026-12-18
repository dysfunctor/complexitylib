/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Concrete
import CslibFrontier.Crypto.Computational.Pseudoentropy.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Sampled boosting clients

The stored description can predict differently from the learner's full output. A concrete
learner satisfies the truncated correlation contract and gives a nontrivial final error bound.
Resource certificates also cover invalid density parameters and different input encodings.
-/

namespace CslibFrontierTests.PseudoentropyBoosting

open Cslib Cslib.Probability Cslib.Crypto.Pseudoentropy.Boosting Cslib.BitString
  Turing.MultiTapeTM

private def parameters : Parameters := ⟨11, 1, 0, 0, 1⟩

private theorem valid : parameters.Valid := by
  norm_num [Parameters.Valid, parameters, Parameters.denominator, dyadicSize]

-- Truncation is semantically significant, including the zero-length case.
example : (State.initial.add 1 [true, false, false]).predictors = [[true]] ∧
    listStrictMajority [true, false, false] = false ∧ listStrictMajority [true] = true ∧
    (State.initial.add 0 [true]).predictors = [[]] := by decide

-- Encoded words match the former right-nested tuple encodings.
example (state : State) :
    State.encoding state =
      encProd encBool (encProd encUnary (encList encBits))
        (state.stopped, state.threshold, state.predictors) := rfl

example (params : Parameters) :
    Parameters.encoding params =
      encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        (params.confidence, params.densityNumerator, params.densityBound,
          params.rateBound, params.codeBound) := rfl

example : (State.encoding ((State.initial.shift true).add 2 [true, false, true])).length =
    1 * (2 * 2 + 3) + 4 := by decide

private theorem goodPredictor (state : State) :
    State.GoodPredictor (PMF.pure ()) (fun code _ => listStrictMajority code) (fun _ => true)
      parameters state [true, false, false] := by
  simp [State.GoodPredictor, parameters, Parameters.gamma, Parameters.rate, Parameters.delta,
    Parameters.inverseRate, Parameters.denominator, dyadicSize, density, signedVote,
    listStrictMajority]

-- Check the generic law before specializing the clock, keeping its proof opaque to the kernel.
private theorem perfectLearner_sound (params : Parameters) (hvalid : params.Valid)
    (hgood : ∀ state, State.GoodPredictor (PMF.pure ())
      (fun code _ => listStrictMajority code) (fun _ => true) params state [true, false, false]) :
    ((ProbComp.eval (run (fun code _ => listStrictMajority code)
      ((fun _ : Unit => ([], true)) <$> pure ())
      (fun _ => pure [true, false, false]) params)).toOuterMeasure
      {state | ¬ State.Successful (ProbComp.eval (pure () : ProbComp Unit))
        (fun code _ => listStrictMajority code) (fun _ => true) params state}).toReal ≤
        params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + 0) :=
  run_sound (pure ()) (fun _ => []) (fun _ => true)
    (fun code _ => listStrictMajority code) (fun _ => pure [true, false, false]) params
    hvalid (error := 0) (by rfl) (by
      intro state _
      simp [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, hgood])

-- A real learner discharges the analytic contract; the resulting error bound is below one.
example : ((ProbComp.eval (run (fun code _ => listStrictMajority code)
      ((fun _ : Unit => ([], true)) <$> pure ())
      (fun _ => pure [true, false, false]) parameters)).toOuterMeasure
      {state | ¬ State.Successful (ProbComp.eval (pure () : ProbComp Unit))
        (fun code _ => listStrictMajority code) (fun _ => true) parameters state}).toReal ≤
        1 / 8 := by
  exact (perfectLearner_sound parameters valid goodPredictor).trans (by
    norm_num [parameters, Parameters.clock, Parameters.inverseRate,
      Parameters.denominator, dyadicSize])

-- The storage invariant needs neither valid tests nor a correct learner.
example :
    ∀ state ∈ (ProbComp.eval (run (fun _ _ => false) (pure ([], true))
      (fun _ => pure (List.replicate (parameters.codeBound + 10) true)) parameters)).support,
      State.Bounded parameters.clock parameters.codeBound state :=
  run_bounded _ _ _ parameters

example : ComputableInPolyTime
    (fun word : List Bool => (⟨false, word.length, [word]⟩ : State)) encBits State.encoding := by
  polytime

example : ComputableInPolyTime
    (fun word : List Bool => ({ State.initial with predictors := [word] }).threshold)
    (encList encBool) encUnary := by fun_prop

example : ComputableInPolyTime
    (fun word : List Bool => (⟨word.length, 1, word.length, 0, word.length + 1⟩ : Parameters))
    encBits Parameters.encoding := by polytime

example : ComputableInPolyTime
    (fun p : Parameters × State => p.1.confidence + p.2.threshold)
    (encProd Parameters.encoding State.encoding) encUnary := by fun_prop

-- These are the same functional loop with different input encodings and parameter spellings.
example : IsPPTOn encBits State.encoding (fun word =>
    run (fun code observation => listStrictMajority (code ++ observation)) (pure (word, true))
      (fun state => pure (word.take (state.threshold + 1)))
      { confidence := word.length + 1, densityNumerator := 0, densityBound := 0,
        rateBound := 0, codeBound := word.length }) := by ppt

example : IsPPTOn (encList encBool) State.encoding (fun word => do
    let params : Parameters := ⟨word.length + 1, 0, 0, 0, word.length⟩
    run (fun code observation => listStrictMajority (code ++ observation)) (pure (word, true))
      (fun state => do return word.take (state.threshold + 1)) params) := by ppt

-- Unknown parameter computation must remain an explicit obligation.
example (params : List Bool → Parameters)
    (hparams : ComputableInPolyTime params encBits Parameters.encoding) :
    ComputableInPolyTime (fun word => (params word).codeBound) encBits encUnary := by
  fail_if_success (clear hparams; fun_prop)
  fun_prop

section ConcreteBounds

private def concreteTrainParams : Parameters := ⟨40, 1, 0, 0, 1⟩

private theorem concreteTrainParams_lt_half_delta :
    (boostingConcreteError concreteTrainParams 0 : ℝ) < concreteTrainParams.delta / 2 ∧
      concreteTrainParams.Valid := by
  have hvalid : concreteTrainParams.Valid := by
    norm_num [Parameters.Valid, concreteTrainParams, Parameters.denominator, dyadicSize]
  have hlog : Nat.log 2 131072 ≤ 17 := by decide
  have hbound :
      (2 * concreteTrainParams.clock + dyadicSize concreteTrainParams.predictionGridBound + 1) *
        concreteTrainParams.predictionInverseTolerance < 2 ^ concreteTrainParams.confidence := by
    dsimp only [concreteTrainParams, Parameters.clock, Parameters.predictionGridBound,
      Parameters.predictionInverseTolerance, Parameters.inverseRate, Parameters.denominator,
      dyadicSize]
    norm_num
    have hpow : 2 ^ (Nat.log 2 131072 + 1) ≤ 2 ^ 18 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hlog)
    omega
  have hlt :
      ((2 * concreteTrainParams.clock +
          dyadicSize concreteTrainParams.predictionGridBound + 1 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ concreteTrainParams.confidence <
        1 / (concreteTrainParams.predictionInverseTolerance : ℝ) := by
    have hT : (0 : ℝ) < concreteTrainParams.predictionInverseTolerance :=
      Nat.cast_pos.mpr (by decide)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ concreteTrainParams.confidence := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_div_iff₀ h2 hT]
    exact_mod_cast hbound
  rw [coe_boostingConcreteError hvalid le_rfl]
  refine ⟨?_, hvalid⟩
  push_cast at hlt
  linarith only [hlt]

-- Concrete `< δ / 2` and `< 1` regime certificate for `boostingConcreteError`.
example :
    (boostingConcreteError concreteTrainParams 0 : ℝ) < concreteTrainParams.delta / 2 ∧
      boostingConcreteError concreteTrainParams 0 < 1 := by
  obtain ⟨hhalf, hvalid⟩ := concreteTrainParams_lt_half_delta
  refine ⟨hhalf, ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  exact hhalf.trans_le (by linarith [hvalid.delta_le_one])

-- Concrete `SamplablePair` and finite-control non-vacuity checks for weak-learner failure,
-- non-vacuous `< 1`-advantage soft-mask extraction, asymptotic `HasGap`, and tightness refutations.
private noncomputable def fairBitPair : Crypto.Pseudoentropy.SamplablePair where
  Observation := fun _ => Unit
  encode := fun _ => ⟨fun _ => [], fun _ _ _ => rfl⟩
  joint := fun _ => (ProbComp.eval (ProbComp.uniform Bool)).map (fun b => ((), b))
  sample := fairBitSource
  efficient := by
    unfold fairBitSource
    realize_ppt
  eval_sample := fun _ => by
    simp only [fairBitSource, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    rfl

private theorem succWithin_fairBitSource :
    Crypto.Game.SuccWithin
      (fun A m => ProbComp.eval (Crypto.Pseudoentropy.predictionGame fairBitSource A m))
      Crypto.WithinDistinguisherControl (fun _ _ => 1 / 2) := by
  intro n _ A _
  rw [succProbability_predictionGame_fairBitSource]

example :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∃ state : State,
        concreteTrainParams.delta ≤
          density (ProbComp.eval (ProbComp.uniform Bool)) concreteTrainParams.rate
            (fun x => state.margin (fun code _ => code.headD false) (fun b => b) x -
              state.threshold) ∧
        (0 : ℝ) < ((ProbComp.eval (pure [false] : ProbComp (List Bool))).toOuterMeasure
          {code | ¬ State.GoodPredictor (ProbComp.eval (ProbComp.uniform Bool))
            (fun code _ => code.headD false) (fun b => b)
            concreteTrainParams state code}).toReal := by
  obtain ⟨B, hB, hfail⟩ := weakLearner_fails_of_succWithin
    (fun _ => ProbComp.uniform Bool) (fun _ _ => []) (fun _ b => b)
    (fun code _ => code.headD false) (fun _ _ => pure [false]) (fun _ => concreteTrainParams)
    (by polytime) fairBitPair.efficient (by realize_ppt) (by polytime)
  obtain ⟨hhalf, hvalid⟩ := concreteTrainParams_lt_half_delta
  have hdelta : concreteTrainParams.delta = 1 / 2 := by
    norm_num [concreteTrainParams, Parameters.delta, Parameters.denominator, dyadicSize]
  have hmargin :
      (boostingConcreteError concreteTrainParams 0 : ℝ) < 1 - ((1 / 2 : NNReal) : ℝ) := by
    rw [hdelta] at hhalf
    norm_num
    linarith only [hhalf]
  exact ⟨B, hB, hfail succWithin_fairBitSource 0 hvalid hmargin⟩

example :
    ∃ mask : fairBitPair.Observation 50 × Bool → ProbComp Bool,
      (1 : ℝ) / dyadicSize 0 ≤ Pr[fairBitPair.latentSample 50 >>= mask] ∧
      (∀ value, 0 < Pr[mask value] →
        1 / (dyadicSize (2 * 4 * dyadicSize 0) : ℝ) ≤ Pr[mask value]) ∧
      (Crypto.Game.advantage
        (ProbComp.eval (OracleComp.replicate 1 (fairBitPair.sample 50) >>=
          fun samples => pure (samples.headD ([], false)).2))
        (ProbComp.eval (OracleComp.replicate 1 (Crypto.Pseudoentropy.maskedSample
          (fairBitPair.latentSample 50) (fun value => fairBitPair.encode 50 value.1) Prod.snd
          mask) >>= fun samples => pure (samples.headD ([], false)).2)) : ℝ) <
        (dyadicSize 1 : ℝ) / 4 ∧
      (dyadicSize 1 : ℝ) / 4 < 1 := by
  obtain ⟨B, _, hfn⟩ := Crypto.Pseudoentropy.exists_controlProfile_softMask_of_succWithin
    (pair := fairBitPair)
    (fun _ samples => pure (samples.headD ([], false)).2) (by ppt)
    (count := fun _ => 1) (numerator := fun _ => 1) (densityBound := fun _ => 0)
    (inverseGap := fun _ => 4)
    (by polytime) (by polytime) (by polytime) (by polytime)
  let params := Crypto.Pseudoentropy.SequenceLearner.parameters 50 1 0 4 0
  have hvalid : params.Valid := by
    norm_num [params, Parameters.Valid, Crypto.Pseudoentropy.SequenceLearner.parameters,
      Parameters.denominator, dyadicSize]
  have hlog16 : Nat.log 2 16 = 4 := by decide
  have hlog29 : Nat.log 2 536870912 = 29 := by decide
  have hfail : (Crypto.Pseudoentropy.SequenceLearner.failureBound params 4 : ℝ) <
      1 / (params.predictionInverseTolerance : ℝ) := by
    have hbound : (params.clock * ((params.confidence + 1) * (4 * 4) ^ 2 + 3) +
        dyadicSize params.predictionGridBound + 1) * params.predictionInverseTolerance <
        2 ^ params.confidence := by
      dsimp only [params, Crypto.Pseudoentropy.SequenceLearner.parameters, Parameters.clock,
        Parameters.predictionGridBound, Parameters.predictionInverseTolerance,
        Parameters.inverseRate, Parameters.denominator, dyadicSize]
      norm_num
      rw [hlog16]
      norm_num [dyadicSize]
      rw [hlog29]
      decide
    have hT : (0 : ℝ) < params.predictionInverseTolerance :=
      Nat.cast_pos.mpr (by decide)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ params.confidence := by positivity
    have hlt :
        ((params.clock * ((params.confidence + 1) * (4 * 4) ^ 2 + 3) +
            dyadicSize params.predictionGridBound + 1 : ℕ) : ℝ) / (2 : ℝ) ^ params.confidence <
          1 / (params.predictionInverseTolerance : ℝ) := by
      rw [div_lt_div_iff₀ h2 hT, one_mul]
      exact_mod_cast hbound
    simpa only [Crypto.Pseudoentropy.SequenceLearner.failureBound, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      one_div, inv_pow, ← div_eq_mul_inv] using hlt
  have hdelta : params.delta = 1 / 2 := by
    norm_num [params, Crypto.Pseudoentropy.SequenceLearner.parameters, Parameters.delta,
      Parameters.denominator, dyadicSize]
  have hmargin : (sequenceBoostingConcreteError params 4 : ℝ) < 1 - ((1 / 2 : NNReal) : ℝ) := by
    rw [coe_sequenceBoostingConcreteError hvalid 4, hdelta]
    rw [one_div] at hfail
    norm_num
    linarith only [hfail]
  have hlt_one : (dyadicSize 1 : ℝ) / 4 < 1 := by
    norm_num [dyadicSize]
  obtain ⟨mask, hdense, hmass, hadv⟩ := hfn succWithin_fairBitSource 50 (by decide) one_pos
    (by decide) hmargin
  exact ⟨mask, hdense, hmass, hadv, hlt_one⟩

example : fairBitPair.HasGap (fun _ => 0) :=
  Crypto.Pseudoentropy.hasGap_of_succWithin_predictionGame succWithin_fairBitSource fun _ _ =>
    Filter.Eventually.of_forall fun n => by
      have hcard : PMF.conditionalEntropy (fairBitPair.joint n) ≤ 1 := by
        simpa [Real.logb_self_eq_one] using
          PMF.conditionalEntropy_le_log_card (fairBitPair.joint n)
      norm_num
      linarith only [hcard]

end ConcreteBounds

end CslibFrontierTests.PseudoentropyBoosting
