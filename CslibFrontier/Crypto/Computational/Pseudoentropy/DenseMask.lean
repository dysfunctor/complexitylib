/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pseudoentropy.Basic
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Masking
public import CslibFrontier.Crypto.Computational.Pseudoentropy.SequenceLearner
import CslibFrontier.Crypto.Computational.Pseudoentropy.Seed
import CslibFrontier.Crypto.Computational.Pseudoentropy.Selection
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PolyTime

/-!
# Dense masks against uniform sequence tests

A pseudoentropy pair's prediction bound forces every efficient sequence test to admit a dense
soft mask with small distinguishing gap. Otherwise the concrete sequence learner constructs one
uniform strict PPT predictor violating that bound. The mask's nonzero probabilities have an
explicit inverse-polynomial lower bound, needed for the subsequent extraction estimate.

The density and repetition schedules are efficiently computable. The indexed theorem gives one
eventual threshold for every member of a polynomial-size family of tests and density numerators.
The density need only be valid and below the entropy threshold where the conclusion is used.
Neither the program nor its parameters are chosen separately at each input length.

## Main results

* `SamplablePair.exists_softMask_of_failProbability_gt`: pointwise soft-mask contrapositive at a
  fixed security parameter.
* `HasGapWithAdvice.eventually_exists_indexed_mask`: one threshold for all tests in an efficient
  family.
* `HasGapWithAdvice.eventually_exists_mask`: specialize to a single sequence test.

## References

* Thomas Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006, Section 5, Games 3--5 and the following prediction reduction.
  [Holenstein2006].
* Thomas Holenstein, *Key Agreement from Weak Bit Agreement*, STOC 2005, Section 2.2.
  [Holenstein2005].
  We use the clocked soft-mask implementation, with all sampling failures included.

Adapted from the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

public section

namespace Cslib.Crypto.Pseudoentropy.SamplablePair

open ProbComp Probability Probability.PMF BitString Boosting Filter Turing.MultiTapeTM

/-- Pointwise sequence-boosting soft-mask contrapositive: at a fixed parameter `n`, under
observation-length bound `hwidth` and candidate realization `hrealize` linking
`SequenceLearner.candidates` to `test`, if `SequenceLearner.predict` exceeds the explicit failure
budget `params.delta / 2 - 1 / params.predictionInverseTolerance + failureBound params inverseGap`,
then there exists a `δ`-dense soft mask over `pair.latentSample n` with explicit dyadic floor
and distinguishing advantage strictly below `dyadicSize count / inverseGap` against `test`. -/
theorem exists_softMask_of_failProbability_gt (pair : SamplablePair)
    {n count c d width numerator densityBound inverseGap : ℕ}
    {evaluate : List Bool → List Bool → Bool} {baseWord : List Bool}
    {test : List (List Bool × Bool) → ProbComp Bool}
    (hnum : 0 < numerator) (hnumBound : numerator ≤ dyadicSize densityBound)
    (hgap : 0 < inverseGap)
    (hwidth : ∀ value ∈ (pair.joint n).support, (pair.encode n value.1).length ≤ width)
    (hrealize : ∀ state (value : pair.Observation n × Bool), value ∈ (pair.joint n).support →
      ProbComp.eval ((fun code => evaluate code (pair.encode n value.1)) <$>
        SequenceLearner.candidates (signedPredict evaluate)
          ((fun x => (pair.encode n x.1, x.2)) <$> pair.latentSample n)
          baseWord count c d width
          (SequenceLearner.parameters n numerator densityBound inverseGap
            (SavedPrediction.codeBound baseWord.length count c d width + 1)) state) =
        ProbComp.eval (maskedSequencePredictor (pair.latentSample n)
          (fun value => pair.encode n value.1) Prod.snd
          (fun value => SequenceLearner.mask (signedPredict evaluate)
            (SequenceLearner.parameters n numerator densityBound inverseGap
              (SavedPrediction.codeBound baseWord.length count c d width + 1)) state
            (pair.encode n value.1, value.2))
          count test (pair.encode n value.1)))
    (hgt :
      let params := SequenceLearner.parameters n numerator densityBound inverseGap
        (SavedPrediction.codeBound baseWord.length count c d width + 1)
      params.delta / 2 - 1 / (params.predictionInverseTolerance : ℝ) +
        (SequenceLearner.failureBound params inverseGap : ℝ) <
        (ProbComp.eval (predictionExperiment (pair.latentSample n)
          (fun value => pair.encode n value.1) Prod.snd
          (SequenceLearner.predict evaluate
            ((fun x => (pair.encode n x.1, x.2)) <$> pair.latentSample n)
            baseWord count c d width inverseGap params)) false).toReal) :
    ∃ mask : pair.Observation n × Bool → ProbComp Bool,
      (numerator : ℝ) / dyadicSize densityBound ≤ Pr[pair.latentSample n >>= mask] ∧
      (∀ value, 0 < Pr[mask value] →
        1 / (dyadicSize (2 * inverseGap * dyadicSize densityBound) : ℝ) ≤
          Pr[mask value]) ∧
      (Game.advantage
        (ProbComp.eval (OracleComp.replicate count (pair.sample n) >>= test))
        (ProbComp.eval (OracleComp.replicate count (maskedSample (pair.latentSample n)
          (fun value => pair.encode n value.1) Prod.snd mask) >>= test)) : ℝ) <
        (dyadicSize count : ℝ) / inverseGap := by
  classical
  let := Fintype.ofFinite (pair.Observation n)
  let params := SequenceLearner.parameters n numerator densityBound inverseGap
    (SavedPrediction.codeBound baseWord.length count c d width + 1)
  have hvalid : params.Valid := ⟨hnum, hnumBound⟩
  let source : ProbComp (List Bool × Bool) :=
    (fun x : pair.Observation n × Bool => (pair.encode n x.1, x.2)) <$> pair.latentSample n
  have hsourceEq : ProbComp.eval source = ProbComp.eval (pair.sample n) := by
    simp only [source, ProbComp.eval_map, pair.eval_latentSample, pair.eval_sample]
  by_contra hnone
  have hdistinguish (state : State)
      (hdense : params.delta ≤ density (pair.joint n) params.rate
        (fun value => state.margin (fun code value =>
          signedPredict evaluate code (pair.encode n value.1)) Prod.snd value -
            state.threshold)) :
      (dyadicSize count : ℝ) / inverseGap ≤
        |Pr[OracleComp.replicate count source >>= test] -
          Pr[OracleComp.replicate count (maskedSample (pair.latentSample n)
            (fun value => pair.encode n value.1) Prod.snd (fun value =>
              SequenceLearner.mask (signedPredict evaluate) params state
                (pair.encode n value.1, value.2))) >>= test]| := by
    let mask : pair.Observation n × Bool → ProbComp Bool := fun value =>
      SequenceLearner.mask (signedPredict evaluate) params state
        (pair.encode n value.1, value.2)
    have hmass (value) (hpos : 0 < Pr[mask value]) :
        1 / (dyadicSize (2 * inverseGap * dyadicSize densityBound) : ℝ) ≤ Pr[mask value] :=
      inv_dyadicSize_le_eval_sampleDyadicCoin params.rateBound _ hpos
    have hdense' : (numerator : ℝ) / dyadicSize densityBound ≤
        Pr[pair.latentSample n >>= mask] := by
      change params.delta ≤ _
      simpa only [mask, SequenceLearner.mask, ProbComp.eval_bind, pair.eval_latentSample,
        Boosting.sampleWeight_density, Parameters.rate, Parameters.inverseRate, Nat.cast_one,
        one_div, State.margin, State.votes] using hdense
    have hle := le_of_not_gt fun hlt => hnone ⟨mask, hdense', hmass, hlt⟩
    simpa only [Game.coe_advantage, Game.coe_succProbability, ProbComp.eval_bind,
      ProbComp.eval_replicate_congr hsourceEq count] using hle
  have hprediction := SequenceLearner.predict_error (pair.latentSample n)
    (fun value => pair.encode n value.1) Prod.snd evaluate baseWord
    count c d width inverseGap params test hvalid hgap
    (SequenceLearner.parameters_gamma_le _ _ _ _ _ hvalid hgap)
    (by simpa only [pair.eval_latentSample] using hwidth) le_rfl
    (fun state value hvalue => hrealize state value
      (by simpa only [pair.eval_latentSample] using hvalue))
    (by simpa only [source, pair.eval_latentSample] using hdistinguish)
  simp only [predictionExperiment, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    at hprediction hgt
  exact (not_lt_of_ge hprediction) hgt

/-- All advised tests in a uniformly efficient polynomial-size family eventually admit dense soft
masks with small distinguishing gap whenever their density is valid. The common eventual threshold
allows arbitrary choices of index in the proof without supplying that choice to the program. -/
theorem HasGapWithAdvice.eventually_exists_indexed_mask {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (test : ℕ × List Bool → ℕ → List (List Bool × Bool) → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary)
      encLabeledSamples) encBool
        (fun ((a, i), samples) => test a i samples))
    {candidates count densityBound inverseGap : ℕ → ℕ} {numerator : ℕ → ℕ → ℕ}
    (hcandidates : ComputableInPolyTime candidates encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hnumerator : ComputableInPolyTime (fun input => numerator input.1 input.2)
      (encProd encUnary encUnary) encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary)
    (hgap : ∀ n, 0 < inverseGap n) :
    ∀ᶠ n in atTop, ∀ i < candidates n,
      0 < numerator n i → numerator n i ≤ dyadicSize (densityBound n) →
      (numerator n i : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n →
      ∃ mask : pair.Observation n × Bool → ProbComp Bool,
        (numerator n i : ℝ) / dyadicSize (densityBound n) ≤
          Pr[pair.latentSample n >>= mask] ∧
        (∀ value, 0 < Pr[mask value] →
          1 / (dyadicSize (2 * inverseGap n * dyadicSize (densityBound n)) : ℝ) ≤
            Pr[mask value]) ∧
        (Game.advantage
          (ProbComp.eval
            (OracleComp.replicate (count n) (pair.sample n) >>= test (n, advice n) i))
          (ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
            (fun value => pair.encode n value.1) Prod.snd mask) >>= test (n, advice n) i)) : ℝ) <
              (dyadicSize (count n) : ℝ) / inverseGap n := by
  let source : ℕ → ProbComp (List Bool × Bool) := fun n => (fun value : pair.Observation n × Bool =>
    (pair.encode n value.1, value.2)) <$> pair.latentSample n
  have hsource : IsPPTOn encUnary (encProd encBits encBool) source :=
    pair.efficient.congr fun n => by
      simp only [source, pair.eval_sample, ProbComp.eval_map, pair.eval_latentSample]
  obtain ⟨width, hwidth, hwidthBound⟩ := pair.exists_observationBound
  obtain ⟨c, d, evaluate, hevaluate, hrealize⟩ :=
    SequenceLearner.exists_evaluator
      (test := fun input : (ℕ × List Bool) × ℕ => test input.1 input.2) htest
  let base := encProd (encProd encUnary encBits) encUnary
  let params := fun (a : ℕ × List Bool) (i : ℕ) =>
    SequenceLearner.parameters a.1 (numerator a.1 i) (densityBound a.1) (inverseGap a.1)
      (SavedPrediction.codeBound (base (a, i)).length (count a.1) c d (width a.1) + 1)
  have hparams : ComputableInPolyTime (fun input : (ℕ × List Bool) × ℕ =>
      params input.1 input.2) base Parameters.encoding :=
    SequenceLearner.isPolyTime_parameters (by polytime) (by polytime) (by polytime) (by polytime)
      ((SavedPrediction.isPolyTime_codeBound c d
        (ComputableInPolyTime.encoding_length base)
        (by polytime) (by polytime)).unary_add' (.const 1))
  have hrate : ComputableInPolyTime (fun n => (params (n, []) 0).rateBound)
      encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' hinverseGap).unary_mul'
      (hdensity.trans .unary_dyadicSize)
  let adversary := fun (a : ℕ × List Bool) (i : ℕ) (observation : List Bool) =>
    SequenceLearner.predict evaluate (source a.1) (base (a, i)) (count a.1) c d (width a.1)
      (inverseGap a.1) (params a i) observation
  have hadversary : IsPPTOn (encProd base encBits) encBool
      (fun input => adversary input.1.1 input.1.2 input.2) :=
    SequenceLearner.isPPTOn_predict c d hevaluate (hsource.preprocess (by polytime))
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have htolerance : ComputableInPolyTime
      (fun n => 4 * (params (n, []) 0).predictionInverseTolerance) encUnary encUnary :=
    (ComputableInPolyTime.const 4).unary_mul'
      (((ComputableInPolyTime.const 128).unary_mul'
        (hrate.trans .unary_dyadicSize)).unary_mul'
        ((hdensity.trans .unary_dyadicSize).trans (.unary_pow 2)))
  have hhard := hpair.eventually_indexed_error_ge adversary hadversary hcandidates
    htolerance
    (fun n => Nat.mul_pos (by decide) (params (n, []) 0).predictionInverseTolerance_pos)
  have hsmall := SequenceLearner.failureBound_eventually_le (params := fun n => params (n, []) 0)
    (inverseGap := inverseGap) (by change PolynomiallyBounded id; exact .id)
    hdensity.polynomiallyBounded hrate.polynomiallyBounded
    hinverseGap.polynomiallyBounded (fun _ => le_rfl)
  filter_upwards [hsmall, hhard] with n hsmall hhard
  intro i hi hnum hnumBound hthreshold
  specialize hhard i hi
  have hlaw : ProbComp.eval (predictionGame pair.sample (fun n => adversary (n, advice n) i) n) =
      ProbComp.eval (do
        let value ← pair.latentSample n
        (fun answer => answer == value.2) <$>
          adversary (n, advice n) i (pair.encode n value.1)) := by
    simp only [pmf_norm, predictionGame, predictionExperiment, pair.eval_sample,
      pair.eval_latentSample]
    rfl
  rw [hlaw] at hhard
  have hgt :
      (params (n, advice n) i).delta / 2 -
          1 / ((params (n, advice n) i).predictionInverseTolerance : ℝ) +
          (SequenceLearner.failureBound (params (n, advice n) i) (inverseGap n) : ℝ) <
        (ProbComp.eval (predictionExperiment (pair.latentSample n)
          (fun value => pair.encode n value.1) Prod.snd
          (adversary (n, advice n) i)) false).toReal := by
    change (PMF.conditionalEntropy (pair.joint n) + gap n) / 2 ≤ _ +
      1 / ↑(4 * (params (n, advice n) i).predictionInverseTolerance) at hhard
    change (params (n, advice n) i).delta ≤ _ at hthreshold
    change (SequenceLearner.failureBound (params (n, advice n) i) (inverseGap n) : ℝ) ≤
      1 / (2 * ((params (n, advice n) i).predictionInverseTolerance : ℝ)) at hsmall
    simp only [Nat.cast_mul, Nat.cast_ofNat, one_div, mul_inv_rev, predictionExperiment,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map, Function.comp_def]
      at hhard hsmall ⊢
    have hinv_pos : (0 : ℝ) < ((params (n, advice n) i).predictionInverseTolerance : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (params (n, advice n) i).predictionInverseTolerance_pos)
    linarith
  have hwidth_n : ∀ value ∈ (pair.joint n).support, (pair.encode n value.1).length ≤ width n :=
    fun value hvalue =>
      hwidthBound n value.1 ((PMF.mem_support_map_iff _ _ _).mpr ⟨value, hvalue, rfl⟩)
  exact pair.exists_softMask_of_failProbability_gt hnum hnumBound (hgap n) hwidth_n
    (fun state value hvalue => hrealize ((n, advice n), i) (pair.latentSample n)
      (fun value => pair.encode n value.1) Prod.snd (count n) (width n)
      (params (n, advice n) i) state (pair.encode n value.1) (hwidth_n value hvalue))
    hgt

/-- Every advised sequence test eventually admits a dense soft mask with small distinguishing gap.
The mask may depend on the test, advice and parameter; its positive probabilities are uniformly
bounded below by the configured dyadic rate. The statement exposes no boosting state. -/
theorem HasGapWithAdvice.eventually_exists_mask {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (test : ℕ × List Bool → List (List Bool × Bool) → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd encUnary encBits) encLabeledSamples) encBool
        (fun input => test input.1 input.2))
    {count numerator densityBound inverseGap : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hnumerator : ComputableInPolyTime numerator encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary)
    (hgap : ∀ n, 0 < inverseGap n) :
    ∀ᶠ n in atTop, 0 < numerator n → numerator n ≤ dyadicSize (densityBound n) →
      (numerator n : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n →
      ∃ mask : pair.Observation n × Bool → ProbComp Bool,
        (numerator n : ℝ) / dyadicSize (densityBound n) ≤
          Pr[pair.latentSample n >>= mask] ∧
        (∀ value, 0 < Pr[mask value] →
          1 / (dyadicSize (2 * inverseGap n * dyadicSize (densityBound n)) : ℝ) ≤
            Pr[mask value]) ∧
        (Game.advantage
          (ProbComp.eval
            (OracleComp.replicate (count n) (pair.sample n) >>= test (n, advice n)))
          (ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
            (fun value => pair.encode n value.1) Prod.snd mask) >>= test (n, advice n))) : ℝ) <
              (dyadicSize (count n) : ℝ) / inverseGap n := by
  have h := hpair.eventually_exists_indexed_mask (fun a _ => test a)
    (htest.preprocess
      (prepare := fun p : ((ℕ × List Bool) × ℕ) × List (List Bool × Bool) => (p.1.1, p.2))
      (by polytime))
    (candidates := fun _ => 1) (numerator := fun n _ => numerator n)
    (.const 1) hcount (by polytime) hdensity hinverseGap hgap
  filter_upwards [h] with n hn
  exact hn 0 (by decide)

end Cslib.Crypto.Pseudoentropy.SamplablePair
