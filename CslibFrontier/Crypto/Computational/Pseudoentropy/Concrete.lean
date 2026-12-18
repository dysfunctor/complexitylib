/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Concrete
public import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
public import CslibFrontier.Crypto.Computational.Pseudoentropy.HashPair
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Pseudoentropy.DenseMask
import CslibFrontier.Crypto.Computational.Pseudoentropy.Seed
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Game-Based Bounds for Pseudoentropy Extraction and Prediction

Concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` theorems for the pseudoentropy
extraction and matrix-hash prediction-to-inversion constructions in `Pseudoentropy/`:

* **Repeated Leftover Hash Lemma (`Pseudoentropy.RepeatedExtraction`):**
  `indistinguishableWithin_extractLabels` states the finite Chernoff + leftover hash distinguishing
  bound `2 * exp(-2 s² / (k b²)) + √(2^m · 2 · 2^{-(k δ - s)}) / 2` directly in terms of
  `Game.IndistinguishableWithin` over arbitrary `(Resource, Within)`; and
  `constLabelDistinguisher` / `not_indistinguishableWithin_extractLabels_of_deterministic` give a
  sharp `1 - (2⁻¹)^m` distinguishing attack when the source emits a constant
  observation-independent label `labelFn n`.
* **Holenstein Lemma 4 Prediction-to-Inversion Barrier (`Pseudoentropy.HashPair`):**
  `not_succWithin_inversionExperiment_of_matrixPrediction` converts any `MatrixPredictor` beating
  the entropy threshold `1 - H(b | x) - 1 / count` into a concrete `Game.SuccWithin` inversion
  lower bound.
* **Finite-Control Soft-Mask and `HasGap` Bridges (`Pseudoentropy.DenseMask`):**
  `exists_controlProfile_softMask_of_succWithin` extracts a `ControlProfile` `B` from `IsPPTOn`
  (quantified before `{εSucc}`, without an explicit `ControlProfile → ControlProfile` map;
  `#4088`, `#5285`) yielding pointwise soft masks without `Eventually` or advice, and
  `hasGap_of_succWithin_predictionGame` recovers `SamplablePair.HasGap` from
  `WithinDistinguisherControl` bounds.

Asymptotic hardness statements are not recovered over transition-only time bounds because explicit
halting schedules omit machine description-size budgets (`#4088`, `#5285`); finite-control
`ControlTime.ControlProfile` bounds address this for `WithinDistinguisherControl`.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.extractLabelsRealGame`,
  `Cslib.Crypto.Pseudoentropy.extractLabelsIdealGame`: concrete real and ideal repeated extraction
  games over `ProbComp`.
* `Cslib.Crypto.Pseudoentropy.constLabelDistinguisher`: deterministic-label distinguisher testing
  against the replicated label hash.

## Main results

* `Cslib.Crypto.Pseudoentropy.indistinguishableWithin_extractLabels`: finite Chernoff + Leftover
  Hash Lemma bound in `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Pseudoentropy.not_indistinguishableWithin_extractLabels_of_deterministic`:
  `1 - (2⁻¹)^m` constant-label distinguishing attack.
* `Cslib.Crypto.Pseudoentropy.not_succWithin_inversionExperiment_of_matrixPrediction`: finite
  Holenstein Lemma 4 inversion lower-bound refutation.
* `Cslib.Crypto.Pseudoentropy.exists_controlProfile_softMask_of_succWithin`: existential
  finite-control soft-mask theorem (without `Eventually` or advice).
* `Cslib.Crypto.Pseudoentropy.hasGap_of_succWithin_predictionGame`: asymptotic
  `SamplablePair.HasGap` recovery from `WithinDistinguisherControl` `Game.SuccWithin` bounds.

## References

* [T. Holenstein, *Key Agreement from Weak Bit Agreement*, STOC 2005][Holenstein2005], Section 2.2.
* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for Any
  Hardness*][Holenstein2006], Sections 3.3, 4 (Lemma 4), and 5.
-/

public section

namespace Cslib.Crypto.Pseudoentropy

open Probability Probability.PMF BitString
open scoped NNReal ENNReal

section RepeatedExtractionConcrete

/-- Concrete real-world repeated label extraction game running a Boolean test `test n` on the
observations, public hash seed, and hashed output digest. -/
@[expose] noncomputable def extractLabelsRealGame {Observation Label Seed : ℕ → Type}
    (source : ∀ n, ProbComp (Observation n × Label n)) (count outputBits : ℕ → ℕ)
    (seed : ∀ n, ProbComp (Seed n)) (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n))
    (test : ∀ n, ExtractionOutput (List (Observation n)) (Seed n) (BitString (outputBits n)) → Game)
    (n : ℕ) : Game :=
  (ProbComp.eval (extractLabelsReal (source n) (count n) (seed n) (hash n))).bind (test n)

/-- Concrete ideal-world repeated label extraction game preserving public observations and seed
while replacing the hash digest with uniform bits. -/
@[expose] noncomputable def extractLabelsIdealGame {Observation Label Seed : ℕ → Type}
    (source : ∀ n, ProbComp (Observation n × Label n)) (count outputBits : ℕ → ℕ)
    (seed : ∀ n, ProbComp (Seed n))
    (test : ∀ n, ExtractionOutput (List (Observation n)) (Seed n) (BitString (outputBits n)) → Game)
    (n : ℕ) : Game :=
  (extractLabelsIdeal (Output := BitString (outputBits n))
    (Prod.fst <$> source n) (count n) (seed n)).bind (test n)

/-- Finite concrete Leftover Hash Lemma (`Game.IndistinguishableWithin`) for positive repetition
count `count n > 0`, positive pointwise self-information upper bound `infoBits n > 0` (point masses
`≥ 2 ^ (-infoBits n)` on supported pairs, matching `informationBits` in
`Pseudoentropy.RepeatedExtraction`), conditional entropy lower bound `δ n`, concentration slack
`slack n ≥ 0`, and output length `outputBits n`, holding over arbitrary `(Resource, Within)`. -/
theorem indistinguishableWithin_extractLabels {Resource : Type*}
    {Observation Label Seed : ℕ → Type}
    [∀ n, Finite (Observation n)] [∀ n, Finite (Label n)] [∀ n, Finite (Seed n)]
    (source : ∀ n, ProbComp (Observation n × Label n))
    (count infoBits outputBits : ℕ → ℕ) (δ slack : ℕ → ℝ)
    (hcount : ∀ n, 0 < count n) (hinfo : ∀ n, 0 < infoBits n)
    (hmass : ∀ n value, value ∈ (ProbComp.eval (source n)).support →
      (2 : ℝ) ^ (-(infoBits n : ℝ)) ≤ (ProbComp.eval (source n) value).toReal)
    (seed : ∀ n, ProbComp (Seed n))
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n))
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (seed n))
      (fun key (values : Fin (count n) → Label n) => hash n key (List.ofFn values)))
    (hentropy : ∀ n, δ n ≤ conditionalEntropy (ProbComp.eval (source n)))
    (hslack : ∀ n, 0 ≤ slack n)
    (Within : ℕ → Resource →
      (∀ n, ExtractionOutput (List (Observation n)) (Seed n) (BitString (outputBits n)) → Game) →
        Prop) :
    Game.IndistinguishableWithin
      (extractLabelsRealGame source count outputBits seed hash)
      (extractLabelsIdealGame source count outputBits seed) Within
      (fun n _ => Real.toNNReal
        (2 * Real.exp (-2 * (slack n) ^ 2 / (count n * (infoBits n : ℝ) ^ 2)) +
          Real.sqrt ((2 ^ outputBits n : ℝ) *
            (2 * (2 : ℝ) ^ (-(count n * δ n - slack n)))) / 2)) := by
  intro n _ test _
  have h := extractLabels_dist_bind_le (source n) (count n) (infoBits n) (hcount n) (hinfo n)
    (hmass n) (seed n) (hash n) (hhash n) (hentropy n) (hslack n) (test n)
  have hcard : (Fintype.card (BitString (outputBits n)) : ℝ) = (2 : ℝ) ^ outputBits n := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hcard] at h
  exact Game.closeTo_iff_advantage_le.mp (closeTo_of_dist_le (h.trans (Real.le_coe_toNNReal _)))

/-- Deterministic-label distinguisher checking whether the extracted digest equals
`hash n key (List.replicate (count n) (labelFn n))`. -/
@[expose] noncomputable def constLabelDistinguisher {Observation Label Seed : ℕ → Type}
    (count outputBits : ℕ → ℕ) (labelFn : ∀ n, Label n)
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n)) :
    ∀ n, ExtractionOutput (List (Observation n)) (Seed n) (BitString (outputBits n)) → Game :=
  fun n { seed := key, digest := digest, .. } =>
    PMF.pure (decide (digest = hash n key (List.replicate (count n) (labelFn n))))

private theorem constLabelDistinguisher_real_eq_one {Observation Label Seed : ℕ → Type}
    (obsSource : ∀ n, ProbComp (Observation n)) (labelFn : ∀ n, Label n)
    (count outputBits : ℕ → ℕ) (seed : ∀ n, ProbComp (Seed n))
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n)) (n : ℕ) :
    extractLabelsRealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed hash
        (constLabelDistinguisher count outputBits labelFn hash) n = PMF.pure true := by
  simp only [pmf_norm, extractLabelsRealGame, extractLabelsReal, extractLabels,
    constLabelDistinguisher, OracleComp.replicate_map]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun xs hxs => ?_).trans
    (PMF.bind_const _ _)
  have hlen : xs.length = count n := ((ProbComp.mem_support_replicate_iff _ _ _).mp hxs).1
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key _ => ?_).trans
    (PMF.bind_const _ _)
  have hmap : (List.map (fun obs => (obs, labelFn n)) xs).map Prod.snd =
      List.replicate (count n) (labelFn n) := by
    simp only [List.map_map, Function.comp_def, List.map_const', hlen]
  simp only [hmap, decide_true]

private theorem constLabelDistinguisher_ideal_succProbability {Observation Label Seed : ℕ → Type}
    (obsSource : ∀ n, ProbComp (Observation n)) (labelFn : ∀ n, Label n)
    (count outputBits : ℕ → ℕ) (seed : ∀ n, ProbComp (Seed n))
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n)) (n : ℕ) :
    Game.succProbability
      (extractLabelsIdealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed
        (constLabelDistinguisher count outputBits labelFn hash) n) =
      (2 : ℝ≥0)⁻¹ ^ outputBits n := by
  have hideal : extractLabelsIdealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits
      seed (constLabelDistinguisher count outputBits labelFn hash) n =
      (ProbComp.eval (seed n)).bind fun key =>
        (PMF.uniformOfFintype (BitString (outputBits n))).bind fun digest =>
          PMF.pure (decide (digest = hash n key (List.replicate (count n) (labelFn n)))) := by
    simp only [pmf_norm, extractLabelsIdealGame, extractLabelsIdeal, constLabelDistinguisher]
    exact PMF.bind_const _ _
  rw [Game.succProbability_eq_iff_apply_true_eq, hideal, PMF.bind_apply]
  simp only [bind_pure_decide_eq_apply_true', uniformOfFintype_apply, BitString,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_pow, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]

/-- Zero-entropy lower-bound attack on repeated extraction: when the source outputs a deterministic
label `labelFn n`, `constLabelDistinguisher` achieves distinguishing advantage
`1 - (2⁻¹) ^ outputBits n`, refuting `Game.IndistinguishableWithin` for any smaller `ε n r₀`. -/
theorem not_indistinguishableWithin_extractLabels_of_deterministic {Resource : Type*}
    {Observation Label Seed : ℕ → Type}
    (obsSource : ∀ n, ProbComp (Observation n)) (labelFn : ∀ n, Label n)
    (count outputBits : ℕ → ℕ) (seed : ∀ n, ProbComp (Seed n))
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n))
    (Within : ℕ → Resource →
      (∀ n, ExtractionOutput (List (Observation n)) (Seed n) (BitString (outputBits n)) → Game) →
        Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ (constLabelDistinguisher count outputBits labelFn hash))
    (hε : ε n r₀ < 1 - (2 : ℝ≥0)⁻¹ ^ outputBits n) :
    ¬ Game.IndistinguishableWithin
        (extractLabelsRealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed hash)
        (extractLabelsIdealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed)
        Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r₀
    (constLabelDistinguisher count outputBits labelFn hash) hWithin ?_
  rw [constLabelDistinguisher_real_eq_one, Game.advantage_pure_true_left,
    Game.failProbability_eq, constLabelDistinguisher_ideal_succProbability]
  exact hε

end RepeatedExtractionConcrete

section MatrixPredictionAndWordReduction

/-- Concrete inversion lower-bound refutation from Holenstein's Lemma 4 ([Holenstein2006], Lemma 4):
if `predictor` beats `1 - H(b | x) - 1 / count` at parameter `n`, then `Game.SuccWithin` fails for
any budget admitting `adv` with `adv n = matrixInverter (f n) predictor prec` and error below
`Real.toNNReal (1 / (128 * count * (dyadicSize (16 * count) : ℝ) ^ 2))`. -/
theorem not_succWithin_inversionExperiment_of_matrixPrediction {Resource : Type*}
    {inBits : ℕ → ℕ} {count prec : ℕ} [NeZero count]
    {Image : ℕ → Type} [∀ n, DecidableEq (Image n)]
    (f : ∀ n, BitString (inBits n) → Image n)
    (Within : ℕ → Resource → (∀ n, Image n → PMF (BitString (inBits n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource} [Finite (Image n)]
    (hcount : inBits n + 6 ≤ count) (hp : 8 * count ≤ prec)
    (predictor : MatrixPredictor (inBits n) count (Image n))
    (hpred : 1 - conditionalEntropy (HashPair.joint (count := count) (f n)) -
        1 / (count : ℝ) ≤
      2 * (Game.succProbability (matrixPrediction (f n) predictor) : ℝ) - 1)
    (adv : ∀ m, Image m → PMF (BitString (inBits m)))
    (hadv : adv n = matrixInverter (f n) predictor prec)
    (hWithin : Within n r₀ adv)
    (hε : ε n r₀ <
      Real.toNNReal (1 / (128 * count * (dyadicSize (16 * count) : ℝ) ^ 2))) :
    ¬ Game.SuccWithin
        (fun adv m => inversionExperiment (PMF.uniformOfFintype _) (f m) (adv m)) Within ε := by
  intro hsucc
  have hle := hsucc n r₀ adv hWithin
  dsimp only at hle
  rw [hadv] at hle
  have hgeR := matrixInverter_success_ge (f n) hcount predictor prec hp
    (by simpa only [Game.coe_succProbability] using hpred)
  have hge : Real.toNNReal (1 / (128 * count * (dyadicSize (16 * count) : ℝ) ^ 2)) ≤
      Game.succProbability (inversionExperiment (PMF.uniformOfFintype _) (f n)
        (matrixInverter (f n) predictor prec)) := by
    rw [← NNReal.coe_le_coe, Game.coe_succProbability]
    exact (Real.coe_toNNReal _ (by positivity)).le.trans hgeR
  exact not_lt_of_ge (hge.trans hle) hε

end MatrixPredictionAndWordReduction

section FiniteControlPrediction

open Probability Probability.ControlTime BitString Turing.MultiTapeTM Boosting

/-- **Existential finite-control soft-mask theorem (original; `#4088`, `#5285`):** extracts a fixed
finite-control profile `B` (`PolynomiallyBounded B.profile`) from `IsPPTOn` (no explicit
`ControlProfile → ControlProfile` overhead map), quantified ahead of `{εSucc}`, without `Eventually`
or advice. At every `n` where `inverseGap n` and `numerator n` are valid and
`sequenceBoostingConcreteError` (independent of `codeBound`, hence evaluated at `codeBound := 0`)
lies strictly below `1 - εSucc n B`, `pair` admits a `δ`-dense soft mask (which may depend on
`test` and `n`, with `confidence` set to `n`) having explicit dyadic probability floor and sequence
distinguishing advantage strictly below `dyadicSize (count n) / inverseGap n`. -/
theorem exists_controlProfile_softMask_of_succWithin {pair : SamplablePair}
    (test : ℕ → List (List Bool × Bool) → ProbComp Bool)
    (htest : IsPPTOn (encProd encUnary encLabeledSamples) encBool
      (fun input => test input.1 input.2))
    {count numerator densityBound inverseGap : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hnumerator : ComputableInPolyTime numerator encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εSucc : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (fun A m => ProbComp.eval (predictionGame pair.sample A m))
          WithinDistinguisherControl εSucc →
        ∀ n, 0 < inverseGap n → 0 < numerator n → numerator n ≤ dyadicSize (densityBound n) →
          let params := SequenceLearner.parameters n (numerator n) (densityBound n)
            (inverseGap n) 0
          (sequenceBoostingConcreteError params (inverseGap n) : ℝ) < 1 - (εSucc n B : ℝ) →
          ∃ mask : pair.Observation n × Bool → ProbComp Bool,
            (numerator n : ℝ) / dyadicSize (densityBound n) ≤
              Pr[pair.latentSample n >>= mask] ∧
            (∀ value, 0 < Pr[mask value] →
              1 / (dyadicSize (2 * inverseGap n * dyadicSize (densityBound n)) : ℝ) ≤
                Pr[mask value]) ∧
            (Game.advantage
              (ProbComp.eval (OracleComp.replicate (count n) (pair.sample n) >>= test n))
              (ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
                (fun value => pair.encode n value.1) Prod.snd mask) >>= test n)) : ℝ) <
              (dyadicSize (count n) : ℝ) / inverseGap n := by
  obtain ⟨width, hwidth, hwidthBound⟩ := pair.exists_observationBound
  let source : ℕ → ProbComp (List Bool × Bool) := fun n =>
    (fun value : pair.Observation n × Bool => (pair.encode n value.1, value.2)) <$>
      pair.latentSample n
  have hsource : IsPPTOn encUnary (encProd encBits encBool) source :=
    pair.efficient.congr fun k => by
      simp only [source, ProbComp.eval_map, pair.eval_latentSample, pair.eval_sample]
  obtain ⟨c, d, evaluate, hevaluate, hrealize⟩ := SequenceLearner.exists_evaluator htest
  let paramsFn : ℕ → Parameters := fun n =>
    SequenceLearner.parameters n (numerator n) (densityBound n) (inverseGap n)
      (SavedPrediction.codeBound (encUnary n).length (count n) c d (width n) + 1)
  have hparams : ComputableInPolyTime paramsFn encUnary Parameters.encoding :=
    SequenceLearner.isPolyTime_parameters (by polytime) hnumerator hdensity hinverseGap
      ((SavedPrediction.isPolyTime_codeBound c d
        (ComputableInPolyTime.encoding_length encUnary) hcount hwidth).unary_add' (.const 1))
  let pred : Distinguisher := fun n observation =>
    SequenceLearner.predict evaluate (source n) (encUnary n) (count n) c d
      (width n) (inverseGap n) (paramsFn n) observation
  have hpredPPT : IsPPT encBool pred := by
    unfold IsPPT pred
    fun_prop
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hpredPPT.on
  refine ⟨B, hB, fun {εSucc} hsucc n hgap hnum hnumBound hmargin => ?_⟩
  let g := ProbComp.eval (predictionGame pair.sample pred n)
  have hup : (Game.succProbability g : ℝ) ≤ εSucc n B :=
    NNReal.coe_le_coe.mpr (hsucc n B pred (hw n))
  have hcomp : (Game.succProbability g : ℝ) + (Game.failProbability g : ℝ) = 1 := by
    exact_mod_cast Game.succProbability_add_failProbability g
  have hfail_eq : (Game.failProbability g : ℝ) =
      (ProbComp.eval (predictionExperiment (pair.latentSample n)
        (fun value => pair.encode n value.1) Prod.snd (pred n)) false).toReal := by
    rw [Game.coe_failProbability]
    congr 3
    simp only [pmf_norm, g, predictionGame, predictionExperiment, pair.eval_sample,
      pair.eval_latentSample]
  have hfail_le :
      (paramsFn n).delta / 2 - 1 / ((paramsFn n).predictionInverseTolerance : ℝ) +
          (SequenceLearner.failureBound (paramsFn n) (inverseGap n) : ℝ) ≤
        (sequenceBoostingConcreteError (paramsFn n) (inverseGap n) : ℝ) :=
    Real.le_coe_toNNReal _
  have heq_err : sequenceBoostingConcreteError (paramsFn n) (inverseGap n) =
      sequenceBoostingConcreteError
        (SequenceLearner.parameters n (numerator n) (densityBound n) (inverseGap n) 0)
        (inverseGap n) := rfl
  have hwidth_n : ∀ value ∈ (pair.joint n).support, (pair.encode n value.1).length ≤ width n :=
    fun value hvalue =>
      hwidthBound n value.1 ((PMF.mem_support_map_iff _ _ _).mpr ⟨value, hvalue, rfl⟩)
  refine pair.exists_softMask_of_failProbability_gt hnum hnumBound hgap hwidth_n
    (fun state value hvalue => hrealize n _ _ _ (count n) (width n) (paramsFn n) state _
      (hwidth_n value hvalue)) ?_
  dsimp only [pred, source] at hfail_eq
  rw [← heq_err] at hmargin
  linarith only [hup, hcomp, hfail_eq, hmargin, hfail_le]

open Filter in
/-- Asymptotic recovery (original): concrete finite-control prediction bounds `Game.SuccWithin` on
`predictionGame pair.sample` recover `SamplablePair.HasGap`. -/
theorem hasGap_of_succWithin_predictionGame {pair : SamplablePair} {gap : ℕ → ℝ}
    {εSucc : ℕ → ControlProfile → ℝ≥0}
    (hsucc : Game.SuccWithin (fun A n => ProbComp.eval (predictionGame pair.sample A n))
      WithinDistinguisherControl εSucc)
    (heventually : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ n in atTop, 2 * (εSucc n B : ℝ) - 1 ≤
        1 - PMF.conditionalEntropy (pair.joint n) - gap n) :
    pair.HasGap gap := by
  rw [SamplablePair.hasGap_iff_hasGapWithAdvice_nil, SamplablePair.hasGapWithAdvice_iff_word]
  intro adversary hadversary
  let wordAdv : Distinguisher := fun n word => adversary ((n, []), word)
  have hwordPPT : IsPPT encBool wordAdv :=
    hadversary.preprocess (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => ((p.1, []), p.2)) (by polytime)
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hwordPPT.on
  filter_upwards [heventually B hB] with n hn
  have hup : (Game.succProbability (ProbComp.eval (predictionGame pair.sample wordAdv n)) : ℝ) ≤
      εSucc n B := NNReal.coe_le_coe.mpr (hsucc n B wordAdv (hw n))
  rw [Game.coe_succProbability] at hup
  linarith only [hup, hn]

end FiniteControlPrediction

end Cslib.Crypto.Pseudoentropy
