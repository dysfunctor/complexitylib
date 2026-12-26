/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.ValidationCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Confidence amplification for a learner from examples

Supply the base machine with its parameter word, random tape and labeled examples.
Generate a circuit description by streaming the independent training sets through
the machine and copying the shared validation set once. The representation in
`ValidationCircuit` keeps the cost of writing the description linear in the
number of runs plus the number of validation points.

## Main results

* `computableInO_boost` and `boostTime_le` certify the cost of the learner.
* `boost_failure_le` verifies the confidence of the decoded circuit.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.6, pp. 89–90.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.Validation

open Turing.MultiTapeTM BitString Cslib.Probability QueryLearner Circuits PACLearning

/-- One training run. -/
structure Trial where
  /-- Private random bits. -/
  tape : List Bool
  /-- Labeled training examples. -/
  samples : List (List Bool × Bool)

/-- Framed random tape followed by the labeled training batch. -/
enc_structure encTrial : Trial where
  tape : encBits, samples : encRows

/-- Inputs to the confidence amplifier. -/
structure Input where
  /-- Independent validation examples. -/
  validation : List (List Bool × Bool)
  /-- Parameters of the base learner. -/
  params : List Bool
  /-- Independent training trials. -/
  trials : List Trial

/-- A framed parameter word followed by one trial. -/
abbrev encTrialInput := encProd encBits encTrial

/-- Framed validation set and parameter word followed by framed trials. -/
enc_structure encInput : Input where
  validation : encRows, params : encBits, trials : (encList encTrial)

/-- A base machine operating on parameters, coins, and pre-supplied examples. -/
abbrev Trainer := List Bool × Trial → List Bool

/-- Write the validation data once and produce one candidate code per training trial. -/
@[expose] def boost (train : Trainer) (p : Input) : Description :=
  ⟨p.validation, p.trials.map fun a => train (p.params, a)⟩

/-- The streaming clock with degree depending only on the base machine. -/
@[expose] def boostTime (d : ℕ) (p : Input) : ℕ :=
  let w := p.params
  let ts := p.trials
  3 * (encInput p).length + (ts.length + 1) *
    (w.length + listMax (fun a => (encTrial a).length) ts + 1) ^ d

open ComputableInOWithOutput in
/-- The time for generating the description includes writing its entire encoding. -/
theorem computableInO_boost {train : Trainer}
    (ht : ComputableInPolyTime train encTrialInput encBits) :
    ∃ d, ComputableInOWithOutput (boost train) encInput encDescription
      (boostTime d) (boostTime d) := by
  obtain ⟨d, h⟩ := computableInO_streamMapWith train ht
  let e := encProd encBits (encList encTrial)
  have hc := (fst encRows e).prod (h.comp (snd encRows e))
  have hi := hc.of_encIn_eq (encD := encInput)
    (fun p => (p.validation, p.params, p.trials)) (fun _ => rfl)
  refine ⟨d, (hi.of_enc_eq (g := boost train) (encC := encDescription)
    (fun _ => rfl)).mono 1 ?_ ?_⟩ <;> rintro ⟨xs, w, ts⟩ <;>
    have hl := length_le_encProd_right encRows e (xs, w, ts) <;>
    simp only [Function.comp_apply, boostTime, encInput_apply, encInputFields,
      encBits_apply, e, one_mul] at * <;>
    rw [← add_assoc, ← add_assoc] <;> apply Nat.le_succ_of_le <;>
    apply Nat.add_le_add_right <;> omega

variable {n r m k t : ℕ}

/-- Independent random bits and independent uniform points in one trial. -/
abbrev Seed (n r m : ℕ) := BitString r × (Fin m → BitString n)

/-- Supply the example labels at the sampled points. -/
@[expose] def trial (f : BooleanFunction n) (s : Seed n r m) : Trial :=
  ⟨List.ofFn s.1, rows f s.2⟩

/-- Input to the amplified learner, with an independent holdout set. -/
@[expose] def input (f : BooleanFunction n) (w : List Bool)
    (s : (Fin k → Seed n r m) × (Fin t → BitString n)) : Input :=
  ⟨rows f s.2, w, List.ofFn fun j => trial f (s.1 j)⟩

private theorem rows_length (f : BooleanFunction n) (x : Fin m → BitString n) :
    (encRows (rows f x)).length = m * (2 * (2 * n + 2) + 1) := by
  have he := row_length f x
  rw [encRows, length_encList_of_forall _ _ he, rows, List.length_ofFn]

/-- Encoded size of one training trial. -/
@[expose] def trialSize (n r m : ℕ) := 2 * r + 1 + m * (2 * (2 * n + 2) + 1)

private theorem trial_length (f : BooleanFunction n) (s : Seed n r m) :
    (encTrial (trial f s)).length = trialSize n r m := by
  change (encProd encBits encRows (List.ofFn s.1, rows f s.2)).length = _
  enc_len [rows_length, List.length_ofFn, trialSize]

/-- The two sample counts k and t enter additively. For a T-step learner the
parameters, random tape and training sample count can be padded to T. -/
theorem boostTime_le (d : ℕ) (f : BooleanFunction n) (w : List Bool)
    (s : (Fin k → Seed n r m) × (Fin t → BitString n)) :
    boostTime d (input f w s) ≤ 3 * (2 * (t * (2 * (2 * n + 2) + 1)) + 1 +
      (2 * w.length + 1 + k * (2 * trialSize n r m + 1))) +
        (k + 1) * (w.length + trialSize n r m + 1) ^ d := by
  let ts := List.ofFn fun j => trial f (s.1 j)
  have he (a) (ha : a ∈ ts) : (encTrial a).length = trialSize n r m := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact trial_length _ _
  have hl := length_encList_of_forall _ _ he
  have ht : ts.length = k := List.length_ofFn
  have hp : (encInput (input f w s)).length = 2 * (t * (2 * (2 * n + 2) + 1)) + 1 +
      (2 * w.length + 1 + k * (2 * trialSize n r m + 1)) := by
    change (encInput ⟨rows f s.2, w, ts⟩).length = _
    enc_len [encInput_apply, encInputFields, rows_length, hl, ht]
  change 3 * (encInput (input f w s)).length + (ts.length + 1) *
      (w.length + listMax (fun a => (encTrial a).length) ts + 1) ^ d ≤ _
  rw [hp, ht]
  gcongr
  exact listMax_le fun a ha => (he a ha).le

/-- Both sufficient budgets are linear in log(1/δ). The validation coefficient
is polynomial in 1/ε, as in part (a) of the exercise. -/
theorem exists_boost_counts {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hu : δ ≤ 1 / 2) :
    ∃ k t : ℕ, 0 < k ∧ Real.log (2 / δ) ≤ 9 / 10 * k ∧
      Real.log (4 * k / δ) ≤ 2 * t * (ε / 4) ^ 2 ∧
      (k : ℝ) ≤ 6 * Real.log (1 / δ) ∧ (t : ℝ) ≤ (80 / ε ^ 2 + 2) * Real.log (1 / δ) := by
  let L := Real.log (1 / δ)
  have hl : Real.log 2 ≤ L := Real.log_le_log two_pos ((le_div_iff₀ hδ).mpr (by linarith))
  have half : 1 / 2 ≤ L := by linarith [Real.one_sub_inv_le_log_of_pos two_pos]
  have hp : 0 < L := by linarith
  let k := ⌈4 * L⌉₊
  let t := ⌈80 / ε ^ 2 * L⌉₊
  have hk : 4 * L ≤ k := Nat.le_ceil _
  have hk' : (k : ℝ) ≤ 6 * L := by
    unfold k
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * L)]
  have hkp : (0 : ℝ) < k := by linarith
  refine ⟨k, t, Nat.cast_pos.mp hkp, ?_, ?_, hk', ?_⟩
  · rw [show 2 / δ = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero (by positivity)]
    change Real.log 2 + L ≤ _
    linarith
  · have ht : 80 / ε ^ 2 * L ≤ t := Nat.le_ceil _
    have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (ε / 4))
    rw [show 80 / ε ^ 2 * L * (ε / 4) ^ 2 = 5 * L by field_simp; ring] at ht'
    rw [show 4 * (k : ℝ) / δ = 2 ^ 2 * (k : ℝ) * (1 / δ) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hkp.ne',
      Real.log_pow]
    change (↑(2 : ℕ) : ℝ) * Real.log 2 + Real.log k + L ≤ _
    linarith [Real.log_le_sub_one_of_pos hkp]
  · change (⌈80 / ε ^ 2 * L⌉₊ : ℝ) ≤ _ * L
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 80 / ε ^ 2 * L)]

variable (train : Trainer) (w : List Bool)

private def base : QueryLearner (Fin n) (Seed n r m) := fun s =>
  DecisionTree.queryAll (fun f y => runCode (train (w, trial f s), List.ofFn y))
    (List.ofFn s.2) fun _ => false

private theorem eval_base (s : Seed n r m) (f : BooleanFunction n) :
    (base train w s).eval f =
      fun y => runCode (train (w, trial f s), List.ofFn y) := by
  apply DecisionTree.eval_queryAll_of_congr
  intro g g' h
  have : trial g s = trial g' s := by
    simp only [trial, rows, h _ (List.mem_ofFn.mpr ⟨_, rfl⟩)]
  rw [this]

/-- **Exercise 3.40(b)** [O'Donnell, pp. 89–90][ODonnell2014]. Given a learner
with error ε/2 and failure at most 1/10, the description generated from k
independent trials and t fresh examples learns to error ε with failure at most δ. -/
theorem boost_failure_le [NeZero k]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hk : Real.log (2 / δ) ≤ 9 / 10 * k)
    (ht : Real.log (4 * k / δ) ≤ 2 * t * (ε / 4) ^ 2)
    (f : BooleanFunction n)
    (C : Seed n r m → Circuit Boolean.signature n 1)
    (hc : ∀ s, train (w, trial f s) = Boolean.evalPrefix (C s))
    (ha : ((PMF.uniformOfFintype (Seed n r m)).toOuterMeasure
      {s | ε / 2 < uniformError f fun y =>
        (C s).eval Boolean.interpretation y 0}).toReal ≤ 1 / 10) :
    ((bestOfSeed (PMF.uniformOfFintype (Seed n r m)) k t).toOuterMeasure
      {s | ¬ ∃ j : Fin k,
        winner runCode (boost train (input f w s)) = Boolean.evalPrefix (C (s.1 j)) ∧
          uniformError f (fun y => (C (s.1 j)).eval Boolean.interpretation y 0) ≤ ε}).toReal
      ≤ δ := by
  have hb : (base train w).Learns (PMF.uniformOfFintype (Seed n r m))
      {f} (ε / 2) (1 - 9 / 10) := by
    rw [QueryLearner.learns_iff]
    rintro g (rfl : g = f)
    simp_rw [eval_base, hc, runCode_evalPrefix]
    exact ha.trans (by norm_num)
  have hh := learns_bestOf_of_success hb (by positivity) hδ hk ht
  rw [show ε / 2 + 2 * (ε / 4) = ε by ring, QueryLearner.learns_iff] at hh
  refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono ?_)) (hh f rfl)
  rintro ⟨ω, x⟩ h
  simp only [Set.mem_ofPred_eq, boost, input, List.map_ofFn, Function.comp_def,
    winner_eq_selectBest, eval_bestOf, eval_base, hc, runCode_evalPrefix] at h ⊢
  exact lt_of_not_ge fun hle => h ⟨_, rfl, hle⟩

end Cslib.MachineLearning.UniformLearning.Validation
