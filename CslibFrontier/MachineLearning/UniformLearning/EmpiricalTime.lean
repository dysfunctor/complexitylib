/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Support
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Streaming estimation of a Fourier coefficient

First compute the number m of examples from separate accuracy and confidence inputs.
For this batch size, the number of negative summands r encodes the
rational estimate (m - 2r) / m. A streaming machine filters the examples
whose signed product is negative, then counts the retained records in linear time.

## Main definitions

* `coefficientRequest` computes the number of examples from two unary precisions.
* `coefficientBatch` pairs the mask with the labeled examples.
* `coefficientTally` counts the negative products and `tallyMean` decodes that count.
* `tallyTime` is the clock for a streaming pass with a polynomial cost per record.

## Main results

* `computableInO_coefficientRequest` produces the unary request to the example service.
* `computableInO_coefficientTally` gives a time bound linear in the batch size.
* `estimationTime_le` gives the logarithmic dependence on inverse failure probability.
* `estimate_failure_le` gives the corresponding confidence guarantee.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.4, p. 80.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Turing.MultiTapeTM BitString Finset PACLearning Cslib.Probability

/-- The framed mask followed by a list of framed pairs, each consisting of
a framed input word and its one-bit label. -/
abbrev encCoefficientBatch := encProd encBits (encList (encProd encBits encBool))

/-- Number of negative products of label and parity in the batch. -/
@[expose] def coefficientTally (p : List Bool × List (List Bool × Bool)) : ℕ :=
  (p.2.map fun a => a.2 ^^ listDot a.1 p.1).count true

/-- Read the signed mean encoded by a tally of negative votes in a batch of size m. -/
@[expose] noncomputable def tallyMean (m r : ℕ) : ℝ := (m - 2 * (r : ℝ)) / m

variable {n m : ℕ}

/-- Present a mask and batch of labeled points to the streaming estimator. -/
@[expose] def coefficientBatch (S : Finset (Fin n)) (e : LabeledSample (BitString n) Bool m) :=
  (indicatorList S, List.ofFn fun j => (List.ofFn (e j).1, (e j).2))

/-- The output on an arbitrary batch represents its empirical Fourier coefficient. -/
theorem tallyMean_coefficientTally (S : Finset (Fin n)) (e : LabeledSample (BitString n) Bool m) :
    tallyMean m (coefficientTally (coefficientBatch S e)) = empiricalCoeff e S := by
  simp only [coefficientTally, coefficientBatch, List.map_ofFn, Function.comp_def, count_true_ofFn,
    tallyMean, empiricalCoeff]
  rw (occs := .pos [1]) [← Fintype.card_fin m]
  rw [← sum_signVal_eq_card_sub_two_mul_weight]
  simp [indicatorList, listDot_ofFn, dotProduct_eq_parityOn, chi_eq_signVal_parityOn]

/-- The clock of a streaming pass with a polynomial cost per record. -/
@[expose] def tallyTime (d : ℕ) (p : List Bool × List (List Bool × Bool)) : ℕ :=
  (encCoefficientBatch p).length + (p.2.length + 1) *
    (p.1.length + listMax (fun a => (encProd encBits encBool a).length) p.2 + 1) ^ d

/-- A single deterministic multitape machine writes the tally in unary. -/
theorem computableInO_coefficientTally :
    ∃ d, ComputableInOWithOutput coefficientTally encCoefficientBatch encUnary
      (tallyTime d) (tallyTime d) := by
  have ht : ComputableInPolyTime (fun p : List Bool × List Bool × Bool =>
      p.2.2 ^^ listDot p.2.1 p.1) (encProd encBits (encProd encBits encBool)) encBool := by
    polytime
  obtain ⟨d, h⟩ := ComputableInOWithOutput.streamFilterWith ht
  have hc := (ComputableInOWithOutput.listLengthUnary (encProd encBits encBool)).comp_linear h
  refine ⟨d, (hc.mono_le ?_ ?_).of_enc_eq ?_⟩
  · exact fun p => Nat.add_le_add_right (length_le_encProd_right _ _ p) _
  · exact fun p => Nat.add_le_add (length_le_encProd_right _ _ p)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · intro p
    apply congrArg encUnary
    rw [coefficientTally, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    simp [Function.comp_def]

/-- The clock grows linearly in the sample count, including input framing. -/
theorem tallyTime_le (d : ℕ) (S : Finset (Fin n)) (e : LabeledSample (BitString n) Bool m) :
    tallyTime d (coefficientBatch S e) ≤ (m + 1) * (4 * n + 6 + (3 * n + 3) ^ d) := by
  let xs := List.ofFn fun j => (List.ofFn (e j).1, (e j).2)
  have he (a) (ha : a ∈ xs) : (encProd encBits encBool a).length = 2 * n + 2 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    enc_len [List.length_ofFn]
  have hmax := listMax_le fun a ha => (he a ha).le
  have hlen := length_encList_of_forall (encProd encBits encBool) xs he
  have hx : xs.length = m := List.length_ofFn
  have hw : (indicatorList S).length = n := List.length_ofFn
  have hp : (encCoefficientBatch (indicatorList S, xs)).length =
      2 * n + 1 + m * (2 * (2 * n + 2) + 1) := by
    unfold encCoefficientBatch
    enc_len [hlen, hx, hw]
  change tallyTime d (indicatorList S, xs) ≤ _
  unfold tallyTime
  rw [hp, hx, hw, mul_add (m + 1)]
  apply Nat.add_le_add
  · nlinarith
  · apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    dsimp only
    omega

/-- Independent uniform examples above the Hoeffding threshold suffice for
the streaming tally to estimate one coefficient to additive accuracy ε. -/
theorem coefficientTally_failure_le (f : BooleanFunction n) (S : Finset (Fin n))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hm : 2 / ε ^ 2 * Real.log (2 / δ) ≤ m) :
    (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {x | ε ≤ |tallyMean m (coefficientTally (coefficientBatch S (examples f x))) -
        fourierCoeff (fun y => signVal (f y)) S|} ≤ ENNReal.ofReal δ := by
  simp_rw [tallyMean_coefficientTally]
  refine toOuterMeasure_le_ofReal_of_mul_log one_le_two (by positivity) hδ hm fun hm_pos =>
    (uniform_abs_empiricalCoeff_sub_ge_le hm_pos f S hε.le).trans_eq ?_
  congr 3
  field_simp

/-- The input precisions are separate unary numbers. Confidence uses one framed
marker per unit of logarithmic precision, so no real arithmetic is needed. -/
@[expose] noncomputable def estimationPrecision (ε δ : ℝ) : ℕ × List Bool :=
  (⌈1 / ε⌉₊, List.replicate ⌈Real.log (2 / δ)⌉₊ true)

/-- Emit this many unary requests for independent labeled examples. -/
@[expose] def coefficientRequest (p : ℕ × List Bool) : ℕ :=
  p.2.length * (2 * p.1 * p.1)

/-- Time to expand each confidence marker into a block of example requests. -/
@[expose] def requestTime (d : ℕ) (p : ℕ × List Bool) : ℕ :=
  (p.2.length + 1) * (2 * p.1 + 4 + (p.1 + 2) ^ d)

/-- A deterministic multitape machine computes the sample count from the two
precision inputs in time linear in the confidence precision. -/
theorem computableInO_coefficientRequest :
    ∃ d, ComputableInOWithOutput coefficientRequest (encProd encUnary (encList encBool))
      encUnary (requestTime d) (requestTime d) := by
  let step := fun p : ℕ × Bool => List.replicate (2 * p.1 * p.1) true
  have hs : ComputableInPolyTime step (encProd encUnary encBool) (encList encBool) := by
    unfold step
    polytime
  obtain ⟨d, h⟩ := computableInO_streamFlatMapWith step hs
  have htime (p : ℕ × List Bool) :
      (encProd encUnary (encList encBool) p).length + (p.2.length + 1) *
        ((encUnary p.1).length + listMax (fun a => (encBool a).length) p.2 + 1) ^ d ≤
          requestTime d p := by
    have hmax : listMax (fun a => (encBool a).length) p.2 ≤ 1 :=
      listMax_le fun _ _ => le_rfl
    rw [Encoding.length_encProd, length_encList_encBool, encUnary_apply, List.length_replicate,
      requestTime, mul_add]
    exact Nat.add_le_add (by nlinarith)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  refine ⟨d, (((ComputableInOWithOutput.listLengthUnary encBool).comp_linear h).mono_le
    htime htime).of_enc_eq ?_⟩
  rintro ⟨a, bs⟩
  apply congrArg encUnary
  exact (List.length_flatMap_of_forall_length_eq (k := 2 * a * a)
    (fun _ _ => List.length_replicate)).symm

variable {ε δ : ℝ}

private theorem estimationPrecision_le (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ((estimationPrecision ε δ).1 : ℝ) ≤ 1 / ε + 1 ∧
    ((estimationPrecision ε δ).2.length : ℝ) + 1 ≤ 6 * Real.log (1 / δ) := by
  have hlog : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log two_pos ((le_div_iff₀ hδ).mpr (by linarith))
  have hhalf : 1 / 2 ≤ Real.log (1 / δ) := by
    linarith [Real.one_sub_inv_le_log_of_pos two_pos]
  simp only [estimationPrecision, List.length_replicate]
  refine ⟨(Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ε)).le, ?_⟩
  rw [show 2 / δ = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero (by positivity)]
  linarith [Nat.ceil_lt_add_one
    (add_nonneg (Real.log_nonneg one_le_two) (by linarith : 0 ≤ Real.log (1 / δ)))]

/-- **Proposition 3.30** [O'Donnell, p. 80][ODonnell2014]. The example service
returns one independent uniform labeled example per unary request. The tally
on its response, decoded with the requested count, achieves the stated accuracy. -/
theorem estimate_failure_le (f : BooleanFunction n) (S : Finset (Fin n))
    (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    let k := coefficientRequest (estimationPrecision ε δ)
    (PMF.uniformOfFintype (Fin k → BitString n)).toOuterMeasure
      {x | ε ≤ |tallyMean k (coefficientTally (coefficientBatch S (examples f x))) -
        fourierCoeff (fun y => signVal (f y)) S|} ≤ ENNReal.ofReal δ := by
  apply coefficientTally_failure_le f S hε hδ
  simp only [coefficientRequest, estimationPrecision, List.length_replicate]
  push_cast
  rw [show 2 / ε ^ 2 * Real.log (2 / δ) =
      Real.log (2 / δ) * (2 * (1 / ε) * (1 / ε)) by ring]
  have hl := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith) : 1 ≤ 2 / δ)
  gcongr <;> exact Nat.le_ceil _

/-- Combined cost of generating the requests, transferring the framed response
and tallying it. The tally clock already includes one full input length. -/
theorem estimationTime_le (d t : ℕ) (S : Finset (Fin n))
    (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1 / 2)
    (e : LabeledSample (BitString n) Bool (coefficientRequest (estimationPrecision ε δ))) :
    let a := 1 / ε + 1
    (requestTime d (estimationPrecision ε δ) : ℝ) + tallyTime t (coefficientBatch S e) ≤
      6 * Real.log (1 / δ) * (2 * a + 4 + (a + 2) ^ d +
        (2 * a * a + 1) * (4 * n + 6 + (3 * n + 3 : ℝ) ^ t)) := by
  obtain ⟨ha, hb⟩ := estimationPrecision_le hε hδ hd
  refine le_trans (add_le_add_right (Nat.cast_le (α := ℝ) |>.mpr (tallyTime_le t S e)) _) ?_
  dsimp only [requestTime, coefficientRequest]
  push_cast
  rw [mul_add (6 * Real.log _)]
  have hb' : ((estimationPrecision ε δ).2.length : ℝ) ≤ 6 * Real.log (1 / δ) :=
    (le_add_of_nonneg_right zero_le_one).trans hb
  have h1 : 1 ≤ 6 * Real.log (1 / δ) := (le_add_of_nonneg_left (by positivity)).trans hb
  have h0 := zero_le_one.trans h1
  apply add_le_add
  · gcongr
  · rw [← mul_assoc (6 * Real.log _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_add, mul_one]
    exact add_le_add (by gcongr) h1

end Cslib.MachineLearning.UniformLearning
