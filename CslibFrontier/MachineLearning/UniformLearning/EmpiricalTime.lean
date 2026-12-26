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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Streaming estimation of a Fourier coefficient

For known batch size m, the number of negative summands r encodes the
rational estimate (m - 2r) / m. A streaming machine emits one marker for
each negative summand, then counts the markers in linear time.

## Main results

* `computableInO_coefficientTally` gives a time bound linear in the batch size.
* `coefficientTally_failure_le` gives the corresponding confidence guarantee.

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

/-- Count the examples passing a polynomial-time test with a shared word parameter. -/
theorem computableInO_exampleCount (test : List Bool × List Bool × Bool → Bool)
    (ht : ComputableInPolyTime test (encProd encBits (encProd encBits encBool)) encBool) :
    ∃ d, ComputableInOWithOutput
      (fun p : List Bool × List (List Bool × Bool) => (p.2.map fun a => test (p.1, a)).count true)
      encCoefficientBatch encUnary (tallyTime d) (tallyTime d) := by
  let step := fun p => if test p then [true] else []
  have hs : ComputableInPolyTime step (encProd encBits (encProd encBits encBool))
      (encList encBool) := by
    unfold step
    polytime
  obtain ⟨d, h⟩ := computableInO_streamFlatMapWith step hs
  refine ⟨d, ((ComputableInOWithOutput.listLengthUnary encBool).comp_linear h).of_enc_eq ?_⟩
  rintro ⟨w, xs⟩
  apply congrArg encUnary
  simp only [Function.comp_apply]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.count_cons, List.flatMap_cons, List.length_append, ← ih, step]
    cases test (w, a) <;> simp [add_comm]

/-- A single deterministic multitape machine writes the tally in unary. -/
theorem computableInO_coefficientTally :
    ∃ d, ComputableInOWithOutput coefficientTally encCoefficientBatch encUnary
      (tallyTime d) (tallyTime d) :=
  computableInO_exampleCount (fun p => p.2.2 ^^ listDot p.2.1 p.1) (by polytime)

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

/-- **Proposition 3.30** [O'Donnell, p. 80][ODonnell2014]. On independent uniform
examples, the streaming tally estimates one coefficient to additive accuracy ε.
The machine receives the mask and a batch whose size encodes ε and δ via
the stated lower bound. The example source supplies that batch. -/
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

/-- For the ceiling of the Hoeffding budget the factor in the machine clock is
linear in log(1/δ), with a coefficient polynomial in the inverse accuracy. -/
theorem ceil_estimationBudget_add_one_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) :
    (⌈2 / ε ^ 2 * Real.log (2 / δ)⌉₊ : ℝ) + 1 ≤
      (4 / ε ^ 2 + 4) * Real.log (1 / δ) := by
  have hlog : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log two_pos ((le_div_iff₀ hδ).mpr (by linarith))
  have hhalf : 1 / 2 ≤ Real.log (1 / δ) := by
    linarith [Real.one_sub_inv_le_log_of_pos two_pos]
  rw [show 2 / δ = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero (by positivity)]
  have h := Nat.ceil_lt_add_one
    (mul_nonneg (show 0 ≤ 2 / ε ^ 2 by positivity)
      (add_nonneg (Real.log_nonneg one_le_two) (by linarith : 0 ≤ Real.log (1 / δ))))
  rw [show 4 / ε ^ 2 = 2 * (2 / ε ^ 2) by ring]
  linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 / ε ^ 2 by positivity)]

end Cslib.MachineLearning.UniformLearning
