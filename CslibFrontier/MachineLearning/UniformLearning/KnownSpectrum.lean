/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.LinearExamples
public import CslibFrontier.MachineLearning.UniformLearning.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Support
import CslibFrontier.Computability.Circuit.Boolean.PopulationCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Learning from a known concentrating collection

The output circuit takes a strict majority of signed parities. Each term is
one mask paired with one bit indicating whether to negate the parity.
The machine emits a term per mask and example, avoiding real arithmetic.

## Main definitions

* `spectrumInput` pairs the supplied masks with a batch of labeled examples.
* `spectrumVotes` computes the instructions decoded by `spectrumCircuit`.
* `spectrumSampleLearner` returns this circuit in the model of Definition 3.27.

## Main results

* `computableInPolyTime_spectrumVotes` and `length_spectrumInput` give the time bound.
* `eval_spectrumCircuit` identifies the hypothesis with the rounded empirical expansion.
* `learns_spectrumVotes` bounds the probability that the circuit exceeds the requested error.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Theorem 3.29.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability Turing.MultiTapeTM Circuits
open Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

variable {n m : ℕ}

/-- Framed list of binary masks, followed by a batch of framed labeled binary examples. -/
abbrev encSpectrumInput := encProd (encList encBits) Dense.encSystem

/-- Emit a signed parity for each mask and sample, to be combined by strict majority. -/
def spectrumVotes (q : List (List Bool) × Dense.System) : Dense.System :=
  q.1.flatMap fun w => q.2.map fun row => ⟨w, row.rhs ^^ listDot row.coeffs w⟩

/-- The machine computes the entire signed parity gate list in polynomial time. -/
theorem computableInPolyTime_spectrumVotes :
    ComputableInPolyTime spectrumVotes encSpectrumInput Dense.encSystem := by
  unfold spectrumVotes encSpectrumInput
  polytime

private def termCircuit (n : ℕ) (e : Dense.Row) : Circuit Boolean.signature n 1 :=
  let c := parityCircuit n e.coeffs
  if e.rhs then
    (Circuit.oneGate (σ := Boolean.signature) (n := 1) .not fun _ => 0).comp c
  else c

/-- A list of signed parity gates feeding one strict majority gate. -/
def spectrumCircuit (n : ℕ) (code : Dense.System) : Circuit Boolean.signature n 1 :=
  (Boolean.linearThresholdCircuit code.length (code.length / 2 + 1)).comp
    (Circuit.pi fun i => termCircuit n (code.get i))

private theorem eval_termCircuit (e : Dense.Row) (x : BitString n) :
    (termCircuit n e).eval Boolean.interpretation x 0 =
      (e.rhs ^^ (parityCircuit n e.coeffs).eval Boolean.interpretation x 0) := by
  unfold termCircuit
  split
  · next h => simp [h, Circuit.eval_comp, Boolean.interpretation]
  · next h => simp [Bool.eq_false_iff.mpr h]

/-- Strict majority is true exactly when the sum of signed terms is negative. -/
theorem eval_spectrumCircuit_iff (code : Dense.System) (x : BitString n) :
    (spectrumCircuit n code).eval Boolean.interpretation x 0 = true ↔
      (code.map fun e => signVal
        (e.rhs ^^ (parityCircuit n e.coeffs).eval Boolean.interpretation x 0)).sum < 0 := by
  rw [spectrumCircuit, Circuit.eval_comp, Boolean.eval_linearThresholdCircuit,
    single_apply, threshold_eq_true_iff, Circuit.eval_pi]
  conv_rhs => rw [← List.ofFn_get code, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, eval_termCircuit, sum_signVal_eq_sub_two_mul_weight]
  rw [sub_neg]
  norm_cast
  omega

/-- Gate count after expanding all parity instructions into De Morgan gates. -/
theorem size_spectrumCircuit_le (n : ℕ) (code : Dense.System) :
    (spectrumCircuit n code).size ≤ 476 * (code.length + 1) + code.length * (4 * n + 2) := by
  rw [spectrumCircuit, Circuit.size_comp, Circuit.size_pi]
  have h : ∀ e : Dense.Row, (termCircuit n e).size ≤ 4 * n + 2 := by
    intro e
    have hp := size_parityCircuit_le n e.coeffs
    unfold termCircuit
    split
    · rw [Circuit.size_comp, Circuit.size_oneGate]
      omega
    · exact hp.trans (by omega)
  have hs := sum_le_sum (s := univ) fun i _ => h (code.get i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have ht := Boolean.size_linearThresholdCircuit_le code.length (code.length / 2 + 1)
  omega

/-- Feed the masks of `T` in any fixed order and the labeled batch as dense rows. -/
@[expose] def spectrumInput (masks : List (List Bool))
    (e : LabeledSample (BitString n) Bool m) : List (List Bool) × Dense.System :=
  (masks, (sampleSystem e).rows)

/-- The representation has length polynomial in the dimension, family size and sample count. -/
theorem length_spectrumInput (T : Finset (Finset (Fin n)))
    {L : List (List Bool)} (hL : L.Perm (T.toList.map indicatorList))
    (e : LabeledSample (BitString n) Bool m) :
    (encSpectrumInput (spectrumInput L e)).length =
      2 * (#T * (2 * n + 1)) + 1 + m * (2 * (2 * n + 2) + 1) := by
  have he := length_sampleSystem e
  rw [Dense.encInput_apply, Encoding.length_encProd] at he
  simp only [encUnary_apply, List.length_replicate, sampleSystem] at he
  rw [spectrumInput, encSpectrumInput, Encoding.length_encProd]
  dsimp only [sampleSystem]
  rw [length_encList_of_forall encBits _ (k := n), hL.length_eq, List.length_map,
    length_toList,
    Nat.add_left_cancel he]
  intro w hw
  obtain ⟨S, _, rfl⟩ := List.mem_map.mp (hL.mem_iff.mp hw)
  simp [encBits_apply]

/-- The output circuit rounds exactly the empirical Fourier expansion on the given masks. -/
theorem eval_spectrumCircuit (T : Finset (Finset (Fin n)))
    {L : List (List Bool)} (hL : L.Perm (T.toList.map indicatorList))
    (e : LabeledSample (BitString n) Bool m) (hm : 0 < m) :
    (fun x => (spectrumCircuit n (spectrumVotes (spectrumInput L e))).eval
      Boolean.interpretation x 0) =
        signRound fun x => ∑ S ∈ T, empiricalCoeff e S * chi ℝ S x := by
  funext x
  rw [Bool.eq_iff_iff, eval_spectrumCircuit_iff, signRound_apply]
  have hp : (spectrumVotes (spectrumInput L e)).Perm
      (spectrumVotes (spectrumInput (T.toList.map indicatorList) e)) :=
    hL.flatMap_right _
  rw [(hp.map _).sum_eq]
  simp only [spectrumVotes, spectrumInput, sampleSystem, List.flatMap_def, List.map_flatten,
    List.sum_flatten, List.map_map, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    sum_map_toList, indicatorList, listDot_ofFn, eval_parityCircuit, dotProduct_eq_parityOn,
    decide_eq_true_eq, filter_mem_eq_inter, univ_inter,
    signVal_xor, ← chi_eq_signVal_parityOn]
  simp only [empiricalCoeff, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hm), zero_mul]

/-- One vote is written per mask and example. -/
theorem length_spectrumVotes (L : List (List Bool))
    (e : LabeledSample (BitString n) Bool m) :
    (spectrumVotes (spectrumInput L e)).length = L.length * m := by
  simp [spectrumVotes, spectrumInput, sampleSystem, List.length_flatMap]

/-- The deterministic learner on a supplied family of masks and a fresh uniform batch.
The requested accuracy determines how many examples suffice. -/
@[expose] def spectrumSampleLearner (n m : ℕ) (L : List (List Bool)) :
    SampleCircuitLearner n (fun _ => Unit) (fun _ => m) :=
  fun _ _ e => spectrumCircuit n (spectrumVotes (spectrumInput L e))

/-- **Learning from a known concentrating collection** [O'Donnell, Theorem 3.29][ODonnell2014].
Given the collection and a fresh batch of labeled examples, `spectrumVotes` emits the code of
a circuit learning every target concentrated on that collection. The machine takes polynomial
time in the encoded input length, polynomial in `n`, `#T` and `1/ε` at the stated sample count.
Finding the collection is separate, as in the source. -/
theorem learns_spectrumVotes (T : Finset (Finset (Fin n)))
    {L : List (List Bool)} (hL : L.Perm (T.toList.map indicatorList))
    {ε : Accuracy} (hε : 0 < (ε : ℝ)) (hm : 80 * (#T : ℝ) ^ 2 / ε ≤ m) :
    (spectrumSampleLearner n m L).Learns
      {f | ∑ S ∈ Tᶜ, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ (ε : ℝ) / 2} ε := by
  rw [SampleCircuitLearner.learns_iff]
  intro f hf
  have hT : T.Nonempty := by
    by_contra! ht
    simp only [Set.mem_ofPred_eq, ht, compl_empty, sum_fourierCoeff_sq_signVal] at hf
    linarith [ε.property.2]
  have hN : (1 : ℝ) ≤ #T := Nat.one_le_cast.2 (card_pos.mpr hT)
  have hlog : 4 * #T / (ε : ℝ) * Real.log (2 * #T / (1 / 10)) ≤ m := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
      (le_trans ?_ hm)
    exact le_of_eq (by ring)
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (toOuterMeasure_le_ofReal_of_mul_log (by linarith) (by positivity) (by norm_num) hlog
      fun hm' => ?_)
  have h := uniform_lt_uniformError_signRound_empiricalCoeff_le f T hT hm' hf
  rw [← PMF.uniformOfFintype_prod_map_snd (α := Unit), PMF.toOuterMeasure_map_apply] at h
  simp only [spectrumSampleLearner, eval_spectrumCircuit T hL _ hm']
  refine h.trans_eq ?_
  congr 3
  field_simp

end Cslib.MachineLearning.UniformLearning
