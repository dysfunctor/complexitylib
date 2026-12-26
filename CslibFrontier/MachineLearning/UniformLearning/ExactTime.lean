/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.ExactLowDegree
public import CslibFrontier.MachineLearning.UniformLearning.KnownSpectrum
public import CslibFrontier.MachineLearning.UniformLearning.ExactMasks
import CslibFrontier.MachineLearning.UniformLearning.EmpiricalTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Exact low-degree learning by a streaming multitape machine

For each accepted tuple the machine computes a rounded coefficient numerator
and writes that many signed parity instructions. One strict majority combines
the terms. This allows a single pass over the exponentially many tuples.

## Main definitions

* `exactVotes` constructs the list of signed terms from the scale and labeled examples.
* `exactBudget` is the number of random examples requested by the learner.
* `exactTime` is the clock for generating the circuit code.

## Main results

* `computableInO_exactRequest` computes the rounding scale and sample count.
* `exactVotes_learns` gives zero error with probability at least nine tenths.
* `exactTime_le` bounds the clock at the computed sample count.
* `computableInO_exactVotes` times enumeration, rounding and circuit output.
* `eval_exactVotes` identifies this circuit with the exact low-degree hypothesis.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.4, p. 82.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability Turing.MultiTapeTM Circuits
open Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

variable {n m k : ℕ}

/-- Framed unary degree and scale followed by the unary width and framed labeled rows. -/
abbrev encExactBatch := encProd encUnary (encProd encUnary Dense.encInput)

private def numerator (b m r : ℕ) : ℤ :=
  round (((m : ℚ) - 2 * r) / m * b)

private theorem numerator_le (b m r : ℕ) (hr : r ≤ m) :
    (numerator b m r).natAbs ≤ b + 1 := by
  have hm : |((m : ℚ) - 2 * r) / m| ≤ 1 := by
    by_cases h : m = 0
    · simp [h]
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) m), div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith [show (r : ℚ) ≤ m by exact_mod_cast hr]
  let q := ((m : ℚ) - 2 * r) / m * b
  have hq : |q| ≤ b := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) b)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg b) hm
  have ht : |(round q : ℚ)| ≤ (b : ℚ) + 1 := by
    rw [abs_le] at hq ⊢
    have hh := abs_le.mp (abs_sub_round q)
    constructor <;> linarith
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at ht
  exact_mod_cast ht

private def tallyAt (s : Dense.Input) (w : List Bool) :=
  coefficientTally (w, s.rows.map fun r => (r.coeffs, r.rhs))

private def block (p : (ℕ × ℕ × Dense.Input) × List Bool) : Dense.System :=
  let z := numerator p.1.2.1 p.1.2.2.rows.length (tallyAt p.1.2.2 p.2)
  List.replicate z.natAbs ⟨p.2, decide (z < 0)⟩

open ComputableInPolyTime in
private theorem block_poly :
    ComputableInPolyTime block (encProd encExactBatch encBits) Dense.encSystem := by
  let e := encProd encExactBatch encBits
  have hb : ComputableInPolyTime (fun p => p.1.2.1) e encUnary := by
    unfold e encExactBatch
    polytime
  have hm : ComputableInPolyTime (fun p => p.1.2.2.rows.length) e encUnary := by
    unfold e encExactBatch
    polytime
  have hr : ComputableInPolyTime (fun p => tallyAt p.1.2.2 p.2) e encUnary := by
    unfold e encExactBatch tallyAt coefficientTally
    simp only [List.map_map, Function.comp_def]
    polytime
  have hm' := rat_natCast.comp (unary_to_binary.comp hm)
  have hr' := rat_natCast.comp (unary_to_binary.comp hr)
  have hb' := rat_natCast.comp (unary_to_binary.comp hb)
  have hz := rat_round' (rat_mul' (rat_div' (rat_sub' hm' (rat_mul' (const 2) hr')) hm') hb')
  have hsg := intBin_lt' hz (const 0)
  have hcount := binary_to_unary_bounded (intBin_natAbs.comp hz)
    (bound := fun p => p.1.2.1 + 1) (by polytime) fun p => by
      apply numerator_le
      unfold tallyAt coefficientTally
      exact List.count_le_length.trans (by simp)
  unfold block numerator
  apply ComputableInPolyTime.replicate hcount
  polytime

/-- The circuit code produced by the exact learner with supplied degree and scale. -/
def exactVotes (p : ℕ × ℕ × Dense.Input) : Dense.System :=
  let (degree, _, batch) := p
  (exactMasks batch.width degree).flatMap fun w => block (p, w)

/-- Clock linear in the size of the tuple space and polynomial in the batch
length, dimension and degree. -/
@[expose] def exactTime (d : ℕ) (p : ℕ × ℕ × Dense.Input) : ℕ :=
  let (degree, _, batch) := p
  linearPolyBox 0 ((batch.width + 1) ^ degree)
    ((encExactBatch p).length + (degree + 1) * (batch.width + 1)) d

/-- One machine runs on all inputs, including empty batches and rows of inconsistent width. -/
theorem computableInO_exactVotes :
    ∃ d, ComputableInOWithOutput exactVotes encExactBatch Dense.encSystem
      (exactTime d) (exactTime d) :=
  computableInO_exactMasks_flatMap (dim := fun p : ℕ × ℕ × Dense.Input => p.2.2.width)
    (deg := Prod.fst)
    (by unfold encExactBatch; polytime) (by unfold encExactBatch; polytime) block_poly

private theorem scaled_tally (b : ℕ) (S : Finset (Fin n))
    (e : LabeledSample (BitString n) Bool m) :
    numerator b (sampleSystem e).rows.length (tallyAt (sampleSystem e) (indicatorList S)) =
      round (empiricalCoeff e S * b) := by
  rw [← tallyMean_coefficientTally, numerator, ← Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono,
    Rat.coe_castHom]
  simp only [tallyAt, coefficientBatch, sampleSystem, List.length_ofFn, List.map_ofFn,
    Function.comp_def, tallyMean, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast,
    Rat.cast_ofNat]

private theorem signed_count (z : ℤ) :
    (z.natAbs : ℝ) * signVal (decide (z < 0)) = z := by
  cases z with
  | ofNat a => simp [show ¬ (a : ℤ) < 0 by omega]
  | negSucc a => simp

/-- On every labeled batch the signed-parity majority circuit evaluates to
the exact low-degree algorithm, including its tie convention. -/
theorem eval_exactVotes (k : ℕ) (e : LabeledSample (BitString n) Bool m) :
    (fun x => (spectrumCircuit n (exactVotes (k, 2 ^ (k - 1), sampleSystem e))).eval
      Boolean.interpretation x 0) = exactLowDegreeHypothesis k e := by
  funext x
  rw [Bool.eq_iff_iff, eval_spectrumCircuit_iff, exactLowDegreeHypothesis, signRound_apply,
    decide_eq_true_eq]
  have hp := (exactMasks_perm n k).flatMap_right
    (fun w => block ((k, 2 ^ (k - 1), sampleSystem e), w))
  simp only [exactVotes]
  rw [show (sampleSystem e).width = n from rfl, (hp.map _).sum_eq]
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def, sum_map_toList, block, scaled_tally, List.map_replicate,
    List.sum_replicate, nsmul_eq_mul, signVal_xor, ← mul_assoc, signed_count,
    Nat.cast_pow, Nat.cast_ofNat]
  simp only [eval_parityCircuit, indicatorList, dotProduct_eq_parityOn,
    decide_eq_true_eq, filter_mem_eq_inter, univ_inter]
  simp only [← chi_eq_signVal_parityOn, div_mul_eq_mul_div, ← sum_div]
  rw [div_lt_iff₀ (by positivity), zero_mul]

/-- Sample count sufficient for failure probability 1/10 even when taking a
union bound over the entire cube. -/
@[expose] def exactBudget (n k : ℕ) := 2 * (2 ^ k) ^ 2 * (20 + 2 * n)

/-- From the dimension and degree in unary, compute the unary rounding scale and
the number of examples to request. In both pairs the first component is framed.
The time and space bounds are polynomial in the dimension and `2 ^ k`. -/
theorem computableInO_exactRequest :
    ∃ C D : ℕ, ComputableInOWithOutput
      (fun p : ℕ × ℕ => (2 ^ (p.2 - 1), exactBudget p.1 p.2))
      (encProd encUnary encUnary) (encProd encUnary encUnary)
      (fun p => C * 2 ^ (D * (p.2 - 1)) * (2 * p.1 + 1 + p.2 + 1) ^ D)
      (fun p => C * 2 ^ (D * (p.2 - 1)) * (2 * p.1 + 1 + p.2 + 1) ^ D) := by
  let plan := fun p : (ℕ × ℕ) × ℕ =>
    (p.2, 2 * (if p.1.2 = 0 then 1 else 2 * p.2) ^ 2 * (20 + 2 * p.1.1))
  have hp : ComputableInPolyTime plan (encProd (encProd encUnary encUnary) encUnary)
      (encProd encUnary encUnary) := by
    unfold plan
    simp only [sq]
    polytime
  obtain ⟨C, D, h⟩ := hp.exists_computableInO_pad (ν := fun p => p.2 - 1) (by polytime)
  simp only [Encoding.length_encProd, encUnary_apply, List.length_replicate] at h
  refine ⟨C, D, h.of_enc_eq ?_⟩
  rintro ⟨n, _ | k⟩
  · simp [plan, exactBudget]
  · simp [plan, exactBudget, pow_succ']

/-- **Theorem 3.36** [O'Donnell, p. 82][ODonnell2014]. From the requested
batch of independent uniform examples the machine produces a circuit with
zero error except with probability at most 1/10. -/
theorem exactVotes_learns (hm : exactBudget n k ≤ m) :
    Learns (fun e : LabeledSample (BitString n) Bool m => fun x =>
      (spectrumCircuit n (exactVotes (k, 2 ^ (k - 1), sampleSystem e))).eval
        Boolean.interpretation x 0)
      {f | (fun x => signVal (f x)) ∈ lowDegree ℝ (Fin n) k} 0 (1 / 10) := by
  have he : (fun e : LabeledSample (BitString n) Bool m => fun x =>
      (spectrumCircuit n (exactVotes (k, 2 ^ (k - 1), sampleSystem e))).eval
        Boolean.interpretation x 0) = exactLowDegreeLearner (Fin n) k m :=
    funext (eval_exactVotes k)
  rw [he]
  by_cases hk : 1 ≤ k
  case neg =>
    have hm' : 0 < m := lt_of_lt_of_le (by unfold exactBudget; positivity) hm
    rw [show k = 0 by omega, learns_iff]
    intro f hf
    simp [exactLowDegreeLearner, exactLowDegreeHypothesis_zero hm' hf, uniformError_self]
  apply exactLowDegreeLearner_learns hk (by norm_num)
  let T := univ.filter fun S : Finset (Fin n) => #S ≤ k
  have hN : (0 : ℝ) < #T := Nat.cast_pos.mpr (card_filter_card_le_pos k)
  have hc : (#T : ℝ) ≤ 2 ^ n := by
    have h := card_le_univ T
    rw [Fintype.card_finset, Fintype.card_fin] at h
    exact_mod_cast h
  have hl : Real.log (2 * (#T : ℝ) / (1 / 10)) ≤ 20 + 2 * n := by
    rw [show 2 * (#T : ℝ) / (1 / 10) = 20 * #T by ring]
    refine (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 20))).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 20),
      mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2))
        (Nat.cast_nonneg (α := ℝ) n)]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  rw [show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  exact_mod_cast hm

/-- At the stated budget, one factor of the clock is n^k + 1 and the rest
is a polynomial in n and 2^k, including the scale and the full sample encoding. -/
theorem exactTime_le (d k : ℕ) (e : LabeledSample (BitString n) Bool (exactBudget n k)) :
    exactTime d (k, 2 ^ (k - 1), sampleSystem e) ≤
      (n ^ k + 1) * (2 ^ k + 1) *
        (2 * 2 ^ k + 1 + (2 * 2 ^ k + 1 +
          (2 * n + 1 + exactBudget n k * (2 * (2 * n + 2) + 1))) +
          (2 ^ k + 1) * (n + 1) + 1) ^ d := by
  have hk : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
  have hb : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hp : (n + 1) ^ k + 1 ≤ (n ^ k + 1) * (2 ^ k + 1) := by
    by_cases hn : n = 0
    · rw [hn, zero_add, one_pow]
      exact (Nat.add_le_add_right (Nat.one_le_pow _ _ (by decide)) 1).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have he := Nat.pow_le_pow_left (show n + 1 ≤ n * 2 by omega) k
    rw [mul_pow] at he
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, one_mul]
    omega
  simp only [exactTime, linearPolyBox, encExactBatch]
  rw [zero_add, Encoding.length_encProd, Encoding.length_encProd]
  simp only [encUnary_apply, List.length_replicate, length_sampleSystem,
    show (sampleSystem e).width = n from rfl]
  apply Nat.mul_le_mul hp
  apply Nat.pow_le_pow_left
  gcongr

end Cslib.MachineLearning.UniformLearning
