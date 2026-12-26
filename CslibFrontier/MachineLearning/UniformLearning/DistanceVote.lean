/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Krawtchouk
public import CslibFrontier.MachineLearning.UniformLearning.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single batch and a distance-weighted vote for the Low-Degree Algorithm

Swapping the sums in the empirical expansion turns the hypothesis into a weighted
vote of the labels. Each degree contributes a binary Krawtchouk polynomial in the
distance from the example to the query.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.41.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {m : ℕ}

private theorem sum_chi_le_eq_sum_krawtchouk (t : ℕ) (x y : ι → Bool) :
    ∑ S with #S ≤ t, chi ℝ S x * chi ℝ S y =
      ∑ j ∈ range (t + 1), (Code.krawtchouk (Fintype.card ι) j).eval (hammingDist x y : ℝ) := by
  simp only [← chi_add, hammingDist_eq_weight_add,
    Code.krawtchouk_eval_weight_eq_sum_powersetCard]
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (t + 1))
    fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2)]
  refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  exact ⟨And.right, fun h => ⟨h ▸ Nat.le_of_lt_succ (mem_range.mp hj), h⟩⟩

/-- **A distance-weighted vote** [O'Donnell, Exercise 3.41(b)][ODonnell2014].
The weight assigned to a label is the sum of the first `t+1` Krawtchouk polynomials
at the Hamming distance, divided by the batch size. -/
theorem lowDegreeHypothesis_eq_signRound_distance_vote (t : ℕ)
    (e : LabeledSample (ι → Bool) Bool m) :
    lowDegreeHypothesis t e = signRound fun y =>
      ∑ i, ((∑ j ∈ range (t + 1), (Code.krawtchouk (Fintype.card ι) j).eval
        (hammingDist (e i).1 y : ℝ)) / m) * signVal (e i).2 := by
  unfold lowDegreeHypothesis
  refine congrArg signRound (funext fun y => ?_)
  simp only [empiricalCoeff, div_mul_eq_mul_div, ← sum_div]
  conv_lhs => simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine congrArg (· / (m : ℝ)) (sum_congr rfl fun i _ => ?_)
  rw [← mul_sum, sum_chi_le_eq_sum_krawtchouk, mul_comm]

private theorem card_le_two_add_sq_pow (t : ℕ) :
    #{S : Finset ι | #S ≤ t} ≤ 2 + (Fintype.card ι ^ t) ^ 2 := by
  by_cases hn : Fintype.card ι ≤ 1
  · refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_finset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans (by simp)
  refine (card_filter_card_le_le_pow t).trans (le_add_left ?_)
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left (by nlinarith) _

variable [DecidableEq ι]

/-- **One batch suffices** [O'Donnell, Exercise 3.41(a)][ODonnell2014]. For the
`N` coefficients of degree at most `t`, one polynomial-size sample gives all
estimates within `√(ε / (4N))` simultaneously except with probability at most
`1/10`. The sample bound is deliberately loose to remove the logarithm. -/
theorem uniform_exists_abs_empiricalCoeff_sub_ge_sqrt_le (t : ℕ)
    (f : (ι → Bool) → Bool) {ε : ℝ} (hε : 0 < ε)
    (hm : 160 * (2 + ((Fintype.card ι : ℝ) ^ t) ^ 2) ^ 2 / ε ≤ m) :
    (PMF.uniformOfFintype (Fin m → ι → Bool)).toOuterMeasure
      {x | ∃ S ∈ ({S : Finset ι | #S ≤ t} : Finset _),
          Real.sqrt (ε / (4 * #{S : Finset ι | #S ≤ t})) ≤
        |empiricalCoeff (examples f x) S - fourierCoeff (fun y => signVal (f y)) S|} ≤
      ENNReal.ofReal (1 / 10) := by
  set T : Finset (Finset ι) := {S : Finset ι | #S ≤ t}
  set N : ℝ := (#T : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.2 (card_filter_card_le_pos t)
  have hN' : N ≤ 2 + ((Fintype.card ι : ℝ) ^ t) ^ 2 := by
    change (#T : ℝ) ≤ _
    exact_mod_cast card_le_two_add_sq_pow (ι := ι) t
  have hlog : 8 * N / ε * Real.log (2 * N / (1 / 10)) ≤ m := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
      (le_trans ?_ hm)
    rw [show 8 * N / ε * (2 * N / (1 / 10)) = 160 * N ^ 2 / ε by ring]
    gcongr
  refine toOuterMeasure_le_ofReal_of_mul_log (by linarith) (by positivity) (by norm_num) hlog
    fun hm' => (uniform_exists_abs_empiricalCoeff_sub_ge_le hm' f T
      (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sq_sqrt (by positivity)]
  congr 1
  change N * (2 * Real.exp (-(m * (ε / (4 * N))) / 2)) = _
  rw [show -(m * (ε / (4 * N))) / 2 = -(m / (8 * N / ε)) by field_simp; ring]
  ring

end Cslib.MachineLearning.UniformLearning
