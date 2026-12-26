/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.MachineLearning.UniformLearning.MembershipOracle
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.BooleanAnalysis.Affinity
import CslibFrontier.Foundations.BooleanAnalysis.OddForm
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.MajorityVote
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import CslibFrontier.Tactic.RealizePPT

/-!
# Finding a Fourier coefficient of magnitude above one half

For each coordinate, compare the target at uniform points and at the same points
with that coordinate flipped. A strict majority vote recovers the corresponding
bit of the heavy mask. The same sample is reused across coordinates. Replacing the target by its
negation leaves all comparisons unchanged, so negative coefficients work as well.

The strict threshold allows two-query self-correction [BlumLubyRubinfeld1993]
in place of the general list-decoding algorithm [GoldreichLevin1989].

## Main definitions

* `heavyParity` samples uniform points and returns the membership word of the mask.

## Main results

* `isOraclePPTOn_heavyParity` certifies a polynomial clock on a native oracle machine.
* `heavyParity_failure_le` bounds the error of that program at any inverse margin
  parameter `d` with `d ε ≥ 1`. Taking `d = ⌈1/ε⌉` suffices.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.44.
* [M. Blum, M. Luby, R. Rubinfeld, *Self-testing/correcting with applications to numerical
  problems*][BlumLubyRubinfeld1993]
* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset Cslib.Probability Turing.MultiTapeTM

private def difference (mask x : List Bool) : FunctionOracleComp Unit Bool := do
  let y ← List.take 1 <$> ProbOracleComp.query ((), x)
  let z ← List.take 1 <$> ProbOracleComp.query ((), mask.zipWith Bool.xor x)
  pure (y.headD false ^^ z.headD false)

private def recoverBit (xs : List (List Bool)) (mask : List Bool) : FunctionOracleComp Unit Bool :=
  listStrictMajority <$> xs.mapM (difference mask)

private noncomputable def recoverMask (n r : ℕ) : FunctionOracleComp Unit (List Bool) := do
  let xs ← ProbOracleComp.sample (OracleComp.replicate (2 * r) (sampleList n))
  (listSingles n).mapM (recoverBit xs)

/-- Recover a heavy parity in dimension `n` with inverse margin parameter `d`.
The output is its membership word in coordinate order. -/
noncomputable def heavyParity (n d : ℕ) : FunctionOracleComp Unit (List Bool) :=
  recoverMask n (3 * n * d ^ 2)

/-- The uniform oracle machine charges for generating the sample, writing all requests,
reading each reply bit and forming the majority votes. Its clock is polynomial in the
dimension and inverse margin parameter, both supplied in unary. -/
theorem isOraclePPTOn_heavyParity :
    IsOraclePPTOn (encProd encUnary encUnary) (encList encBool)
      (fun p => heavyParity p.1 p.2) := by
  have hread : IsOraclePPTOn (Operation := Unit) encBits encBits
      (fun x => List.take 1 <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hd : IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => difference p.1 p.2) := by
    realize_ppt [difference]
  have hr : IsOraclePPTOn (encProd (encList encBits) encBits) encBool
      (fun p => recoverBit p.1 p.2) := by
    unfold recoverBit
    apply IsOraclePPTOn.map (middle := encList encBool)
    · apply IsOraclePPTOn.mapMWith (item := encBits)
      · realize_ppt
      · apply hd.preprocess (prepare := fun p : (List (List Bool) × List Bool) × List Bool =>
          (p.1.2, p.2))
        realize_ppt
    · exact ComputableInPolyTime.bitsStrictMajority.comp ComputableInPolyTime.listToBits
  unfold heavyParity recoverMask
  apply IsOraclePPTOn.bind_with (middle := encList encBits)
  · realize_ppt
  · apply IsOraclePPTOn.mapMWith (item := encBits)
    · realize_ppt
    · apply hr.preprocess (prepare := fun p : ((ℕ × ℕ) × List (List Bool)) × List Bool =>
        (p.1.2, p.2))
      realize_ppt

variable {n r : ℕ}

private def vote (f : BooleanFunction n) (x : Fin (2 * r) → BitString n) (i : Fin n) : Bool :=
  strictMajorityOn univ fun j => selfCorrect f (Pi.single i true) (x j)

private theorem run_votes (f : BooleanFunction n) (x : Fin (2 * r) → BitString n) :
    (((listSingles n).mapM (recoverBit ((List.ofFn x).map List.ofFn))).run (membershipOracle f)) =
      pure (List.ofFn (vote f x)) := by
  simp only [ProbOracleComp.run_mapM, recoverBit, ProbOracleComp.run_map, difference,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, membershipOracle,
    ProbOracleComp.run_pure, map_pure, pure_bind, List.mapM_pure]
  unfold vote
  simp only [listSingles_eq_ofFn, List.map_ofFn, Function.comp_def, ← ofFn_add, ofList_ofFn,
    listStrictMajority_eq_decide_count, List.length_ofFn, count_true_ofFn, strictMajorityOn,
    selfCorrect, weight, card_univ, Fintype.card_fin, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_lt_mul_left (by decide : 0 < 2)]
  simp

private theorem eval_recoverMask (f : BooleanFunction n) (r : ℕ) :
    ProbComp.eval ((recoverMask n r).run (membershipOracle f)) =
      (PMF.uniformOfFintype (Fin (2 * r) → BitString n)).map
        (fun x => List.ofFn (vote f x)) := by
  rw [recoverMask, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ProbComp.eval_replicate_sampleList]
  simp only [PMF.bind_map, Function.comp_def, run_votes, ProbComp.eval_pure]
  rfl

variable {f : BooleanFunction n} {S : Finset (Fin n)} {ε : ℝ}

private theorem le_card_correct
    (h : 1 / 2 + ε ≤ |fourierCoeff (fun x => signVal (f x)) S|) (i : Fin n) :
    (1 - (1 / 2 - ε)) * (Fintype.card (BitString n) : ℝ) ≤
      #{y | selfCorrect f (Pi.single i true) y = decide (i ∈ S)} := by
  obtain ⟨b, hb⟩ := exists_hammingDist_xor_parityOn_le_of_le_abs_fourierCoeff h
  have he : hammingDist (fun x => b ^^ f x) (parityOn S) =
      hammingDist f (fun x => b ^^ parityOn S x) := by
    unfold hammingDist
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    cases b <;> cases f x <;> cases parityOn S x <;> decide
  rw [← he] at hb
  have hc := one_sub_two_mul_le_expect_selfCorrect hb (Pi.single i true)
  have hxor (y : BitString n) :
      selfCorrect (fun x => b ^^ f x) (Pi.single i true) y =
        selfCorrect f (Pi.single i true) y := by
    simp only [selfCorrect]
    cases b <;> cases f y <;> cases f (Pi.single i true + y) <;> rfl
  simp only [hxor, parityOn_single, Fintype.expect_boole, nnratCast_dens] at hc
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hc
  convert hc using 2
  ring

private theorem card_vote_ne_le (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (h : 1 / 2 + ε ≤ |fourierCoeff (fun x => signVal (f x)) S|) (r : ℕ) (i : Fin n) :
    (#{x : Fin (2 * r) → BitString n | vote f x i ≠ decide (i ∈ S)} : ℝ) ≤
      (1 - 4 * ε ^ 2) ^ r * (Fintype.card (BitString n) : ℝ) ^ (2 * r) := by
  have hc := card_filter_card_filter_le_of_err_lt_half _
    (sub_nonneg.mpr hε') (sub_lt_self _ hε) (le_card_correct h i) r
  rw [show 4 * (1 / 2 - ε) * (1 - (1 / 2 - ε)) = 1 - 4 * ε ^ 2 by ring] at hc
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hc
  intro x hx
  replace hx := (mem_filter.mp hx).2
  unfold vote at hx
  simp only [mem_filter, mem_univ, true_and]
  simpa only [card_univ, Fintype.card_fin, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    using card_filter_eq_le_half_of_strictMajorityOn_ne _ _ _ hx

private theorem mul_pow_le_tenth (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hr : 10 * (n : ℝ) ≤ r * (4 * ε ^ 2)) :
    n * (1 - 4 * ε ^ 2) ^ r ≤ (1 / 10 : ℝ) := by
  set a := 4 * ε ^ 2
  have ha : 0 ≤ a := by positivity
  have ha' : 0 ≤ 1 - a := by dsimp [a]; nlinarith
  rw [le_div_iff₀ (by norm_num), mul_comm _ (10 : ℝ), ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    (hr.trans ((le_add_of_nonneg_left zero_le_one).trans
      (one_add_mul_le_pow (a := a) (by linarith) r))) (pow_nonneg ha' r)) ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (by nlinarith)

/-- **Finding a heavy parity** [O'Donnell, Exercise 3.44][ODonnell2014]. For any mask
whose absolute coefficient exceeds one half by at least `ε`, the oracle algorithm
outputs its characteristic string with probability at least `9/10`. Take `d` to be
the ceiling of `1/ε`. The program is independent of the mask and coefficient sign. -/
theorem heavyParity_failure_le
    (h : 1 / 2 + ε ≤ |fourierCoeff (fun x => signVal (f x)) S|)
    {d : ℕ} (hd : 1 ≤ (d : ℝ) * ε) :
    ((ProbComp.eval ((heavyParity n d).run (membershipOracle f))).toOuterMeasure
      {w | w ≠ List.ofFn fun i => decide (i ∈ S)}).toReal ≤ 1 / 10 := by
  classical
  have hε : 0 < ε := by
    by_contra! hn
    exact (not_le.mpr zero_lt_one)
      (hd.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) hn))
  have hε' : ε ≤ 1 / 2 := by linarith [h.trans (abs_fourierCoeff_signVal_le_one f S)]
  let r := 3 * n * d ^ 2
  have hr : 10 * (n : ℝ) ≤ r * (4 * ε ^ 2) := by
    have hsq : (1 : ℝ) ≤ ((d : ℝ) * ε) ^ 2 := one_le_pow₀ hd
    dsimp only [r]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) n)]
  rw [heavyParity, eval_recoverMask, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype_toReal]
  let bad (i : Fin n) :=
    univ.filter fun x : Fin (2 * r) → BitString n => vote f x i ≠ decide (i ∈ S)
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  refine le_trans (b := (#(univ.biUnion bad) : ℝ)) (Nat.cast_le.mpr (card_le_card ?_)) ?_
  · intro x hx
    refine mem_biUnion.mpr ?_
    by_contra! he
    exact (mem_filter.mp hx).2 (congrArg List.ofFn (funext fun i => by
      by_contra hi
      exact he i (mem_univ _) (mem_filter.mpr ⟨mem_univ _, hi⟩)))
  refine le_trans (Nat.cast_le.mpr (card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun i _ => card_vote_ne_le hε hε' h r i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (mul_pow_le_tenth hε hε' hr) (by positivity)

end Cslib.MachineLearning.UniformLearning
