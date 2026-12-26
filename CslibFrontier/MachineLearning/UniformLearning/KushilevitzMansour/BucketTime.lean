/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.BucketCounter
public import CslibFrontier.MachineLearning.UniformLearning.EmpiricalTime
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Confidence-sensitive estimation of a Fourier bucket weight

## Main results

* `BucketCounter.failure_le` bounds the failure probability for the capped budget.
* `BucketCounter.width_le` bounds the width argument of the machine clock.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.5, p. 84.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.BucketCounter

open BitString Finset Cslib.Probability Turing.MultiTapeTM

variable {n m : ℕ}

/-- Size of the space of ordered triples. -/
@[expose] def population (n : ℕ) : ℕ := 2 ^ n * (2 ^ n * 2 ^ n)

/-- Supply the two masks and the desired number of samples. At the population
size switch to exhaustive enumeration and cap the counter. -/
@[expose] def start (J S : Finset (Fin n)) (m : ℕ) : BucketCounter :=
  ⟨indicatorList J, indicatorList S, decide (population n ≤ m), min m (population n), 0⟩

/-- The full state including both binary counters has width linear in dimension,
independent of the size of the confidence parameter. -/
theorem width_le (J S : Finset (Fin n)) (m : ℕ) : (start J S m).width ≤ 40 * (n + 1) := by
  have hp : population n = 2 ^ (n + (n + n)) := by simp only [population, pow_add]
  have h := length_encNat_mono (min_le_right m (population n))
  rw [hp] at h
  have hb := length_encNat_pow_le 2 (n + (n + n))
  have ht : (encNat 2).length = 2 := by decide
  rw [ht] at hb
  have hz : (encNat 0).length = 0 := by decide
  enc_len [width, start, encBucketCounter_apply, encBucketCounterFields, length_indicatorList, hp]

private def vote (f : BooleanFunction n) (J S : Finset (Fin n)) (t : KMTriplet) : Bool :=
  let (x,y,z) := t
  (f (ofList n (splice (indicatorList J) x z)) ^^ listDot x (indicatorList S)) ^^
    (f (ofList n (splice (indicatorList J) y z)) ^^ listDot y (indicatorList S))

private theorem splice_eq (J : Finset (Fin n)) (x z : BitString n) :
    splice (indicatorList J) (List.ofFn x) (List.ofFn z) = List.ofFn (J.piecewise x z) := by
  refine List.ext_getElem (by simp [splice]) fun i hi hj => ?_
  simp only [splice, List.getElem_zipWith, List.getElem_ofFn, indicatorList, Finset.piecewise]
  split <;> simp_all

private theorem vote_eq (f : BooleanFunction n) (J S : Finset (Fin n))
    (t : KMTriple (Fin n)) :
    signVal (vote f J S (tripleWords t)) =
      signVal (f (J.piecewise t.1 t.2.2)) * chi ℝ S t.1 *
        (signVal (f (J.piecewise t.2.1 t.2.2)) * chi ℝ S t.2.1) := by
  simp only [vote, tripleWords, Prod.map, splice_eq, ofList_ofFn, signVal_xor]
  simp [indicatorList, listDot_ofFn, dotProduct_eq_parityOn, chi_eq_signVal_parityOn]

private def initial (J S : Finset (Fin n)) (mode : Bool) (m r : ℕ) : BucketCounter :=
  ⟨indicatorList J, indicatorList S, mode, m, r⟩

private def answers (f : BooleanFunction n) (J S : Finset (Fin n)) (mode : Bool) :
    ℕ → List KMTriplet → List Bool
  | m + 1, t :: ts =>
    vote f J S (if mode then indexed n m else t) :: answers f J S mode m ts
  | _, _ => []

private theorem run_initial (f : BooleanFunction n) (J S : Finset (Fin n))
    (mode : Bool) (m r : ℕ) :
    ((initial J S mode m r).run).run (membershipOracle f) =
      (fun ts => initial J S mode 0 (r + (answers f J S mode m ts).count true)) <$>
        OracleComp.replicate m (sampleWords n) := by
  induction m generalizing r with
  | zero => simp [run, initial, answers]
  | succ m ih =>
    have hs :
        (step (initial J S mode (m + 1) r)).run (membershipOracle f) =
          (fun t => initial J S mode m
            (if vote f J S (if mode then indexed n m else t) then r + 1 else r)) <$>
              sampleWords n := by
      simp only [step, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_map, ProbOracleComp.run_query, membershipOracle, map_pure, pure_bind,
        ProbOracleComp.run_pure, initial, chooseWords, length_indicatorList, Nat.add_sub_cancel]
      rw [← bind_pure_comp]
      congr 1
    change ProbOracleComp.run (OracleComp.iterate (m + 1) step _) _ = _
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.run_bind, hs, bind_map_left,
      OracleComp.replicate_succ, map_bind]
    congr 1
    funext t
    unfold run at ih
    simp only [initial] at ih ⊢
    rw [ih, Functor.map_map]
    congr 1
    funext ts
    simp only [answers, List.count_cons]
    cases vote f J S (if mode then indexed n m else t) <;> simp [add_assoc, add_comm]

private def enumerate (n : ℕ) : Fin (population n) ≃ KMTriple (Fin n) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (equivFin n).symm
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (equivFin n).symm (equivFin n).symm)))

private theorem indexed_eq (j : Fin (population n)) :
    indexed n j.val = tripleWords (enumerate n j) := by
  let p : Fin (2 ^ n) × Fin (2 ^ n * 2 ^ n) := finProdFinEquiv.symm j
  let q : Fin (2 ^ n) × Fin (2 ^ n) := finProdFinEquiv.symm p.2
  exact congrArg₂ Prod.mk (lowBits_eq_ofFn_equivFin_symm n p.1)
    (congrArg₂ Prod.mk (lowBits_eq_ofFn_equivFin_symm n q.1)
      (lowBits_eq_ofFn_equivFin_symm n q.2))

private theorem answers_ofFn (f : BooleanFunction n) (J S : Finset (Fin n))
    (mode : Bool) (ts : Fin m → KMTriplet) :
    answers f J S mode m (List.ofFn ts) =
      List.ofFn fun j : Fin m => vote f J S (if mode then indexed n j.rev.val else ts j) := by
  induction m with
  | zero => simp [answers]
  | succ m ih =>
    rw [List.ofFn_succ, answers, ih, List.ofFn_succ (n := m)]
    simp [Fin.val_rev]

private theorem tally_answers (f : BooleanFunction n) (J S : Finset (Fin n))
    (mode : Bool) (ω : Fin m → KMTriple (Fin n)) :
    tallyMean m ((answers f J S mode m (List.ofFn fun j => tripleWords (ω j))).count true) =
      (∑ j : Fin m, signVal (vote f J S
        (if mode then indexed n j.rev.val else tripleWords (ω j)))) / m := by
  rw [answers_ofFn, count_true_ofFn, sum_signVal_eq_card_sub_two_mul_weight,
    Fintype.card_fin, tallyMean]

private theorem exhaustive_mean (f : BooleanFunction n) (J S : Finset (Fin n))
    (ω : Fin (population n) → KMTriple (Fin n)) :
    tallyMean (population n)
      ((answers f J S true (population n) (List.ofFn fun j => tripleWords (ω j))).count true) =
        bucketWeight (fun x => signVal (f x)) J S := by
  rw [tally_answers, bucketWeight_eq_expect_sample]
  conv_lhs => rhs; rw [← Fintype.card_fin (population n)]
  rw [← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (Fin.revPerm.trans (enumerate n)) _ _ fun j => ?_
  rw [ite_eq_left rfl, indexed_eq]
  exact vote_eq f J S _

private theorem sample_mean (f : BooleanFunction n) (J S : Finset (Fin n))
    (ω : Fin m → KMTriple (Fin n)) :
    tallyMean m ((answers f J S false m (List.ofFn fun j => tripleWords (ω j))).count true) =
      bucketEstimate f ω J S := by
  rw [tally_answers, bucketEstimate, bucketMean]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact vote_eq f J S _

private theorem eval_initial (f : BooleanFunction n) (J S : Finset (Fin n))
    (mode : Bool) (m : ℕ) :
    ProbComp.eval (((initial J S mode m 0).run).run (membershipOracle f)) =
      (PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).map fun ω =>
        initial J S mode 0
          ((answers f J S mode m (List.ofFn fun j => tripleWords (ω j))).count true) := by
  rw [run_initial, ProbComp.eval_map, ProbComp.eval_replicate_of_uniform _ _ _ (eval_sampleWords n),
    PMF.map_comp]
  simp [Function.comp_def]

/-- **Proposition 3.40** [O'Donnell, p. 84][ODonnell2014]. Read the tally in the
final state relative to the initial number of rounds. Supply the ceiling of the
Hoeffding budget to obtain the linear dependence on log(1/δ). -/
theorem failure_le (f : BooleanFunction n) (J S : Finset (Fin n))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hm : 2 / ε ^ 2 * Real.log (2 / δ) ≤ m) :
    (ProbComp.eval ((start J S m).run.run (membershipOracle f))).toOuterMeasure
      {s | ε ≤ |tallyMean (start J S m).remaining s.negatives -
        bucketWeight (fun x => signVal (f x)) J S|} ≤ ENNReal.ofReal δ := by
  by_cases he : population n ≤ m
  · have hs : start J S m = initial J S true (population n) 0 := by
      simp [start, initial, he]
    rw [hs, eval_initial, PMF.toOuterMeasure_map_apply]
    simp [initial, Set.preimage, exhaustive_mean, not_le.mpr hε]
  · have hs : start J S m = initial J S false m 0 := by
      simp [start, initial, min_eq_left (le_of_not_ge he), he]
    rw [hs, eval_initial, PMF.toOuterMeasure_map_apply]
    simpa only [Set.preimage, Set.mem_ofPred_eq, initial, sample_mean] using
      uniform_abs_bucketEstimate_sub_ge_le_of_log f J S hε hδ hm

end Cslib.MachineLearning.UniformLearning.BucketCounter
