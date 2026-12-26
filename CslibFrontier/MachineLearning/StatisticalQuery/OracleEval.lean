/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Deterministic-Oracle Evaluation and Finite-Family Advantage Bound

Provides the shared acceptance-probability evaluator `acceptProbDet` for randomized adaptive
`ProbOracleComp` decision programs interacting with a deterministic oracle, together with its
structural evaluation laws and the finite-family summed absolute-difference bound
`sum_abs_acceptProbDet_sub_le` used by both `VStat` and `Distributional.MVStat`.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.acceptProbDet`: acceptance probability (probability of
  returning `true`) of a `ProbOracleComp spec Bool` program against a deterministic oracle
  `O : (q : Query) → spec q`.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.acceptProbDet_eq`, `.acceptProbDet_pure`,
  `.acceptProbDet_mem_Icc`, `.acceptProbDet_unif_bind`, `.acceptProbDet_query_bind`: unfolding,
  range, and structural evaluation laws for `acceptProbDet`.
* `Cslib.MachineLearning.StatisticalQuery.sum_abs_acceptProbDet_sub_le`: if at most `B` oracles
  `O i` (`i ∈ s`) disagree with `O₀` on each query `q`, then any `q`-query `ProbOracleComp`
  satisfies `∑ i ∈ s, |acceptProbDet (O i) A - acceptProbDet O₀ A| ≤ q * B`.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

section Eval

variable {Query : Type*} {spec : OracleSpec Query}

/-- Acceptance probability (probability of outputting `true`) of a randomized adaptive
`ProbOracleComp spec Bool` decision program against a deterministic oracle `O`. -/
noncomputable def acceptProbDet (O : (q : Query) → spec q) (A : ProbOracleComp spec Bool) : ℝ :=
  (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (O q)))
    A true).toReal

/-- Unfolding `acceptProbDet`. -/
theorem acceptProbDet_eq (O : (q : Query) → spec q) (A : ProbOracleComp spec Bool) :
    acceptProbDet O A =
      (OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (O q)))
        A true).toReal := by
  rfl

/-- Returning a constant Boolean `b` accepts with probability `1` if `b = true` and `0`
otherwise. -/
theorem acceptProbDet_pure (O : (q : Query) → spec q) (b : Bool) :
    acceptProbDet O (pure b) = if b then 1 else 0 := by
  cases b <;> simp [acceptProbDet_eq]

/-- Every `acceptProbDet` value lies in `[0, 1]`. -/
theorem acceptProbDet_mem_Icc (O : (q : Query) → spec q) (A : ProbOracleComp spec Bool) :
    0 ≤ acceptProbDet O A ∧ acceptProbDet O A ≤ 1 := by
  rw [acceptProbDet_eq]
  exact ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)⟩

/-- Evaluating `acceptProbDet` across a private uniform draw averages over `Fin (m + 1)`. -/
theorem acceptProbDet_unif_bind (O : (q : Query) → spec q) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp spec Bool) :
    acceptProbDet O (OracleComp.query (Sum.inl m) >>= cont) =
      (∑ r : Fin (m + 1), acceptProbDet O (cont r)) / (m + 1 : ℝ) := by
  simp only [acceptProbDet_eq, OracleComp.evalWith_bind, OracleComp.evalWith_query,
    ProbComp.unifOracle, PMF.uniformOfFintype_bind_apply_toReal,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- Evaluating `acceptProbDet` across an external oracle query feeds `O q` to the continuation. -/
theorem acceptProbDet_query_bind (O : (q : Query) → spec q) (q : Query)
    (cont : spec q → ProbOracleComp spec Bool) :
    acceptProbDet O (OracleComp.query (Sum.inr q) >>= cont) =
      acceptProbDet O (cont (O q)) := by
  simp [acceptProbDet_eq, OracleComp.evalWith_bind, OracleComp.evalWith_query, PMF.pure_bind]

/-- Structural induction on a `ProbOracleComp`: if for every query `qry`, at most `B` oracles
`O i` with `i ∈ s` disagree with `O₀` at `qry`, then a `q`-query randomized algorithm's summed
absolute acceptance-probability difference over `i ∈ s` is at most `q * B`. -/
theorem sum_abs_acceptProbDet_sub_le {ι : Type*} (s : Finset ι)
    (O₀ : (q : Query) → spec q) (O : ι → (q : Query) → spec q) {B : ℝ} (hB : 0 ≤ B)
    (hbad : ∀ qry : Query, ({i : ι | i ∈ s ∧ O i qry ≠ O₀ qry}.ncard : ℝ) ≤ B)
    {A : ProbOracleComp spec Bool} {q : ℕ} (hq : A.IsQueryBounded q) :
    ∑ i ∈ s, |acceptProbDet (O i) A - acceptProbDet O₀ A| ≤ (q : ℝ) * B := by
  classical
  induction hq with
  | pure b n =>
    simp only [acceptProbDet_pure, sub_self, abs_zero, sum_const_zero]
    positivity
  | liftBind call cont n _ ih =>
    cases call with
    | inl m =>
      have hmpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      dsimp only [Sum.elim_inl]
      rw [add_zero]
      have hstep : ∑ i ∈ s, |acceptProbDet (O i) (OracleComp.query (Sum.inl m) >>= cont) -
          acceptProbDet O₀ (OracleComp.query (Sum.inl m) >>= cont)| ≤
          (∑ r : Fin (m + 1), ∑ i ∈ s,
            |acceptProbDet (O i) (cont r) - acceptProbDet O₀ (cont r)|) / (m + 1 : ℝ) := by
        rw [le_div_iff₀ hmpos, sum_comm, sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [acceptProbDet_unif_bind, acceptProbDet_unif_bind, ← sub_div, ← sum_sub_distrib,
          abs_div, abs_of_pos hmpos, div_mul_cancel₀ _ hmpos.ne']
        exact abs_sum_le_sum_abs _ _
      exact hstep.trans ((div_le_div_of_nonneg_right (sum_le_sum fun r _ => ih r) hmpos.le).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          mul_div_cancel_left₀ _ hmpos.ne']))
    | inr qry =>
      dsimp only [Sum.elim_inr]
      have hpt (i : ι) : |acceptProbDet (O i) (OracleComp.query (Sum.inr qry) >>= cont) -
          acceptProbDet O₀ (OracleComp.query (Sum.inr qry) >>= cont)| ≤
          (if O i qry ≠ O₀ qry then (1 : ℝ) else 0) +
            |acceptProbDet (O i) (cont (O₀ qry)) - acceptProbDet O₀ (cont (O₀ qry))| := by
        rw [acceptProbDet_query_bind, acceptProbDet_query_bind]
        by_cases hne : O i qry ≠ O₀ qry
        · rw [ite_eq_left hne]
          have ⟨h1a, h1b⟩ := acceptProbDet_mem_Icc (O i) (cont (O i qry))
          have ⟨h2a, h2b⟩ := acceptProbDet_mem_Icc O₀ (cont (O₀ qry))
          have habs : |acceptProbDet (O i) (cont (O i qry)) -
              acceptProbDet O₀ (cont (O₀ qry))| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          linarith [abs_nonneg
            (acceptProbDet (O i) (cont (O₀ qry)) - acceptProbDet O₀ (cont (O₀ qry)))]
        · rw [ite_eq_right hne, not_not.mp hne, zero_add]
      have hbad_sum : ∑ i ∈ s, (if O i qry ≠ O₀ qry then (1 : ℝ) else 0) =
          ({i : ι | i ∈ s ∧ O i qry ≠ O₀ qry}.ncard : ℝ) := by
        rw [Finset.sum_boole, ← Set.ncard_coe_finset, Finset.coe_filter]
      calc _ ≤ ({i : ι | i ∈ s ∧ O i qry ≠ O₀ qry}.ncard : ℝ) +
              ∑ i ∈ s, |acceptProbDet (O i) (cont (O₀ qry)) - acceptProbDet O₀ (cont (O₀ qry))| :=
            (sum_le_sum fun i _ => hpt i).trans_eq (by rw [sum_add_distrib, hbad_sum])
        _ ≤ B + (n : ℝ) * B := add_le_add (hbad qry) (ih (O₀ qry))
        _ = ((n + 1 : ℕ) : ℝ) * B := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end Eval

end Cslib.MachineLearning.StatisticalQuery
