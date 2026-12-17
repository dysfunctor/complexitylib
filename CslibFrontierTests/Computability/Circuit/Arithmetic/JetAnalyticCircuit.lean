/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Truncated Polynomial Jets and Analytic Oracle Circuits

Plain-`import` client witnesses exercising `Cslib.Circuits.Arithmetic.JetAnalyticCircuit` over `ℚ`:

* Truncated geometric inversion `invTrunc 3 (1 - X 0) = 1 + X 0 + X 0 ^ 2 + X 0 ^ 3` and its
  `mulTrunc` inverse check.
* Truncated exponential `expTrunc 2 (X 0 + X 1)` multiplicative addition law and expansion.
* Fractional power `powOneAddTrunc 2 (1 / 2) (X 0) = 1 + (1 / 2) • X 0 + (-1 / 8) • X 0 ^ 2`
  whose degree-`2` truncated square equals `1 + X 0`, plus the `expTrunc`/`logOneAddTrunc` inverse
  identity.
* Concrete origin-well-formed `JetAnalyticCircuit ℚ (Fin 2)` witnesses for `(1 + x₀) / (1 - x₁)`
  and `exp(x₀) * (1 + x₁) ^ (1 / 2)`, checking `IsOriginWellFormed`, gate counts, depth, and
  `evalJet_trunc_mono` (`D₁ = 1 ≤ 2 = D₂`).
* Negative ill-formed witness `1 / x₀` failing `IsOriginRegular` and `IsOriginWellFormed 2`.
* Exact `ofSPCircuit` simulation check on a concrete `SPCircuit ℚ 2` (both faithful at `D = 2` and
  truncated at `D = 1`), plus a constant `σ = Empty` circuit witness.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.JetAnalyticCircuit

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Section 1: Concrete Jet Algebra and Analytic Oracle Witnesses over `ℚ` -/

private theorem truncateTotalDegree_X_pow_le {σ : Type*} (D k : ℕ) (hk : k ≤ D) (x : σ) :
    truncateTotalDegree D (X x ^ k : MvPolynomial σ ℚ) = X x ^ k :=
  truncateTotalDegree_eq_self ((totalDegree_X_pow x k).trans_le hk)

/-- Truncated geometric inverse of `1 - X 0` up to degree `3` is `1 + X 0 + X 0 ^ 2 + X 0 ^ 3`. -/
theorem invTrunc_one_sub_X_deg3 :
    invTrunc 3 (1 - X 0 : MvPolynomial (Fin 1) ℚ) = 1 + X 0 + X 0 ^ 2 + X 0 ^ 3 := by
  have hreg : IsOriginRegular (1 - X 0 : MvPolynomial (Fin 1) ℚ) := by
    rw [isOriginRegular_iff_ne_zero, map_sub, map_one, MvPolynomial.constantCoeff_X, sub_zero]
    exact one_ne_zero
  have hdeg : (1 + X 0 + X 0 ^ 2 + X 0 ^ 3 : MvPolynomial (Fin 1) ℚ).totalDegree ≤ 3 := by
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_X_pow]))
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_X_pow]; omega))
    exact (totalDegree_add _ _).trans (max_le (by simp) (by rw [totalDegree_X]; omega))
  have hmul : mulTrunc 3 (1 - X 0 : MvPolynomial (Fin 1) ℚ) (1 + X 0 + X 0 ^ 2 + X 0 ^ 3) = 1 := by
    rw [mulTrunc_def]
    have halg : (1 - X 0 : MvPolynomial (Fin 1) ℚ) * (1 + X 0 + X 0 ^ 2 + X 0 ^ 3) =
        1 - X 0 ^ 4 := by ring
    rw [halg]
    have hsub := map_sub (truncateTotalDegreeₗ (V := Fin 1) (R := ℚ) 3) 1 (X 0 ^ 4)
    simp only [truncateTotalDegreeₗ_apply, truncateTotalDegree_one] at hsub
    rw [hsub, ← powTrunc_def, powTrunc_eq_zero_of_hasZeroConst (hasZeroConst_X 0) (by omega),
      sub_zero]
  exact (eq_invTrunc_of_mulTrunc_eq_one hreg hdeg hmul).symm

/-- Direct `mulTrunc` verification for `invTrunc 3 (1 - X 0)`. -/
theorem mulTrunc_one_sub_X_deg3 :
    mulTrunc 3 (1 - X 0 : MvPolynomial (Fin 1) ℚ) (1 + X 0 + X 0 ^ 2 + X 0 ^ 3) = 1 := by
  rw [← invTrunc_one_sub_X_deg3]
  refine mulTrunc_invTrunc_self 3 ?_
  rw [isOriginRegular_iff_ne_zero, map_sub, map_one, MvPolynomial.constantCoeff_X, sub_zero]
  exact one_ne_zero

/-- Explicit degree-`2` exponential jet of `X 0`. -/
theorem expTrunc_deg2_X0 :
    expTrunc 2 (X 0 : MvPolynomial (Fin 2) ℚ) = 1 + X 0 + (1 / 2 : ℚ) • X 0 ^ 2 := by
  rw [expTrunc_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    powTrunc_zero, powTrunc_one, powTrunc_def,
    truncateTotalDegree_X_of_pos (by omega : 1 ≤ 2), truncateTotalDegree_X_pow_le 2 2 le_rfl]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, one_smul, one_div]

/-- Multiplicative addition identity for `expTrunc 2 (X 0 + X 1)`. -/
theorem expTrunc_deg2_add :
    expTrunc 2 (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) =
      mulTrunc 2 (expTrunc 2 (X 0)) (expTrunc 2 (X 1)) :=
  expTrunc_add 2 (hasZeroConst_X 0) (hasZeroConst_X 1)

/-- Explicit degree-`2` binomial jet `(1 + X 0) ^ (1 / 2)`. -/
theorem powOneAddTrunc_half_deg2 :
    powOneAddTrunc 2 (1 / 2 : ℚ) (X 0 : MvPolynomial (Fin 1) ℚ) =
      1 + (1 / 2 : ℚ) • X 0 + (-1 / 8 : ℚ) • X 0 ^ 2 := by
  rw [powOneAddTrunc_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h2 : genBinom (1 / 2 : ℚ) 2 = -1 / 8 := by
    rw [genBinom_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  rw [genBinom_zero, genBinom_one, h2, powTrunc_zero, powTrunc_one, one_smul, powTrunc_def,
    truncateTotalDegree_X_of_pos (by omega : 1 ≤ 2), truncateTotalDegree_X_pow_le 2 2 le_rfl]

/-- Squaring `(1 + X 0) ^ (1 / 2)` in the degree-`2` jet ring yields `1 + X 0`. -/
theorem mulTrunc_powOneAddTrunc_half_sq :
    mulTrunc 2 (powOneAddTrunc 2 (1 / 2 : ℚ) (X 0 : MvPolynomial (Fin 1) ℚ))
      (powOneAddTrunc 2 (1 / 2 : ℚ) (X 0)) = 1 + X 0 := by
  rw [← powOneAddTrunc_add_exp 2 (1 / 2) (1 / 2) (hasZeroConst_X 0)]
  have hhalf : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num
  rw [hhalf, powOneAddTrunc_one_exp (by omega : 1 ≤ 2),
    truncateTotalDegree_X_of_pos (by omega : 1 ≤ 2)]

/-- `expTrunc 2 (logOneAddTrunc 2 (X 0)) = 1 + X 0`. -/
theorem expTrunc_logOneAddTrunc_deg2 :
    expTrunc 2 (logOneAddTrunc 2 (X 0 : MvPolynomial (Fin 1) ℚ)) = 1 + X 0 := by
  rw [expTrunc_logOneAddTrunc 2 (hasZeroConst_X 0),
    truncateTotalDegree_X_of_pos (by omega : 1 ≤ 2)]

/-! ### Section 2: Concrete `JetAnalyticCircuit` Witnesses -/

/-- Circuit computing `(1 + x₀) / (1 - x₁)` over `ℚ` in `5` nodes (`1` division, `0` oracles). -/
def ratCircuit : JetAnalyticCircuit ℚ (Fin 2) where
  numNodes := 5
  gates := fun k =>
    match k.val, k.isLt with
    | 0, _ => .var 0
    | 1, _ => .var 1
    | 2, _ => .sum 1 [(⟨0, by omega⟩, 1)]
    | 3, _ => .sum 1 [(⟨1, by omega⟩, -1)]
    | 4, _ => .regDiv ⟨2, by omega⟩ ⟨3, by omega⟩
  output := ⟨4, by omega⟩

private theorem ratCircuit_node0 (D : ℕ) :
    ratCircuit.evalJetNode D ⟨0, by decide⟩ = truncateTotalDegree D (X 0) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  exact JetAnalyticGate.evalJet_var D _ 0

private theorem ratCircuit_node1 (D : ℕ) :
    ratCircuit.evalJetNode D ⟨1, by decide⟩ = truncateTotalDegree D (X 1) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  exact JetAnalyticGate.evalJet_var D _ 1

private theorem ratCircuit_node2 (D : ℕ) :
    ratCircuit.evalJetNode D ⟨2, by decide⟩ = 1 + truncateTotalDegree D (X 0) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  change (JetAnalyticGate.sum (1 : ℚ) [(⟨0, by decide⟩, 1)]).evalJet D _ = _
  simp only [JetAnalyticGate.evalJet_sum, map_one, List.map_cons, List.map_nil, one_smul,
    List.sum_cons, List.sum_nil, add_zero, ratCircuit_node0]

private theorem ratCircuit_node3 (D : ℕ) :
    ratCircuit.evalJetNode D ⟨3, by decide⟩ = 1 - truncateTotalDegree D (X 1) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  change (JetAnalyticGate.sum (1 : ℚ) [(⟨1, by decide⟩, -1)]).evalJet D _ = _
  simp only [JetAnalyticGate.evalJet_sum, map_one, List.map_cons, List.map_nil, neg_smul, one_smul,
    List.sum_cons, List.sum_nil, add_zero, ratCircuit_node1, sub_eq_add_neg]

/-- `ratCircuit` is origin-well-formed, oracle-free, has `divCount = 1`, and `depth = 2`. -/
theorem ratCircuit_structure_and_wf :
    ratCircuit.IsOriginWellFormed 2 ∧
      ratCircuit.IsOracleFree ∧
      ratCircuit.divCount = 1 ∧
      ratCircuit.depth = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [JetAnalyticCircuit.isOriginWellFormed_iff]
    intro k
    fin_cases k
    · trivial
    · trivial
    · trivial
    · trivial
    · change IsOriginRegular (ratCircuit.evalJetNode 2 ⟨3, by decide⟩)
      rw [ratCircuit_node3, isOriginRegular_iff_ne_zero, map_sub, map_one,
        constantCoeff_truncateTotalDegree, MvPolynomial.constantCoeff_X, sub_zero]
      exact one_ne_zero
  · rw [JetAnalyticCircuit.isOracleFree_iff]
    intro k
    fin_cases k <;> simp [ratCircuit]
  · rw [JetAnalyticCircuit.divCount_eq]
    have hfilt :
        (Finset.univ.filter fun k : Fin ratCircuit.numNodes =>
            (ratCircuit.gates k).isRegDiv = true) = {⟨4, by decide⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases k <;> simp [ratCircuit]
    rw [hfilt, Finset.card_singleton]
  · rw [JetAnalyticCircuit.depth_eq]
    have hd0 : ratCircuit.nodeDepth ⟨0, by decide⟩ = 0 := by
      rw [JetAnalyticCircuit.nodeDepth_eq]
      exact JetAnalyticGate.depthStep_var _ 0
    have hd1 : ratCircuit.nodeDepth ⟨1, by decide⟩ = 0 := by
      rw [JetAnalyticCircuit.nodeDepth_eq]
      exact JetAnalyticGate.depthStep_var _ 1
    have hd2 : ratCircuit.nodeDepth ⟨2, by decide⟩ = 1 := by
      rw [JetAnalyticCircuit.nodeDepth_eq]
      change (JetAnalyticGate.sum (1 : ℚ) [(⟨0, by decide⟩, 1)]).depthStep _ = 1
      simp only [JetAnalyticGate.depthStep_sum, List.foldl_cons, List.foldl_nil, hd0, zero_add,
        Nat.max_eq_right (Nat.zero_le 1)]
    have hd3 : ratCircuit.nodeDepth ⟨3, by decide⟩ = 1 := by
      rw [JetAnalyticCircuit.nodeDepth_eq]
      change (JetAnalyticGate.sum (1 : ℚ) [(⟨1, by decide⟩, -1)]).depthStep _ = 1
      simp only [JetAnalyticGate.depthStep_sum, List.foldl_cons, List.foldl_nil, hd1, zero_add,
        Nat.max_eq_right (Nat.zero_le 1)]
    rw [JetAnalyticCircuit.nodeDepth_eq]
    change (JetAnalyticGate.regDiv ⟨2, by decide⟩ ⟨3, by decide⟩).depthStep _ = 2
    simp only [JetAnalyticGate.depthStep_regDiv, hd2, hd3, max_self]

/-- Exact degree-`1` jet evaluation of `ratCircuit` is `1 + X 0 + X 1`, matching truncation from
degree `2`. -/
theorem ratCircuit_evalJet_deg1_and_mono :
    ratCircuit.evalJet 1 = 1 + X 0 + X 1 ∧
      truncateTotalDegree 1 (ratCircuit.evalJet 2) = ratCircuit.evalJet 1 := by
  have h1 : ratCircuit.evalJet 1 = 1 + X 0 + X 1 := by
    rw [JetAnalyticCircuit.evalJet_eq, JetAnalyticCircuit.evalJetNode_eq]
    change (JetAnalyticGate.regDiv ⟨2, by decide⟩ ⟨3, by decide⟩).evalJet 1 _ = _
    rw [JetAnalyticGate.evalJet_regDiv, ratCircuit_node2, ratCircuit_node3,
      truncateTotalDegree_X_of_pos le_rfl, truncateTotalDegree_X_of_pos le_rfl]
    have hinv : invTrunc 1 (1 - X 1 : MvPolynomial (Fin 2) ℚ) = 1 + X 1 := by
      refine (eq_invTrunc_of_mulTrunc_eq_one ?_ ?_ ?_).symm
      · rw [isOriginRegular_iff_ne_zero, map_sub, map_one, MvPolynomial.constantCoeff_X, sub_zero]
        exact one_ne_zero
      · exact (totalDegree_add _ _).trans (max_le (by simp) (by rw [totalDegree_X]))
      · rw [mulTrunc_def, show (1 - X 1 : MvPolynomial (Fin 2) ℚ) * (1 + X 1) = 1 - X 1 ^ 2 by ring]
        have hsub := map_sub (truncateTotalDegreeₗ (V := Fin 2) (R := ℚ) 1) 1 (X 1 ^ 2)
        simp only [truncateTotalDegreeₗ_apply, truncateTotalDegree_one] at hsub
        rw [hsub, ← powTrunc_def, powTrunc_eq_zero_of_hasZeroConst (hasZeroConst_X 1) (by omega),
          sub_zero]
    rw [hinv, mulTrunc_def,
      show (1 + X 0 : MvPolynomial (Fin 2) ℚ) * (1 + X 1) = (1 + X 0 + X 1) + X 0 * X 1 by ring]
    have hadd := map_add (truncateTotalDegreeₗ (V := Fin 2) (R := ℚ) 1) (1 + X 0 + X 1) (X 0 * X 1)
    simp only [truncateTotalDegreeₗ_apply] at hadd
    rw [hadd]
    have hlow : truncateTotalDegree 1 (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℚ) = 1 + X 0 + X 1 :=
      truncateTotalDegree_eq_self ((totalDegree_add _ _).trans
        (max_le ((totalDegree_add _ _).trans (max_le (by simp) (by rw [totalDegree_X])))
          (by rw [totalDegree_X])))
    have hhigh : truncateTotalDegree 1 (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      ext m
      rw [coeff_truncateTotalDegree, AddMonoidAlgebra.coeff_zero, zero_apply]
      split_ifs with hm
      · rw [show (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
            monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by simp [X], coeff_monomial]
        refine ite_eq_right fun h => ?_
        have hdeg : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).degree = 2 := by
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
        rw [← h] at hdeg
        omega
      · rfl
    rw [hlow, hhigh, add_zero]
  exact ⟨h1, ratCircuit.evalJet_trunc_mono (by omega : 1 ≤ 2) ratCircuit_structure_and_wf.1⟩

/-- Analytic oracle circuit computing `exp(x₀) * (1 + x₁) ^ (1 / 2)` over `ℚ`. -/
def analyticCircuit : JetAnalyticCircuit ℚ (Fin 2) where
  numNodes := 5
  gates := fun k =>
    match k.val, k.isLt with
    | 0, _ => .var 0
    | 1, _ => .var 1
    | 2, _ => .exp ⟨0, by omega⟩
    | 3, _ => .pow1p (1 / 2) ⟨1, by omega⟩
    | 4, _ => .mul ⟨2, by omega⟩ ⟨3, by omega⟩
  output := ⟨4, by omega⟩

private theorem analyticCircuit_node0 (D : ℕ) :
    analyticCircuit.evalJetNode D ⟨0, by decide⟩ = truncateTotalDegree D (X 0) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  exact JetAnalyticGate.evalJet_var D _ 0

private theorem analyticCircuit_node1 (D : ℕ) :
    analyticCircuit.evalJetNode D ⟨1, by decide⟩ = truncateTotalDegree D (X 1) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  exact JetAnalyticGate.evalJet_var D _ 1

/-- `analyticCircuit` is origin-well-formed, division-free, has `analyticOracleCount = 2`, and
satisfies truncation monotonicity `D₁ = 1 ≤ 2 = D₂`. -/
theorem analyticCircuit_wf_counts_and_mono :
    analyticCircuit.IsOriginWellFormed 2 ∧
      analyticCircuit.IsDivFree ∧
      analyticCircuit.analyticOracleCount = 2 ∧
      truncateTotalDegree 1 (analyticCircuit.evalJet 2) = analyticCircuit.evalJet 1 := by
  have hwf : analyticCircuit.IsOriginWellFormed 2 := by
    rw [JetAnalyticCircuit.isOriginWellFormed_iff]
    intro k
    fin_cases k
    · trivial
    · trivial
    · change HasZeroConst (analyticCircuit.evalJetNode 2 ⟨0, by decide⟩)
      rw [analyticCircuit_node0, hasZeroConst_truncateTotalDegree_iff]
      exact hasZeroConst_X 0
    · change HasZeroConst (analyticCircuit.evalJetNode 2 ⟨1, by decide⟩)
      rw [analyticCircuit_node1, hasZeroConst_truncateTotalDegree_iff]
      exact hasZeroConst_X 1
    · dsimp only [analyticCircuit]
      rw [JetAnalyticGate.mul_eq]
      trivial
  have hdiv : analyticCircuit.IsDivFree := by
    rw [JetAnalyticCircuit.isDivFree_iff]
    intro k
    fin_cases k <;> simp [analyticCircuit]
  have hor : analyticCircuit.analyticOracleCount = 2 := by
    rw [JetAnalyticCircuit.analyticOracleCount_eq]
    have hfilt :
        (Finset.univ.filter fun k : Fin analyticCircuit.numNodes =>
            (analyticCircuit.gates k).isAnalyticOracle = true) =
          {⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases k <;> simp [analyticCircuit]
    rw [hfilt, Finset.card_pair (by decide)]
  exact ⟨hwf, hdiv, hor, analyticCircuit.evalJet_trunc_mono (by omega : 1 ≤ 2) hwf⟩

/-! ### Section 3: Negative Ill-Formed Witness, `ofSPCircuit` Bridge, and `σ = Empty` -/

/-- Ill-formed division circuit computing `1 / x₀`: denominator `X 0` vanishes at the origin. -/
def illFormedDivCircuit : JetAnalyticCircuit ℚ (Fin 1) where
  numNodes := 3
  gates := fun k =>
    match k.val, k.isLt with
    | 0, _ => .const 1
    | 1, _ => .var 0
    | 2, _ => .regDiv ⟨0, by omega⟩ ⟨1, by omega⟩
  output := ⟨2, by omega⟩

/-- `X 0` is not origin-regular, so `illFormedDivCircuit` fails `IsOriginWellFormed 2`. -/
theorem illFormedDivCircuit_not_wf :
    ¬ IsOriginRegular (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∧
      ¬ illFormedDivCircuit.IsOriginWellFormed 2 := by
  have hnot : ¬ IsOriginRegular (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) := by
    rw [isOriginRegular_iff_ne_zero, MvPolynomial.constantCoeff_X]
    exact not_not.mpr rfl
  refine ⟨hnot, fun hwf => ?_⟩
  have hk :=
    (JetAnalyticCircuit.isOriginWellFormed_iff 2 illFormedDivCircuit).mp hwf ⟨2, by decide⟩
  change IsOriginRegular (illFormedDivCircuit.evalJetNode 2 ⟨1, by decide⟩) at hk
  rw [JetAnalyticCircuit.evalJetNode_eq] at hk
  change IsOriginRegular ((JetAnalyticGate.var (0 : Fin 1)).evalJet 2 _) at hk
  rw [JetAnalyticGate.evalJet_var, isOriginRegular_truncateTotalDegree_iff] at hk
  exact hnot hk

/-- Sample unbounded fan-in circuit computing `x₀ * x₁ + x₀` over `ℚ`. -/
def sampleSPCircuit : SPCircuit ℚ 2 :=
  (SPFormula.add ![1, 1] ![SPFormula.mul ![.input 0, .input 1], .input 0]).toCircuit

/-- `ofSPCircuit sampleSPCircuit` is division-free, oracle-free, origin-well-formed, reproduces
`X 0 * X 1 + X 0` at degree `2`, and truncates it to `X 0` at degree `1`. -/
theorem ofSPCircuit_sample_witness :
    (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).IsDivFree ∧
      (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).IsOracleFree ∧
      (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).IsOriginWellFormed 2 ∧
      (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).evalJet 2 = X 0 * X 1 + X 0 ∧
      (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).evalJet 1 = X 0 := by
  have hpoly : sampleSPCircuit.polynomial = X 0 * X 1 + X 0 := by
    simp only [sampleSPCircuit, SPCircuit.polynomial_toCircuit, SPFormula.polynomial_add,
      SPFormula.polynomial_mul, SPFormula.polynomial_input, Fin.sum_univ_two, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
  have h2 : (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).evalJet 2 = X 0 * X 1 + X 0 := by
    rw [JetAnalyticCircuit.evalJet_ofSPCircuit, hpoly]
    refine truncateTotalDegree_eq_self ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
    · rw [totalDegree_X]; omega
  have h1 : (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).evalJet 1 = X 0 := by
    rw [JetAnalyticCircuit.evalJet_ofSPCircuit, hpoly]
    have hadd := map_add (truncateTotalDegreeₗ (V := Fin 2) (R := ℚ) 1) (X 0 * X 1) (X 0)
    simp only [truncateTotalDegreeₗ_apply, truncateTotalDegree_X_of_pos le_rfl] at hadd
    rw [hadd]
    have hhigh : truncateTotalDegree 1 (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      ext m
      rw [coeff_truncateTotalDegree, AddMonoidAlgebra.coeff_zero, zero_apply]
      split_ifs with hm
      · rw [show (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
            monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by simp [X], coeff_monomial]
        refine ite_eq_right fun h => ?_
        have hdeg : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).degree = 2 := by
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
        rw [← h] at hdeg
        omega
      · rfl
    rw [hhigh, zero_add]
  exact ⟨JetAnalyticCircuit.isDivFree_ofSPCircuit _,
    JetAnalyticCircuit.isOracleFree_ofSPCircuit _,
    JetAnalyticCircuit.isOriginWellFormed_ofSPCircuit 2 _, h2, h1⟩

/-- Constant circuit over `σ = Empty` evaluating to `C 7` at degree `0`. -/
def emptyVarCircuit : JetAnalyticCircuit ℚ Empty where
  numNodes := 1
  gates := fun _ => .const 7
  output := ⟨0, by omega⟩

/-- Witness for `emptyVarCircuit` over `σ = Empty`. -/
theorem emptyVarCircuit_witness :
    emptyVarCircuit.IsOriginWellFormed 0 ∧
      emptyVarCircuit.IsDivFree ∧
      emptyVarCircuit.IsOracleFree ∧
      emptyVarCircuit.evalJet 0 = MvPolynomial.C (7 : ℚ) := by
  have hdiv : emptyVarCircuit.IsDivFree := by
    rw [JetAnalyticCircuit.isDivFree_iff]
    intro k
    exact JetAnalyticGate.isRegDiv_const 7
  have hor : emptyVarCircuit.IsOracleFree := by
    rw [JetAnalyticCircuit.isOracleFree_iff]
    intro k
    exact JetAnalyticGate.isAnalyticOracle_const 7
  have heval : emptyVarCircuit.evalJet 0 = MvPolynomial.C (7 : ℚ) := by
    rw [JetAnalyticCircuit.evalJet_eq, JetAnalyticCircuit.evalJetNode_eq]
    exact JetAnalyticGate.evalJet_const 0 _ 7
  exact ⟨JetAnalyticCircuit.isOriginWellFormed_of_isDivFree_of_isOracleFree 0 hdiv hor,
    hdiv, hor, heval⟩

/-! ### Section 4: Standard-Axiom Guards -/

end CslibFrontierTests.JetAnalyticCircuit
