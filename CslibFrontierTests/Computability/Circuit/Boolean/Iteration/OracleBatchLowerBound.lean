/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Client checks for `CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound`

Concrete witnesses exercising deterministic adaptive `QueryTree` evaluation, query-set tracking,
weakening, finite batched-inversion lower bounds, `PermOracleCircuit` construction and evaluation,
the bit-flip wire lower bound, and non-vacuity of the asymptotic oracle-circuit lower bound.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound

open Cslib Cslib.Circuits Cslib.Circuits.Boolean.Iteration

/-- A 1-query adaptive oracle tree inverting any permutation of `Fin 2` on any 1-tuple. -/
@[expose] def invPerm2Tree (B : Fin 1 ↪ Fin 2) : QueryTree (Fin 2) (Fin 2) (Fin 1 → Fin 2) 1 :=
  .query 0 fun y => .ret fun _ => if y = B 0 then 0 else 1

/-- `invPerm2Tree` correctly inverts every permutation of `Fin 2` on every 1-tuple. -/
theorem invPerm2Tree_correct (π : Equiv.Perm (Fin 2)) (B : Fin 1 ↪ Fin 2) (j : Fin 1) :
    (invPerm2Tree B).eval π j = π.symm (B j) := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  simp only [invPerm2Tree, QueryTree.eval]
  split_ifs with h
  · rw [← h, π.symm_apply_apply]
  · have hne : π.symm (B 0) ≠ 0 := fun h0 => h (by rw [← h0, π.apply_symm_apply])
    exact Fin.ext (by
      have hlt := (π.symm (B 0)).isLt
      have hv : (π.symm (B 0)).val ≠ 0 := fun hv => hne (Fin.ext hv)
      omega)

/-- Concrete `QueryTree` evaluation, query-set accounting, and weakening. -/
theorem invPerm2Tree_eval_queries_weaken :
    let B : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
    let t := invPerm2Tree B
    t.eval (Equiv.swap (0 : Fin 2) 1) 0 = 0 ∧
      t.queries (Equiv.swap (0 : Fin 2) 1) = {0} ∧
      (t.weaken (by omega : 1 ≤ 3)).eval (Equiv.swap (0 : Fin 2) 1) 0 = 0 := by
  refine ⟨?_, rfl, ?_⟩
  · decide
  · simp only [QueryTree.eval_weaken]
    decide

/-- Finite multi-batch compression bound instantiated on `invPerm2Tree`. -/
theorem finite_lower_bound_witness :
    Real.logb 2 ((2 * 1).factorial : ℝ) - ((2 * 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 1 : ℝ)) -
      ((1 * (2 * 1) * (2 * 1 - 1) : ℕ) : ℝ) / ((1 * (2 - 1) : ℕ) : ℝ) *
        (1 + (Nat.clog 2 (2 * 1) : ℝ)) ≤ (0 : ℝ) + 1 := by
  simpa only [Nat.cast_zero] using
    oracle_batch_inversion_finite_lower_bound (N := 2) (k := 1) (r := 2) (S := 0) (Q := 1)
      (by omega) (by omega) (by omega) (by omega)
      (fun _ => Fin.elim0) (fun _ B => invPerm2Tree B) invPerm2Tree_correct

/-- Non-vacuity witness for `oracle_batch_inversion_finite_lower_bound` with strictly positive
left-hand side: at `N = 11, k = 1, r = 10, Q = 0`, `log₂(10!) - 10 > 11`, forcing `11 ≤ S`. -/
theorem finite_lower_bound_nontrivial_advice {S : ℕ}
    (advice : Equiv.Perm (Fin 11) → BitString S)
    (alg : BitString S → (Fin 1 ↪ Fin 11) → QueryTree (Fin 11) (Fin 11) (Fin 1 → Fin 11) 0)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j)) :
    11 ≤ S := by
  have h := oracle_batch_inversion_finite_lower_bound (N := 11) (k := 1) (r := 10) (S := S) (Q := 0)
    (by omega) (by omega) (by omega) (by omega) advice alg halg
  have hfac : ((2 : ℝ) ^ (21 : ℕ)) < ((10 : ℕ).factorial : ℝ) := by
    have : (2 : ℕ) ^ 21 < Nat.factorial 10 := by decide
    exact_mod_cast this
  have hlog : (21 : ℝ) < Real.logb 2 ((10 : ℕ).factorial : ℝ) := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hfac
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlt
    exact hlt
  have hclog : Nat.clog 2 1 = 0 := by decide
  simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero, hclog,
    add_zero, mul_one, Nat.cast_ofNat] at h
  have hS : (10 : ℝ) < (S : ℝ) := by linarith
  exact_mod_cast hS

/-- Factorial-minus-one iteration recovers the inverse on `Fin 3` and `BitString 2`. -/
theorem iterate_factorial_sub_one_witness :
    ((Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3)^[Nat.factorial 3 - 1]) 0 = 1 ∧
      ((bitFlipPerm 2 : BitString 2 → BitString 2)^[(2 ^ 2).factorial - 1])
        (fun _ => false) 0 = true := by
  rw [perm_iterate_factorial_sub_one, perm_bitString_iterate_factorial_sub_one]
  decide

/-- Concrete 2-gate De Morgan `PermOracleCircuit 2 1` matching the bit-flip wire lower bound. -/
@[expose] def bitFlipCircuit2 : PermOracleCircuit 2 1 where
  totalWires := 4
  program :=
    .cons (.gate .not fun _ => (0 : Fin 2))
      (.cons (.gate .not fun _ => (1 : Fin 3)) .nil)
  outputs := ![⟨2, by omega⟩, ⟨3, by omega⟩]

/-- Concrete 1-oracle-call `PermOracleCircuit 2 1`. -/
@[expose] def singleOracleCircuit2 : PermOracleCircuit 2 1 where
  totalWires := 4
  program := .cons (.oracle fun i : Fin 2 => i) .nil
  outputs := ![⟨2, by omega⟩, ⟨3, by omega⟩]

/-- Concrete gate counts, oracle counts, weighted costs, and evaluation. -/
theorem permOracleCircuit_counts_and_eval :
    bitFlipCircuit2.gateCount = 2 ∧ bitFlipCircuit2.oracleCount = 0 ∧
      bitFlipCircuit2.cost 5 = 2 ∧
      singleOracleCircuit2.gateCount = 0 ∧ singleOracleCircuit2.oracleCount = 1 ∧
      singleOracleCircuit2.cost 5 = 5 ∧
      singleOracleCircuit2.eval (bitFlipPerm 2) (fun _ => false) 0 = true := by
  decide

/-- Tight wire-count lower bound witness for `bitFlipCircuit2`. -/
theorem bitFlipCircuit2_wires_ge_mul :
    1 * 2 ≤ bitFlipCircuit2.gateCount + bitFlipCircuit2.oracleCount * 2 := by
  refine permOracleCircuit_wires_ge_mul_of_bitFlip bitFlipCircuit2 fun x => ?_
  rw [perm_bitString_iterate_factorial_sub_one]
  ext i
  fin_cases i <;> rfl

/-- Non-vacuity witness for `permOracleCircuit_batch_inversion_lower_bound` at
`ε = 1 / 8`, `n = 80`, `k = 1`, `s = 80`. -/
theorem batch_inversion_lower_bound_instance {G : ℕ}
    (hcircuit : ∀ π : Equiv.Perm (BitString 80), ∃ c : PermOracleCircuit 80 1,
      c.cost 80 ≤ G ∧
      ∀ x : BitString (1 * 80),
        c.eval π x = blockMap (π : BitString 80 → BitString 80)^[(2 ^ 80).factorial - 1] 1 x) :
    ((1 / 8 : ℝ) / 100) *
        min ((2 : ℝ) ^ (80 : ℕ)) (Real.sqrt ((1 : ℝ) * (80 : ℝ) * (2 : ℝ) ^ (80 : ℕ))) ≤
      (G : ℝ) := by
  have h := permOracleCircuit_batch_inversion_lower_bound (n := 80) (k := 1) (s := 80) (ε := 1 / 8)
    (by norm_num) (by norm_num) ?_ (by omega) ?_ (by omega) hcircuit
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using h
  · have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hpow : (2 : ℝ) ^ ((1 / 8 : ℝ) * (80 : ℕ)) = 1024 := by
      rw [show (1 / 8 : ℝ) * (80 : ℕ) = (10 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  · rw [Nat.cast_one, show (1 - 2 * (1 / 8 : ℝ)) * (80 : ℕ) = (60 : ℕ) by norm_num,
      Real.rpow_natCast]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

end CslibFrontierTests.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound
