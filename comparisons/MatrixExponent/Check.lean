/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (external comparison clients)

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.CAT0
import Lean.Util.CollectAxioms
import MatrixExponent.Distinctness
import MatrixExponent.Square

/-!
# Clients of both comparisons

Test the rank obstruction over a ring with zero divisors, the circuit bound in
characteristic two and the sharp price ratio for spectral triangles.
-/

-- The comparison uses Frontier’s iteration and final exponent argument.
assert_not_exists OAI.LinearAlgebra.MatrixExponent.incompatible
  OAI.LinearAlgebra.MatrixExponent.nine_fourths_le_omega OAI.LinearAlgebra.MatrixExponent.omega_eq

open Cslib.Circuits Cslib.Circuits.Boolean.ElementDistinctness
open Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.MatrixMultiplication

example : TaggedPermutationHard (ZMod 2) := taggedPermutationHard_of_finiteField _

-- Finite specialization works even with zero divisors.
example : ¬ Cslib.Tensor.Rank 511 (Cslib.Tensor.mm 16 16 16 : Cslib.Tensor (ZMod 6) _ _ _) := by
  let : Fact (1 < 6) := ⟨by decide⟩
  intro h
  exact (by decide : ¬ (16 : ℕ) ^ 9 ≤ 511 ^ 4) (pow_nine_le_pow_four_of_rank_mm (by decide) h)

-- The maximum price ratio at identical pairwise distances is attained.
example (K : Type) [Field K] : IsGreatest (trianglePriceRatios K) (9 / 8) := by
  simpa only [omega_eq_nine_quarters, show (9 / 4 : ℝ) / 2 = 9 / 8 by norm_num] using
    isGreatest_trianglePriceRatios K

example {n : ℕ} {C : Circuit (arithSignature (ZMod 2)) (n * n + n * n) (n * n)}
    (hc : ComputesMatMul (ZMod 2) C) : (n : ℝ) ^ (9 / 4 : ℝ) ≤ 2 * (C.nonscalarMulCost : ℝ) :=
  hc.nine_quarters_le_two_mul_nonscalarMulCost

-- Test a loop whose two ends share a bit. The single tensor reads that bit and an exterior bit.
open Cslib.Circuits.Frontier OAI.LinearAlgebra.MatrixExponent

private def testLoop : OpenBitNetwork (ZMod 2) Unit Unit Unit where
  src _ := ()
  tgt _ := ()
  site _ := ()
  tensor _ z x := if z () ∧ x () then 1 else 0
  tensor_congr _ _ _ h := by rw [h () (Or.inl rfl)]
  exterior_congr _ _ _ _ h := by rw [h () rfl]

example : Net (ZMod 2) .bit .unit (fun x _ => if x then 1 else 0) 1 := by
  have h : testLoop.Trivalent := by
    simp [testLoop, OpenBitNetwork.Trivalent, Nat.card_eq_fintype_card]
  convert h.net_of_slots (a := .bit) (Equiv.refl Unit) using 1
  · funext x _
    simp only [testLoop, TensorNetwork.contraction, Finset.sum_apply,
      Fintype.prod_unique]
    rw [← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm]
    cases x <;> decide
  · exact Fintype.card_unit.symm

-- The default library audit does not import this optional comparison.
open Lean in
run_cmd do
  for decl in [``taggedPermutationHard_of_finiteField, ``elementDistinctness_circuit_lower_bound,
      ``OpenBitNetwork.hasTensorPowerCompression_of_compresses, ``nine_quarters_le_omega,
      ``omega_eq_nine_quarters, ``pow_nine_le_pow_four_of_rank_mm,
      ``ComputesMatMul.nine_quarters_le_two_mul_nonscalarMulCost] do
    let axioms ← collectAxioms decl
    logInfo m!"{decl} depends on {axioms}"
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
