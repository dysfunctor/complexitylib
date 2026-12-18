/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests of actual compression event assembly)

import CslibFrontier.Computability.LogSpaceDerandomization.PolynomialAtomCompression
import CslibFrontier.Computability.LogSpaceDerandomization.PolynomialAtomCutoffs
meta import CslibFrontier.Computability.LogSpaceDerandomization.PolynomialAtomCutoffs
import CslibFrontier.Computability.LogSpaceDerandomization.CorrectionAtom
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Actual compression assembly and polynomial atom cutoff boundary cases

An empty schedule and positive rank capacity have no first overflow. The actual zero row and
one nonzero true endpoint have fourth-root discrepancy exactly one. The assembled comparison
therefore gives a nontrivial final-prefix bound, with both prefix and selected-tail sums zero.
Also checks polynomial atom cutoffs in rational and real arithmetic and Lipschitz lower bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PolynomialAtomCompression

open Finset Cslib Cslib.RowCompression

private noncomputable def truth : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]

private theorem error_eq_one :
    |PolynomialAtomRow.preparation.stateRootError 1 univ 2 ⟨0, 0⟩ ⟨0, truth⟩ 0| = 1 := by
  have hzero : PolynomialAtomRow.preparation.eval 1 0
      (firstRank univ 2 0 (0 : Fin 2 → Fin 2 → ℝ)) = 0 :=
    polynomialPrepRow4_eq_zero_of_entry_le (by norm_num) (by norm_num)
  have hrank : firstRank univ 2 0 truth = 0 := by
    norm_num [firstRank, kthLargest, truth, Fin.univ_succ, filter_insert, filter_singleton]
  have hone : PolynomialAtomRow.preparation.eval 1 (truth 0 0)
      (firstRank univ 2 0 truth) = 1 := by
    rw [hrank]
    change polynomialPrepRow4 1 1 0 = 1
    rw [polynomialPrepRow4_of_rank_le (by norm_num) (by norm_num)]
    exact polynomialPrepCutoff4_eq_one (by norm_num) (by norm_num)
  unfold PolynomialAtomRow.stateRootError
  change |PolynomialAtomRow.preparation.eval 1 0
    (firstRank univ 2 0 (0 : Fin 2 → Fin 2 → ℝ)) ^ (4⁻¹ : ℝ) -
    PolynomialAtomRow.preparation.eval 1 (truth 0 0)
      (firstRank univ 2 0 truth) ^ (4⁻¹ : ℝ)| = 1
  rw [hzero, hone, Real.zero_rpow (by norm_num : (4⁻¹ : ℝ) ≠ 0), Real.one_rpow]
  norm_num

/-- The assembled coefficient pays for the actual unit output discrepancy at zero horizon. -/
theorem unit_error_bound : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 1 ≤ C := by
  obtain ⟨C, hC, hscale⟩ := PolynomialAtomRow.preparation.exists_compression_root_bound
    (θ := 1) (by norm_num)
  obtain ⟨A, hA, hbound⟩ := hscale (1 / 20000) (by norm_num) (by norm_num)
  refine ⟨C, A, hC, hA, ?_⟩
  have h := hbound (univ : Finset (Fin 2)) (fun _ => 2) (fun _ => 0) ⟨0, 0⟩ truth 2 0
    (fun _ => False) (by norm_num) rfl
    (fun y _ => by fin_cases y <;> norm_num [truth])
    (fun y _ => by fin_cases y <;> norm_num [truth]) (by simp)
    (fun _ => 0) (by simp) (by simp) 1 (by norm_num)
    (fun _ _ => clippedError_le_one _ _ _) (by simp) 0 (mem_univ 0)
  simpa [error_eq_one] using h

/-- The integrated theorem applies to a genuine nonzero root error, with empty event charges. -/
theorem unit_error_moment_bound : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
    rowNormPow 4 1 1 (fun (_ : Unit) (_ : Fin 2) => True) (fun _ _ => True)
      (fun _ _ y => PolynomialAtomRow.preparation.stateRootError 1 univ 2
        ⟨0, 0⟩ ⟨0, ![![1, 0], ![0, 0]]⟩ y) ≤ 512 * C ^ 4 := by
  classical
  obtain ⟨C, hC, hscale⟩ := PolynomialAtomRow.preparation.exists_compression_rowNormPow_le
    (θ := 1) (by norm_num)
  obtain ⟨A, hA, hbound⟩ := hscale (1 / 20000) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, A, hC, hA, ?_⟩
  have h := hbound (Ω := Unit) (V := Fin 2) 1 1 (by norm_num)
    (fun _ _ => True) (fun _ _ => True) (fun _ => 2) 2 0 (by norm_num) (by simp)
    (fun _ _ _ => 0) (fun _ _ => ⟨0, 0⟩) (fun _ _ => truth)
    (by simp) (fun _ _ y _ _ => by fin_cases y <;> norm_num [truth])
    (fun _ _ y _ _ => by fin_cases y <;> norm_num [truth]) (by simp)
    (fun _ _ _ => 0) (fun _ _ => 1) (by simp) (by simp) (by simp)
    (fun _ _ _ _ _ => clippedError_le_one _ _ _)
  norm_num [vertexNormPow, Fin.univ_succ, truth] at h ⊢
  nlinarith only [h]

end CslibFrontierTests.PolynomialAtomCompression

namespace CslibFrontierTests.PolynomialAtomCutoffs

open Cslib Finset Matrix Cslib.LogSpaceDerandomization

-- All three functions execute with rational inputs, including both transition regions.
/-- info: true -/
#guard_msgs in
#eval [polynomialPrepRow4 (8 : ℚ) 5 (3 / 250),
    polynomialAuxCutoff4 (8 : ℚ) (3 / 2) (3 / 25),
    polynomialWitnessCutoff4 (1000 : ℚ) 86 (53 / 2)] == [1 / 4, 1 / 4, 1 / 4]

private theorem witness_quarter : polynomialWitnessCutoff4 (1000 : ℚ) 86 (53 / 2) = 1 / 4 := by
  norm_num [polynomialWitnessCutoff4, polynomialSwitch4, polynomialTransition4,
    transitionPolynomial4]

-- Rational evaluation is exactly the real function used by the analytic theorems.
example : polynomialWitnessCutoff4 (1000 : ℝ) 86 (53 / 2) = 1 / 4 := by
  have h := polynomialWitnessCutoff4_ratCast 1000 86 (53 / 2)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, witness_quarter] at h
  exact h

example : polynomialPrepRow4 (8 : ℝ) (-4) (-1) = 0 ∧
    polynomialAuxCutoff4 (8 : ℝ) (-4) (-1) = 0 ∧
    polynomialWitnessCutoff4 (1000 : ℝ) (-4) (-1) = 0 := by
  exact ⟨polynomialPrepRow4_eq_zero_of_entry_le (by norm_num) (by norm_num),
    polynomialAuxCutoff4_eq_zero_of_entry_le (by norm_num) (by norm_num),
    polynomialWitnessCutoff4_eq_zero_of_entry_le (by norm_num) (by norm_num)⟩

-- The exact witness margin is 82 - 3*27 = 1; closure includes both boundary points.
example : (3 : ℝ) * 27 < 82 ∧ polynomialWitnessCutoff4 (1000 : ℝ) 82 0 = 0 ∧
    polynomialWitnessCutoff4 (1000 : ℝ) 90 27 = 0 ∧
    polynomialWitnessCutoff4 (1000 : ℝ) 90 26 = 1 := by
  exact ⟨by norm_num,
    polynomialWitnessCutoff4_eq_zero_of_entry_le (by norm_num) (by norm_num),
    polynomialWitnessCutoff4_eq_zero_of_rank_ge (by norm_num) (by norm_num),
    polynomialWitnessCutoff4_eq_one (by norm_num) (by norm_num) (by norm_num)⟩

private noncomputable def G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 8; 0, 0]

private theorem first_row_rank : kthLargest 2 univ (fun y => G 0 y / 1) = 0 := by
  norm_num [kthLargest, G, Fin.univ_succ, filter_insert, filter_singleton]

-- This is an actual atom preparation and actual auxiliary score, not separate scalar formulas.
example : atomPrep (polynomialPrepCutoff4 8) (polynomialRowCutoff4 8) 2 1 G univ 0 1 = 1 ∧
    auxScore (polynomialAuxCutoff4 8) 2 1 G univ 0 1 = 1 := by
  constructor
  · rw [atomPrep, rowGate, first_row_rank]
    have hv : G 0 1 / 1 = 8 := by norm_num [G]
    rw [hv, polynomialPrepCutoff4_eq_one (by norm_num) (by norm_num),
      polynomialRowCutoff4_eq_one (by norm_num) (by norm_num), mul_one]
  · rw [auxScore, first_row_rank]
    have hv : G 0 1 / 1 = 8 := by norm_num [G]
    rw [hv]
    exact polynomialAuxCutoff4_eq_one (by norm_num) (by norm_num) (by norm_num)

-- The analytic constant cannot be zero: the fourth root changes from zero to one over width 8.
example : ∃ C : ℝ, 1 / 8 ≤ C ∧ ∀ v r v' r',
    |polynomialWitnessCutoff4 1000 v r ^ (4⁻¹ : ℝ) -
      polynomialWitnessCutoff4 1000 v' r' ^ (4⁻¹ : ℝ)| ≤ C * (|v - v'| + |r - r'|) := by
  obtain ⟨C, _, hC⟩ := exists_abs_polynomialWitnessCutoff4_root_sub_le 1000
  have h := hC 90 0 82 0
  rw [polynomialWitnessCutoff4_eq_one (by norm_num) (by norm_num) (by norm_num),
    polynomialWitnessCutoff4_eq_zero_of_entry_le (by norm_num) (by norm_num)] at h
  norm_num at h
  exact ⟨C, by linarith, hC⟩

end CslibFrontierTests.PolynomialAtomCutoffs
