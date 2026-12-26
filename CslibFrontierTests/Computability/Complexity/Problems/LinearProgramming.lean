/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
import CslibFrontier.Computability.Complexity.Problems.LinearProgramming.Khachiyan
import CslibFrontier.Computability.Complexity.Problems.RationalLinearProgramming
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Integer and Rational Linear Programming Feasibility Concrete Tests

Consolidated concrete LP and rational LP feasibility witnesses, encoding checks, and certificate
boundary cases.
-/

set_option linter.privateModule false
namespace Cslib.Complexity.LinearProgrammingTests

open Matrix LPFeasibility Turing.MultiTapeTM
open Mathlib.Tactic.Matrix

/-! ### Encoding preservation and generated `fun_prop` certificates -/

-- `encLinearInequality` preserves the exact encoded words of the former pair encoding.
example (a : List ℤ) (t : ℤ) :
    encLinearInequality ⟨a, t⟩ = encProd (encList encIntBin) encIntBin (a, t) :=
  rfl

-- Generated `enc_structure` certificates compose across an ordinary `module` import.
example :
    ComputableInPolyTime (fun c : LinearInequality => (⟨c.coeffs, c.bound⟩ : LinearInequality))
      encLinearInequality encLinearInequality := by
  fun_prop

/-! ### Feasible systems and the `NP` check -/

/-- `2 x ≤ 1` and `-2 x ≤ -1`. -/
private abbrev half : List LinearInequality := [⟨[2], 1⟩, ⟨[-2], -1⟩]

-- `encSystem` on a concrete system produces the exact encoded word of the former list-of-pairs.
example :
    encSystem half = encList (encProd (encList encIntBin) encIntBin) [([2], 1), ([-2], -1)] :=
  rfl

/-- The scaled witness `w / d = 1 / 2` is accepted. -/
private theorem check_half : check (half, (2, [1])) = true := by
  simp [check, ListMatrix.dotProduct_add_one, ListMatrix.dotProduct_zero]

/-- Hence the system is feasible. -/
private theorem half_mem : half ∈ LPFeasibility := mem_of_check check_half

/-- A nonpositive denominator is rejected even when `w / d` would solve the system. -/
example : check (half, (-2, [-1])) = false := by
  simp [check, ListMatrix.dotProduct_add_one, ListMatrix.dotProduct_zero]

/-- An integer candidate that violates a row is rejected. -/
example : check (half, (1, [1])) = false := by
  simp [check, ListMatrix.dotProduct_add_one, ListMatrix.dotProduct_zero]

/-- The system has no integer solution, so a nontrivial denominator is needed. -/
example : ¬∃ x : ℤ, 2 * x ≤ 1 ∧ -2 * x ≤ -1 := by
  rintro ⟨x, h1, h2⟩
  omega

/-- The empty system is feasible. -/
example : ([] : List LinearInequality) ∈ LPFeasibility := ⟨0, by simp⟩

/-! ### Infeasible systems and the `coNP` check -/

/-- `x ≤ 0` and `-x ≤ -1`. -/
private abbrev contra : List LinearInequality := [⟨[1], 0⟩, ⟨[-1], -1⟩]

/-- The Farkas certificate `[1, 1]`: the rows add up to `0 ≤ -1`. -/
private theorem certCheck_contra : certCheck (contra, [1, 1]) = true := by
  simp [certCheck, ListMatrix.dotProduct_add_one, ListMatrix.dotProduct_zero]

/-- Hence the system is infeasible. -/
example : contra ∉ LPFeasibility := notMem_of_certCheck certCheck_contra

/-- A certificate whose combination of the right-hand sides is not negative is rejected. -/
example : certCheck (contra, [1, 0]) = false := by
  simp [certCheck, ListMatrix.dotProduct_add_one, ListMatrix.dotProduct_zero]

/-- A certificate whose combination of the coefficients does not vanish is rejected. -/
example : certCheck (contra, [2, 1]) = false := by
  simp [certCheck, ListMatrix.dotProduct_add_one, ListMatrix.dotProduct_zero]

/-- A negative multiplier is rejected. -/
example : certCheck (contra, [-1, 1]) = false := by
  simp [certCheck, ListMatrix.dotProduct_add_one, ListMatrix.dotProduct_zero]

/-- A row with no coefficients and a negative bound reads `0 ≤ -1`. -/
example : [⟨[], -1⟩] ∉ LPFeasibility := notMem_of_certCheck (q := [1]) (by
  simp [certCheck, ListMatrix.dotProduct_add_one, ListMatrix.dotProduct_zero])

/-- No certificate is accepted for a feasible system. -/
example (q : List ℤ) : certCheck (half, q) = false := by
  cases h : certCheck (half, q)
  · rfl
  · exact absurd half_mem (notMem_of_certCheck h)

/-- The matrix form of `contra`. -/
example : matrix contra 1 = !![1; -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### The basic-solution bound -/

/-- `2 x = 1` has the nonnegative rational solution `1 / 2`; the bound produces `p / d` with
`d ≤ 1! * (1 * 2 ^ 2 + 1) ^ 1 = 5`. -/
example : ∃ (d : ℤ) (p : Fin 1 → ℤ), 0 < d ∧ 0 ≤ p ∧ !![(2 : ℤ)] *ᵥ p = d • ![1] ∧
    d ≤ 5 ∧ ∀ j, p j ≤ 5 := by
  obtain ⟨d, p, hd, hp, hAp, hdN, hpN⟩ := exists_int_nonneg_mulVec_eq (B := 2)
    (A := !![(2 : ℤ)]) (b := ![1]) (by decide) (by decide) (x := ![(1 / 2 : ℚ)])
    (by intro j; fin_cases j; norm_num)
    (by ext i; fin_cases i; simp [mulVec, dotProduct])
  exact ⟨d, p, hd, hp, hAp, by simpa using hdN, fun j => by simpa using hpN j⟩

/-! ### The complexity statement -/

example : LPFeasibility ∈ NP (encList encLinearInequality) ∩
    coNP (encList encLinearInequality) :=
  mem_NP_inter_coNP

/-! ### Khachiyan's algorithm -/

/-- The width is the length of the longest coefficient list, here `2`; missing coefficients are
zero. -/
example : width [⟨[1, 2], 3⟩, ⟨[4], -5⟩] = 2 := by decide

/-- The algorithm rejects the infeasible system `x ≤ 0, -x ≤ -1`. -/
example : khachiyan [⟨[1], 0⟩, ⟨[-1], -1⟩] = false := by
  rw [Bool.eq_false_iff, ne_eq, khachiyan_iff]
  rintro ⟨x, hx⟩
  have h0 := hx ⟨[1], 0⟩ (by simp)
  have h1 := hx ⟨[-1], -1⟩ (by simp)
  simp at h0 h1
  linarith

/-- The algorithm accepts `x ≤ 0, -x ≤ 0`, whose solutions have volume zero. -/
example : khachiyan [⟨[1], 0⟩, ⟨[-1], 0⟩] = true :=
  (khachiyan_iff _).2 ⟨fun _ => 0, fun c hc => by fin_cases hc <;> simp⟩

/-- `LPFeasibility` is decided in polynomial time. -/
example : LPFeasibility ∈ P encSystem := LPFeasibility.mem_P

end Cslib.Complexity.LinearProgrammingTests

namespace CslibFrontierTests.Computability.Complexity.Problems.RationalLinearProgramming

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Encoding preservation and generated `fun_prop` certificates -/

example (a : List ℚ) (t : ℚ) :
    encRationalLinearInequality ⟨a, t⟩ = encProd (encList encRat) encRat (a, t) :=
  rfl

example :
    ComputableInPolyTime
      (fun c : RationalLinearInequality => (⟨c.coeffs, c.bound⟩ : RationalLinearInequality))
      encRationalLinearInequality encRationalLinearInequality := by
  fun_prop

/-! ### Feasible and infeasible rational/real systems -/

/-- Feasible rational system `x_0 ≥ 1/3` and `x_0 ≤ 1/2`. -/
private abbrev feasibleRatSys : List RationalLinearInequality :=
  [⟨[-1], -(1 / 3)⟩, ⟨[1], 1 / 2⟩]

private theorem feasibleRatSys_mem_rat : feasibleRatSys ∈ RationalLPFeasibility := by
  refine ⟨fun _ => 2 / 5, ?_⟩
  simp only [feasibleRatSys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.length_singleton, Finset.range_one, Finset.sum_singleton,
    List.getD_cons_zero]
  constructor <;> linarith

example : feasibleRatSys ∈ RealLPFeasibility :=
  realLPFeasibility_eq_rationalLPFeasibility.symm ▸ feasibleRatSys_mem_rat

example : clearRationalSystem feasibleRatSys ∈ LPFeasibility :=
  (clearRationalSystem_mem_iff feasibleRatSys).mpr feasibleRatSys_mem_rat

/-- Infeasible rational system `x_0 ≥ 3/4` and `x_0 ≤ 1/2`. -/
private abbrev infeasibleRatSys : List RationalLinearInequality :=
  [⟨[-1], -(3 / 4)⟩, ⟨[1], 1 / 2⟩]

private theorem infeasibleRatSys_notMem_real : infeasibleRatSys ∉ RealLPFeasibility := by
  rintro ⟨x, hx⟩
  have h1 := hx ⟨[-1], -(3 / 4)⟩ (by simp [infeasibleRatSys])
  have h2 := hx ⟨[1], 1 / 2⟩ (by simp [infeasibleRatSys])
  simp at h1 h2
  linarith

/-! ### Unbounded-index ordered-field transfer witness -/

example : ([⟨[2], 1⟩, ⟨[-2], -1⟩] : List LinearInequality) ∈ LPFeasibility := by
  rw [LPFeasibility.mem_iff_exists_forall_sum_range_le (K := ℝ)]
  refine ⟨fun _ => (1 : ℝ) / 2, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.length_singleton, Finset.range_one, Finset.sum_singleton, List.getD_cons_zero]
  constructor <;> norm_num

/-! ### Single-variable boundary cases -/

/-- The empty system belongs to `SingleVarLPFeasibility` and `SingleVarRationalLPFeasibility`. -/
example : ([] : List LinearInequality) ∈ SingleVarLPFeasibility :=
  ⟨by simp, ⟨0, by simp⟩⟩

example : ([] : List RationalLinearInequality) ∈ SingleVarRationalLPFeasibility :=
  ⟨by simp, ⟨0, by simp⟩⟩

/-- A zero-coefficient row with nonnegative bound is feasible in `SingleVarLPFeasibility`. -/
example : ([⟨[0], 0⟩] : List LinearInequality) ∈ SingleVarLPFeasibility :=
  ⟨by simp, ⟨0, by simp⟩⟩

/-- A zero-coefficient row with negative bound is infeasible. -/
example : ([⟨[0], -1⟩] : List LinearInequality) ∉ SingleVarLPFeasibility := by
  rintro ⟨_, x, hx⟩
  have h := hx ⟨[0], -1⟩ (by simp)
  simp at h
  linarith

/-- A multi-variable row is excluded from `SingleVarLPFeasibility` even when LP-feasible. -/
example : ([⟨[1, 1], 1⟩] : List LinearInequality) ∉ SingleVarLPFeasibility := by
  rintro ⟨hlen, _⟩
  have := hlen ⟨[1, 1], 1⟩ (by simp)
  simp at this

example : feasibleRatSys ∈ SingleVarRationalLPFeasibility :=
  ⟨by simp [feasibleRatSys], feasibleRatSys_mem_rat⟩

example : infeasibleRatSys ∉ SingleVarRationalLPFeasibility := fun ⟨_, hrat⟩ =>
  infeasibleRatSys_notMem_real (realLPFeasibility_eq_rationalLPFeasibility.symm ▸ hrat)

/-! ### Rational and real feasibility are in `P` -/

example : RationalLPFeasibility ∈ P encRationalSystem := rationalLPFeasibility_mem_P

example : RealLPFeasibility ∈ P encRationalSystem := realLPFeasibility_mem_P

end CslibFrontierTests.Computability.Complexity.Problems.RationalLinearProgramming
