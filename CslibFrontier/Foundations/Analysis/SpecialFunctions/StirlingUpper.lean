/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Stirling.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Upper Stirling bound for factorials

This module provides the elementary Stirling upper bound `n! ≤ e √n (n / e)^n` for `1 ≤ n`,
completing Mathlib's lower bound `Stirling.le_factorial_stirling` without pulling in `RiemannZeta`
or `Gamma` in its public interface.

## Main results

* `Stirling.factorial_le_stirling`: `n! ≤ exp 1 * √n * (n / exp 1)^n` for `1 ≤ n`.
-/

public section

open scoped Nat

namespace Stirling

/-- Stirling upper bound `n! ≤ e √n (n / e)^n` for `1 ≤ n`, from the antitonicity of
`Stirling.stirlingSeq` on positive integers. -/
theorem factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hseq : stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
    have hanti := stirlingSeq'_antitone (n - 1).zero_le
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, zero_add,
      stirlingSeq_one] at hanti
    exact hanti
  have hfac : (n ! : ℝ) =
      stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  calc (n ! : ℝ)
      = stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := hfac
    _ ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
        gcongr
    _ = Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
        rw [Real.sqrt_mul zero_le_two]
        field_simp

/-- At `n = 1`, `Stirling.factorial_le_stirling` is tight (`1 ≤ 1`). -/
private example :
    ((1 : ℕ)! : ℝ) ≤ Real.exp 1 * Real.sqrt (1 : ℕ) * (((1 : ℕ) : ℝ) / Real.exp 1) ^ 1 :=
  factorial_le_stirling le_rfl

end Stirling
