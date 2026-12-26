/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sums of cosines at odd multiples of an angle

The sum of `cos ((2 * j + 1) * α)` over `j < m`, from Mathlib's `Real.sin_mul_sum_cos`. These are
the values of a cosine at the midpoints of equally spaced intervals.

## Main results

* `Cslib.ForMathlib.Real.two_mul_sin_mul_sum_cos`: the closed form, without division, for every
  angle.
* `Cslib.ForMathlib.Real.sum_cos_midpoint_eq_zero`: the sum over `n` midpoints vanishes unless the
  frequency is a multiple of `2 * n`.

## References

* [M. Boyer, G. Brassard, P. Høyer and A. Tapp, *Tight Bounds on Quantum
  Searching*][BoyerBrassardHoyerTapp1998], Section 4, which uses the sum, as a quotient, to average
  the success probability of a random number of iterations.
-/

public section

open Finset Real

namespace Cslib.ForMathlib.Real

/-- The sum of cosines at odd multiples of an angle, without division:
`2 sin α ∑_{j < m} cos((2j + 1) α) = sin(2mα)`. It supports the averages over a random number of
iterations in [Boyer, Brassard, Høyer, Tapp][BoyerBrassardHoyerTapp1998] (§4), who state a sum with
two angles as a quotient by a sine. -/
theorem two_mul_sin_mul_sum_cos (α : ℝ) (m : ℕ) :
    2 * sin α * ∑ j ∈ range m, cos ((2 * j + 1) * α) = sin (2 * m * α) := by
  have h := sin_mul_sum_cos m (2 * α) α
  rw [show 2 * α / 2 = α by ring, show ((m : ℝ) - 1) * (2 * α) / 2 + α = m * α by ring,
    show (m : ℝ) * (2 * α) / 2 = m * α by ring] at h
  rw [show 2 * (m : ℝ) * α = 2 * (m * α) by ring, sin_two_mul, mul_assoc, mul_assoc, ← h]
  simp_rw [show ∀ j : ℕ, (2 * (j : ℝ) + 1) * α = 2 * α * j + α from fun j => by ring]

/-- The sum of a cosine over the `n` midpoints vanishes if its frequency `m` is not a multiple of
`2 * n`. Mathlib's `Polynomial.Chebyshev.sumZeroes_T_of_not_dvd` has the same content, but the body
of `sumZeroes` is not exposed to modules. -/
theorem sum_cos_midpoint_eq_zero {n : ℕ} {m : ℤ} (h : ¬(2 * n : ℤ) ∣ m) :
    ∑ j ∈ range n, cos ((2 * j + 1) * (m * π / (2 * n))) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs : sin (m * π / (2 * n)) ≠ 0 := by
    rw [Ne, sin_eq_zero_iff]
    rintro ⟨q, hq⟩
    have : (m : ℝ) = 2 * n * q := by
      field_simp at hq
      linarith
    exact h ⟨q, mod_cast this⟩
  have h2 := two_mul_sin_mul_sum_cos (m * π / (2 * n)) n
  rw [show 2 * (n : ℝ) * (m * π / (2 * n)) = m * π by field_simp, sin_int_mul_pi] at h2
  exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hs)

end Cslib.ForMathlib.Real
