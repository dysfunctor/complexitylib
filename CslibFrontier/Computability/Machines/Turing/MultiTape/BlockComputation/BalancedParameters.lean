/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
public import Mathlib.Algebra.Order.Floor.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.OuterSearchParameters
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space

/-!
# Native dyadic parameters for block simulation

The block width is a power of two near the square root of the time guess times its binary
length. The horizon is ceiling division by this positive width. Computing these parameters
uses space linear in the actual binary time guess and does not require a time-constructibility
hypothesis. The square inequalities state the approximation without real-valued square roots.
`parameters` packages the choice for the increasing-guess search.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.BalancedParameters

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- A dyadic approximation to the square root of time times binary time length. -/
@[expose] def blockWidth (T : ℕ) : ℕ := 2 ^ ((T.size + T.size.size) / 2)

/-- The number of blocks needed to cover the complete time guess. -/
@[expose] def horizon (T : ℕ) : ℕ := T ⌈/⌉ blockWidth T

/-- The width is positive even at a zero time guess. -/
theorem blockWidth_pos (T : ℕ) : 0 < blockWidth T := by
  exact Nat.pow_pos (by decide)

/-- The selected horizon covers every step of the time guess. -/
theorem coverage (T : ℕ) : T ≤ horizon T * blockWidth T :=
  by simpa only [horizon, smul_eq_mul, Nat.mul_comm] using
    (le_smul_ceilDiv (α := ℕ) (b := T) (blockWidth_pos T))

/-- Rounding the horizon adds less than one block. -/
theorem horizon_mul_lt (T : ℕ) : horizon T * blockWidth T < T + blockWidth T :=
  by
    have h := Nat.div_mul_le_self (T + blockWidth T - 1) (blockWidth T)
    have hp := blockWidth_pos T
    change (T + blockWidth T - 1) / blockWidth T * blockWidth T < _
    omega

/-- A positive time guess gives a nonzero schedule horizon. -/
theorem horizon_pos {T : ℕ} (hT : 0 < T) : 0 < horizon T := by
  by_contra! hz
  simpa [Nat.le_zero.mp hz, hT.ne'] using coverage T

/-- The chosen block square is at most four times the intended time-length product. -/
theorem blockWidth_sq_le {T : ℕ} (hT : 0 < T) :
    blockWidth T ^ 2 ≤ 4 * (T * T.size) := by
  have hs : 0 < T.size := Nat.size_pos.mpr hT
  have h₁ : 2 ^ T.size ≤ 2 * T := by nat_log
  have h₂ : 2 ^ T.size.size ≤ 2 * T.size := by nat_log
  have hp : blockWidth T ^ 2 ≤ 2 ^ T.size * 2 ^ T.size.size := by
    rw [blockWidth]
    nat_log
  nlinarith [Nat.mul_le_mul h₁ h₂]

/-- The chosen block square is never smaller than half the intended time-length product. -/
theorem time_mul_size_lt_twice_blockWidth_sq (T : ℕ) :
    T * T.size < 2 * blockWidth T ^ 2 := by
  rw [blockWidth]
  nat_log

/-- The selected width itself has only a linear number of binary digits. -/
theorem blockWidth_size_le (T : ℕ) : (blockWidth T).size ≤ T.size + 1 := by
  have : T.size.size ≤ T.size := by nat_log
  rw [blockWidth]
  nat_log

/-- The binary time length is smaller than twice the selected block width. -/
theorem size_lt_twice_blockWidth (T : ℕ) : T.size < 2 * blockWidth T := by
  have hsize : T.size ≤ T := by nat_log
  have hsq := Nat.mul_le_mul_right T.size hsize
  have hbalance := time_mul_size_lt_twice_blockWidth_sq T
  nlinarith

/-- Horizon overhead times binary time length is paid by the selected block and one length. -/
theorem horizon_mul_size_lt {T : ℕ} (hT : 0 < T) :
    horizon T * T.size < 2 * blockWidth T + T.size := by
  have hs : 0 < T.size := Nat.size_pos.mpr hT
  have hround := Nat.mul_lt_mul_of_pos_right (horizon_mul_lt T) hs
  have hbalance := time_mul_size_lt_twice_blockWidth_sq T
  apply Nat.lt_of_mul_lt_mul_left (a := blockWidth T)
  nlinarith

/-- Block storage and horizon times binary time length balance within a fixed constant. -/
theorem combined_le (T : ℕ) :
    blockWidth T + horizon T * T.size ≤ 5 * blockWidth T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp; omega
  · linarith [horizon_mul_size_lt hT, size_lt_twice_blockWidth T]

/-- An integer square bound for the complete balanced storage term. -/
theorem combined_sq_le {T : ℕ} (hT : 0 < T) :
    (blockWidth T + horizon T * T.size) ^ 2 ≤ 100 * (T * T.size) := by
  have h := combined_le T
  have hmul := Nat.mul_le_mul h h
  have hsq := blockWidth_sq_le hT
  nlinarith

/-- Increasing the time guess never decreases the dyadic block width. -/
theorem blockWidth_mono {T U : ℕ} (h : T ≤ U) : blockWidth T ≤ blockWidth U := by
  have hs := Nat.size_le_size h
  have hss := Nat.size_le_size hs
  exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega)

/-- The binary-width stack cost is bounded by a constant times the selected block width. -/
theorem storage_le (T : ℕ) :
    blockWidth T + horizon T * ((blockWidth T).size + 1) ≤ 15 * blockWidth T := by
  by_cases hz : T = 0
  · subst T
    decide
  · have hs : 0 < T.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hz)
    have hbits := blockWidth_size_le T
    have hscalar : (blockWidth T).size + 1 ≤ 3 * T.size := by omega
    have hmul := Nat.mul_le_mul_left (horizon T) hscalar
    have hcombined := combined_le T
    nlinarith

/-- The dyadic exponent and its output bits fit the actual binary time storage. -/
theorem blockWidth_inSpace : ComputableInSpaceWithOutput blockWidth encNat encNat
    (fun T => (encNat T).length) :=
  budget_natPow_constBase 2 (by space) (.of_le fun T => by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hss := Nat.size_le_self T.size
    omega)

/-- Ceiling division computes the horizon in actual binary-input-linear space. -/
theorem horizon_inSpace : ComputableInSpaceWithOutput horizon encNat encNat
    (fun T => (encNat T).length) := by
  have := blockWidth_inSpace
  change ComputableInSpaceWithOutput (fun T => T ⌈/⌉ blockWidth T) encNat encNat
    (fun T => (encNat T).length)
  simp only [Nat.ceilDiv_eq_add_pred_div]
  space

/-- Williams's balanced block width and horizon as increasing-guess parameters. -/
@[expose] def parameters : OuterSearch.Parameters where
  blockWidth := blockWidth
  horizon := horizon
  blockWidth_pos := blockWidth_pos
  coverage := coverage
  blockWidth_inSpace := blockWidth_inSpace
  horizon_inSpace := horizon_inSpace

end Turing.MultiTapePTM.BlockComputation.BalancedParameters
