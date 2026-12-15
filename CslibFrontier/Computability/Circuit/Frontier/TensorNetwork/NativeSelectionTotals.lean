/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionSize
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock

/-!
# Common size recurrence for both shrinking input tapes

Both tape lengths are fixed multiples of the same integer sum. One summand uses the base
vertices and the remaining suffix lanes after each block. Two divisions by fixed constants
advance the sum directly from the current number of positions.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep

theorem guessRows_scale (port r u : ℕ) (js : List ℕ) (n : ℕ) :
    guessRows port r js (u * n) = (u * 2 ^ r) * guessRows port 0 js n := by
  induction js generalizing n with
  | nil => simp [guessRows]
  | cons j js ih =>
    simp only [guessRows, bundleCount, Nat.mul_assoc u n, ih, laneBits_eq port r js, pow_add]
    ring

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)

def guessUnit := guessRows T.port 0 ((T.degrees.headD T.port) :: T.degrees.tail) 1 * 8

def indexUnit := beforeRefresh T.degrees 1 * (2 ^ T.port * Fintype.card D)

/-- Combined scale for the two input tapes, evaluated from the current volume. -/
def tapeScale (width divisor : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, volume => volume / width + tapeScale width divisor k (volume / divisor)

/-- For a valid block, computing one total determines both exact source lengths. -/
theorem selection_totals (v : T.Valid) (suffix depth n : ℕ) :
    let mass := tapeScale (2 ^ laneBits T.port 0 T.degrees) (divisor T.degrees) depth
      (n * 2 ^ T.inputLanes suffix depth)
    guessSize T suffix depth n = mass * guessUnit T ∧
      indexSize T suffix depth n = mass * indexUnit T := by
  induction depth generalizing n with
  | zero => simp [guessSize, indexSize, tapeScale]
  | succ k ih =>
    let r := T.inputLanes suffix k
    let linear := n * 2 ^ r
    let volume := n * 2 ^ T.inputLanes suffix (k + 1)
    let lanes := laneBits T.port 0 T.degrees
    let d := divisor T.degrees
    have current : volume / (2 ^ lanes) = linear := by
      have eq : volume = linear * 2 ^ lanes := by
        change n * 2 ^ laneBits T.port r T.degrees = _
        rw [laneBits_eq, pow_add]
        dsimp [linear, lanes]
        ring
      rw [eq, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have child : volume / d = T.nextBases n * 2 ^ r := by
      rw [show volume = T.nextBases n * 2 ^ r * d from T.positions_eq n r]
      exact Nat.mul_div_cancel _ (Nat.zero_lt_two.trans v.positions)
    have g := guessRows_scale T.port r n ((T.degrees.headD T.port) :: T.degrees.tail) 1
    rw [Nat.mul_one] at g
    have ix := beforeRefresh_scale T.degrees n 1
    rw [Nat.mul_one] at ix
    obtain ⟨guess, index⟩ := ih (T.nextBases n)
    dsimp only [guessSize, indexSize, tapeScale]
    change _ = (volume / 2 ^ lanes + tapeScale (2 ^ lanes) d k (volume / d)) * guessUnit T ∧
      _ = (volume / 2 ^ lanes + tapeScale (2 ^ lanes) d k (volume / d)) * indexUnit T
    rw [current, child]
    constructor
    · rw [guess, g, Nat.add_mul]
      dsimp [guessUnit, linear, r, lanes, d]
      ring
    · rw [index, ix, Nat.add_mul]
      dsimp [indexUnit, linear, r, lanes, d]
      ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
