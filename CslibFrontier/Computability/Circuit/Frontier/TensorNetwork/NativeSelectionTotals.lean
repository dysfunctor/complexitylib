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

omit [Field K] [DecidableEq D] in
/-- Both word counts scale with the number of base and suffix pairs. -/
theorem BitInput.counts_eq (suffix n : ℕ) :
    BitInput.gCount T suffix n = (n * 2 ^ suffix) * guessUnit T ∧
      BitInput.iCount T suffix n = (n * 2 ^ suffix) * indexUnit T := by
  have gs := guessRows_scale T.port suffix n (T.degrees.headD T.port :: T.degrees.tail) 1
  have rs := beforeRefresh_scale T.degrees n 1
  rw [Nat.mul_one] at gs rs
  simp only [BitInput.gCount, BitInput.iCount, guessUnit, indexUnit, gs, rs]
  constructor <;> ac_rfl

omit [Field K] [DecidableEq D] in
/-- Quotienting the physical volume recovers the multiplicities of both input tapes. -/
theorem PackingRow.counts (suffix n : ℕ) :
    let volume := n * 2 ^ laneBits T.port suffix T.degrees
    let block := 2 ^ laneBits T.port 0 T.degrees
    volume / block * guessUnit T = BitInput.gCount T suffix n ∧
      volume / block * indexUnit T = BitInput.iCount T suffix n := by
  intro volume block
  have factor : volume = n * 2 ^ suffix * block := by
    dsimp only [volume, block]
    rw [laneBits_eq T.port suffix, pow_add]
    ac_rfl
  rw [factor, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  obtain ⟨g, i⟩ := BitInput.counts_eq T suffix n
  exact ⟨g.symm, i.symm⟩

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
    let volume := n * 2 ^ T.inputLanes suffix (k + 1)
    let lanes := laneBits T.port 0 T.degrees
    let d := divisor T.degrees
    have child : volume / d = T.nextBases n * 2 ^ r := by
      rw [show volume = T.nextBases n * 2 ^ r * d from T.positions_eq n r]
      exact Nat.mul_div_cancel _ (Nat.zero_lt_two.trans v.positions)
    obtain ⟨g, i⟩ := PackingRow.counts T r n
    obtain ⟨guess, index⟩ := ih (T.nextBases n)
    dsimp only [guessSize, indexSize, tapeScale]
    change _ = (volume / 2 ^ lanes + tapeScale (2 ^ lanes) d k (volume / d)) * guessUnit T ∧
      _ = (volume / 2 ^ lanes + tapeScale (2 ^ lanes) d k (volume / d)) * indexUnit T
    rw [child, Nat.add_mul, Nat.add_mul]
    exact ⟨congrArg₂ Nat.add g.symm guess, congrArg₂ Nat.add i.symm index⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
