/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput

/-!
# Linear size of the selected shrinking input

The register rows, eight-word motif guesses, and raw port indices all fit in one interval
whose length is linear in the original number of positions, uniformly over the depth.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)

/-- A single public coefficient for the three sections of the initial input image. -/
def selectionUnit (i t : Params) := rowSize i t T +
  16 * (T.degrees.map (fun j => 2 ^ j)).sum + Fintype.card D

theorem inputEnd_le (v : T.Valid) (i t : Params) (base suffix depth n : ℕ) (hn : 0 < n) :
    inputEnd T i t base suffix depth n ≤
      base + (n * 2 ^ T.inputLanes suffix depth) * (2 * selectionUnit T i t) := by
  suffices main : inputEnd T i t 0 suffix depth n ≤
      (n * 2 ^ T.inputLanes suffix depth) * (2 * selectionUnit T i t) by
    simp only [inputEnd, Nat.zero_add, Nat.add_assoc] at main ⊢
    exact Nat.add_le_add_left main _
  clear base
  induction depth generalizing n with
  | zero => simp [inputEnd, guessSize, indexSize]
  | succ k ih =>
    let r := T.inputLanes suffix k
    let nodes := T.nextBases n
    let child := nodes * 2 ^ r
    let volume := n * 2 ^ T.inputLanes suffix (k + 1)
    let deg := (T.degrees.map (fun j => 2 ^ j)).sum
    let unit := selectionUnit T i t
    have pos : 0 < volume := Nat.mul_pos hn (Nat.two_pow_pos _)
    have grows : 0 < nodes := hn.trans_le (T.le_nextBases n)
    have half : child * 2 ≤ volume :=
      (Nat.mul_le_mul_left child v.positions.le).trans_eq (T.positions_eq n r).symm
    have sub : child ≤ volume := (Nat.le_mul_of_pos_right _ Nat.zero_lt_two).trans half
    have guesses := guessRows_le T.port r n deg T.degrees
      (fun j hj => List.le_sum_of_mem (List.mem_map_of_mem hj))
    have first : BitInput.gCount T r n ≤ volume * (16 * deg) := by
      rw [BitInput.gCount, ← degrees_cons v]
      apply (Nat.mul_le_mul_right 8 guesses).trans
      apply (Nat.mul_le_mul_left _ (by decide : 8 ≤ 16)).trans_eq
      dsimp [volume, BlockTables.inputLanes, r]
      ring
    have indices : BitInput.iCount T r n ≤ volume * Fintype.card D := by
      calc
        _ = child * Fintype.card D := by
          dsimp only [BitInput.iCount, child, nodes, BlockTables.nextBases]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ sub
    have row : rowSize i t T ≤ volume * rowSize i t T := Nat.le_mul_of_pos_left _ pos
    have head := Nat.add_le_add (Nat.add_le_add row first) indices
    change _ ≤ volume * rowSize i t T + volume * (16 * deg) + volume * Fintype.card D at head
    rw [← Nat.mul_add, ← Nat.mul_add] at head
    have tail : inputEnd T i t 0 suffix k nodes ≤ volume * unit :=
      (ih nodes grows).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right unit half)
    have sum := Nat.add_le_add head tail
    change _ ≤ volume * unit + volume * unit at sum
    rw [show volume * unit + volume * unit = volume * (2 * unit) by ring] at sum
    apply le_of_eq_of_le _ sum
    simp only [inputEnd, Nat.zero_add, Nat.mul_succ, guessSize, indexSize]
    dsimp only [r, nodes]
    ac_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
