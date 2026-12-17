/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyPrivateInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyStartup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationBitInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import Mathlib.Tactic.FinCases

/-!
# Run a selected native physical contraction from its charged literal bits

The fixed 31-register input packer and the generated contraction program share one memory.
The public packing rows prescribe all field widths and destinations.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- Charge every input bit, field, public row load, and generated step at the physical root. -/
theorem packedClock_le (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (suffix k port unit : ℕ) :
    let d := k + 1
    let h := T.inputLanes suffix d
    let V := h * 2 ^ h
    let bitFactor := 2 * (guessUnit T + indexUnit T) * (stageBits T port + growthBits T)
    BitInput.cost T suffix d h port + 61 * d + 2 + V * unit ≤
      V * (11 * bitFactor + 16 * (2 * selectionUnit T i t) + 67 + unit) := by
  intro d h V bitFactor
  have bits : guessBitCharge T suffix d h port ≤ V * bitFactor := by
    simpa only [V, bitFactor, Nat.mul_assoc] using guessBitCharge_le T v suffix d h port
  have positive : 0 < h := Nat.zero_lt_two.trans_le
    (T.inputLanes_two_le v suffix d (Nat.zero_lt_succ _))
  have volumePos : 1 ≤ V := Nat.mul_pos positive (Nat.two_pow_pos _)
  have full := inputEnd_le T v i t 0 suffix d h positive
  have words : guessSize T suffix d h + indexSize T suffix d h ≤ V * (2 * selectionUnit T i t) := by
    change 0 + rowSize i t T * d + guessSize T suffix d h + indexSize T suffix d h ≤
      0 + V * (2 * selectionUnit T i t) at full
    omega
  have depth : d ≤ V := depth_le_volume T v suffix k
  have total := Nat.add_le_add (Nat.mul_le_mul_left 11 bits) (Nat.mul_le_mul_left 16 words)
  have overhead := Nat.add_le_add (Nat.mul_le_mul_left 65 depth) (Nat.mul_le_mul_left 2 volumePos)
  calc
    _ = (11 * guessBitCharge T suffix d h port +
        16 * (guessSize T suffix d h + indexSize T suffix d h)) +
        (65 * d + 2 * 1) + V * unit := by unfold BitInput.cost; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add total overhead) _
    _ = _ := by ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
