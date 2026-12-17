/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeChargedBitExecution
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBitPackingRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop

/-!
# Drive an accepted physical contraction directly from literal bits and public dimensions
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- At the physical root, computing every packing row adds a linear-volume charge with
a coefficient depending only on the initial width and the fixed tables. -/
theorem generatedPackedClock_le (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (suffix k port unit : ℕ) :
    let d := k + 1
    let h := T.inputLanes suffix d
    let V := h * 2 ^ h
    let b := stageBits T port
    let g := growthBits T
    let bitFactor := 2 * (guessUnit T + indexUnit T) * (b + g)
    (5 * (b + d * g) + 80) * d + 2 +
        (BitInput.cost T suffix d h port + 61 * d + 2 + V * unit) ≤
      V * ((5 * b + 82 + 5 * g) +
        (11 * bitFactor + 16 * (2 * selectionUnit T i t) + 67 + unit)) := by
  intro d h V b g bitFactor
  have lanes : d ≤ h := depth_le_inputLanes T v suffix k
  have depth : d ≤ V := depth_le_volume T v suffix k
  have square : d * d ≤ V := Nat.mul_le_mul lanes (lanes.trans Nat.lt_two_pow_self.le)
  have pos : 1 ≤ V := (Nat.zero_lt_succ k).trans_le depth
  have overhead : (5 * (b + d * g) + 80) * d + 2 ≤ V * (5 * b + 82 + 5 * g) := by
    calc
      _ = d * (5 * b + 80) + d * d * (5 * g) + 1 * 2 := by ring
      _ ≤ V * (5 * b + 80) + V * (5 * g) + V * 2 := Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right _ depth) (Nat.mul_le_mul_right _ square))
        (Nat.mul_le_mul_right _ pos)
      _ = _ := by ring
  exact (Nat.add_le_add overhead (packedClock_le T v i t suffix k port unit)).trans_eq
    (Nat.mul_add ..).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
