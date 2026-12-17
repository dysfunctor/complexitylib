/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePrivateWordBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyStartup
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Recover the selected physical memory from only its private words
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

theorem depth_le_inputLanes (T : BlockTables K D) (v : T.Valid) (suffix k : ℕ) :
    k + 1 ≤ T.inputLanes suffix (k + 1) := by
  have bits : 0 < laneBits T.port 0 T.degrees := by
    rw [degrees_cons v]
    simp only [laneBits]
    omega
  have le := Nat.le_mul_of_pos_right (k + 1) bits
  have eq := T.inputLanes_eq suffix (k + 1)
  exact le.trans ((Nat.le_add_right _ suffix).trans_eq eq.symm)

theorem depth_le_volume (T : BlockTables K D) (v : T.Valid) (suffix k : ℕ) :
    let h := T.inputLanes suffix (k + 1)
    k + 1 ≤ h * 2 ^ h := by
  intro h
  exact (depth_le_inputLanes T v suffix k).trans (Nat.le_mul_of_pos_right h (Nat.two_pow_pos h))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
