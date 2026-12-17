/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks

/-!
# Total shrinking, refresh and graph initialization time along an iteration

The position divisor pays for all later blocks. The coefficient of the total budget depends
only on the fixed block tables and the native public programs.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep ForbiddenRows

/-- Cost of producing the next labeled input graph from a refreshed route tape. -/
def nextGraphTime (n j : ℕ) := (15 * (n * 2 ^ j) + 2) + NativeNextLabels.time n j

private theorem graphTime_le (n j : ℕ) (hn : 0 < n) :
    nextGraphTime n j ≤ n * nextGraphTime 1 j := by
  have eqn : nextGraphTime n j + n * 8 = n * nextGraphTime 1 j + 8 := by
    simp only [nextGraphTime, NativeNextLabels.time]
    ring
  have h : 8 ≤ n * 8 := by simpa using Nat.mul_le_mul_right 8 hn
  omega

variable {K D : Type} [Fintype D] (B : BlockTables K D)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
