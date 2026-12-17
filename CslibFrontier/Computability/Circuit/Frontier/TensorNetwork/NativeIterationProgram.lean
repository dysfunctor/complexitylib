/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationInput

/-!
# Shared-register execution of successive selected blocks

Only public argument rows are reloaded. Successive stages take their numbered network from
the preceding refresh and keep all earlier history records below the new graph workspace.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Fixed register-bank size including the two graph relabeling passes. -/
abbrev rowSize (i t : Params) (T : BlockTables K D) := (registers i t T.degrees.tail + 93 + 14) + 50

namespace Stage

end Stage

/-- Successive selected stages represent the same network on both sides of each handoff. -/
def Adjacent : List (Stage T v) → Prop
  | [] | [_] => True
  | s :: u :: ss => s.Follows u ∧ Adjacent (u :: ss)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
