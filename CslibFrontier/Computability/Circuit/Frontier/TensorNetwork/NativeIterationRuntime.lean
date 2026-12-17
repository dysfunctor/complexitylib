/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationProgram

/-!
# Linear runtime of the native outer program

The actual sequence of term transitions determines its suffix and base sizes at every
depth. The position divisor covers the register reload and loop overhead as well as the
shrinking, refresh and relabeling code.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Valid block tables contain a first shrinking degree. -/
theorem degrees_cons (v : T.Valid) :
    T.degrees = T.degrees.headD T.port :: T.degrees.tail := by
  simp [List.head?_eq_some_head v.degrees_ne_nil]

/-- A stage has exactly the public number of bases after the refresh. -/
theorem Stage.nextBases (s : Stage T v) : T.nextBases s.n = s.nodes * 2 ^ T.port :=
  congrArg (fun ds => beforeRefresh ds s.n * 2 ^ T.port) (degrees_cons v)

/-- The first shrinking degree and the remaining schedule account for all input lanes. -/
theorem Stage.inputBits (r : ℕ) (v : T.Valid) :
    shrinkBits (T.degrees.headD T.port) (laneBits T.port r T.degrees.tail) =
      laneBits T.port r T.degrees :=
  congrArg (laneBits T.port r) (degrees_cons v).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
