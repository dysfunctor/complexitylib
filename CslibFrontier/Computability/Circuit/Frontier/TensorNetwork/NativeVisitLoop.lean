/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition

/-!
# Generate the complete public frame tape at arbitrary iteration depth

The input counter gives the number of rows. After the initial decrement the loop counts
linked visits, followed by a single terminal visit. Zero depth preserves the entire memory.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Schedule

open WordRAM Geometry ShrinkVertexStep Control

variable {K D : Type} [Fintype D] {T : BlockTables K D} {i t : Params}
variable {e l f w : ℕ} {link last : Code .exact (regs e)} {lb fb : State → ℕ}

def loop (p : Code .exact (regs e)) : Code .exact (regs e) :=
  .loop (positive e) (.seq (decrement e) p)

def code (link last : Code .exact (regs e)) : Code .exact (regs e) :=
  .branch (positive e) (.seq (decrement e) (.seq (loop link) last))
    (.op (.copy (flag e 0) (flag e 0)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Schedule
