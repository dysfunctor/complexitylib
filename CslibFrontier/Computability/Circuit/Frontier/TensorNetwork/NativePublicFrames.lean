/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput
public import CslibFrontier.Computability.WordRAM.ScratchInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Compute the shrinking register image from public dimensions

A recurrence follows the shrinking dimensions and allocation cursor. Every selected summand
at the same input dimensions reads exactly the same register image.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- The cursor, numeric dimensions and protected pointers at every public visit. -/
def publicLayouts (T : BlockTables K D) (suffix shapes : ℕ) :
    ℕ → ℕ → Cursor → ℕ → List FrameLayout
  | 0, _, _, _ => []
  | k + 1, n, c, raw =>
    let x : FrameLayout := ⟨n, T.inputLanes suffix k, c, raw, shapes⟩
    let next := T.nextBases n
    x :: publicLayouts T suffix shapes k next (x.nextCursor T next) (raw + x.indexWords T)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
