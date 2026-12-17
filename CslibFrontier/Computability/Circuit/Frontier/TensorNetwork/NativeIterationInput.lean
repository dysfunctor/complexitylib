/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink

/-!
# Immutable data for the successive selected stages

All guess rows, raw port indices and shared shape cells are in a single protected prefix.
Once these data have been placed, every later stage reads its part of the same prefix.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep PortRefresh RefreshNumbering ForbiddenRows
open NativeIndexedPayload (index_lt)
open NativeWidths (rowIndex)

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Arithmetic and register capacity requirements for a single shrinking block. -/
structure FrameLayout.WordLimits (s : FrameLayout) (T : BlockTables K D) (i t : Params)
    (w : ℕ) : Prop where
  grid : GridBounds T.grid w
  room : Room T.grid w T.port s.suffix T.degrees.tail s.n (T.degrees.headD T.port) s.cursor
  registers : ∀ j, Fits w (arguments T.grid i t T.port s.suffix s.shapes T.degrees.tail s.n
    (T.degrees.headD T.port) s.cursor j)
  denominator : T.power * T.resolution ≠ 0
  envelope : Fits w (NativeShape.wordEnvelope (s.work T).arrays (s.nodes T) T.port s.suffix T.degree
    (Fintype.card D) T.resolution T.power ((T.grid.fieldFactor + 1) ^ (T.degrees.tail.length + 1) *
      (s.cursor.widthBound + 1)))
  entryFit : Fits w s.cursor.base
  laneFit : Fits w
    (2 ^ shrinkBits (T.degrees.headD T.port) (laneBits T.port s.suffix T.degrees.tail))
  tagFit : Fits w (2 ^ tagBits T.degree)

namespace Stage

variable {i t : Params} {w low : ℕ} {e : D ≃ Fin (Fintype.card D)} {rom mem : ℕ → ℕ}

end Stage

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
