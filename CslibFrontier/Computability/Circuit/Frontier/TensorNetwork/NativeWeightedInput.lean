/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Public addresses for the selected weighted family

The public frame count, total guess words and total raw refresh words are known before a
summand is chosen. The native row loader, shrinking admission and port input reads therefore
use one address layout for all summands at a size.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Number of shrinking words in one block at the current dimensions. -/
def BitInput.gCount (T : BlockTables K D) (r n : ℕ) :=
  guessRows T.port r (T.degrees.headD T.port :: T.degrees.tail) n * 8

/-- Number of refresh indices in one block at the current dimensions. -/
def BitInput.iCount (T : BlockTables K D) (r n : ℕ) :=
  beforeRefresh T.degrees n * 2 ^ r * (2 ^ T.port * Fintype.card D)

/-- Number of shrinking guess words over the prescribed physical dimensions. -/
def guessSize (T : BlockTables K D) (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => BitInput.gCount T (T.inputLanes r k) n + guessSize T r k (T.nextBases n)

/-- Number of raw refresh indices over those same dimensions. -/
def indexSize (T : BlockTables K D) (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => BitInput.iCount T (T.inputLanes r k) n + indexSize T r k (T.nextBases n)

/-- First free address after the combined register, shrinking and port index sections. -/
def inputEnd (T : BlockTables K D) (i t : Params) (base r depth n : ℕ) :=
  base + rowSize i t T * depth + guessSize T r depth n + indexSize T r depth n

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
