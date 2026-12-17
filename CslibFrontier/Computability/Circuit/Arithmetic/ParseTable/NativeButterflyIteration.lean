/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecodedInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketCallbackGeometry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationClock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Start the selected iteration on the original butterfly

A contiguous image holds the public frames, shrinking guesses and port indices. The shared
shape grid follows that image. The program initializes the actual butterfly and runs the
outer iteration with one fixed register bank independently of the depth.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- At a fixed port degree, startup costs a constant number of steps per root position. -/
theorem rootTime_le (h j : ℕ) (pos : 0 < h) :
    rootTime h j ≤ (h * 2 ^ h) * (26 * 2 ^ j + nextGraphTime 1 j + 2) := by
  have le := Nat.le_mul_of_pos_right h (Nat.two_pow_pos h)
  have graph := (graphTime_le h j pos).trans (Nat.mul_le_mul_right (nextGraphTime 1 j) le)
  have two : 2 ≤ (h * 2 ^ h) * 2 := by
    simpa using Nat.mul_le_mul_right 2 (pos.trans_le le)
  unfold rootTime
  calc
    _ ≤ (26 * (h * 2 ^ j * 2 ^ h) + ((h * 2 ^ h) * 2)) +
        (h * 2 ^ h) * nextGraphTime 1 j := Nat.add_le_add (Nat.add_le_add_left two _) graph
    _ = _ := by ring

/-- Numeric visits for the actual padded root, including all public workspace addresses. -/
@[expose] def rootLayouts (T : BlockTables K D) (i t : Params)
    (suffix depth h port base shapes wb : ℕ) : List FrameLayout :=
  let g := base + rowSize i t T * depth
  let c := entryCursor h (T.degrees.headD T.port) (rootBase h T.degree wb) wb g port
  publicLayouts T suffix shapes depth h c (g + guessSize T suffix depth h)

/-- Input image for the physical driver. All register rows depend only on the public input,
and the two trailing intervals contain the selected shrinking guesses and raw indices. -/
@[expose] def rootInput (T : BlockTables K D) {v : T.Valid} (i t : Params)
    (e : D ≃ Fin (Fintype.card D)) (suffix depth h port base shapes wb : ℕ)
    (xs : List (Stage T v)) : InputWords :=
  (layoutFrames T i t (rootLayouts T i t suffix depth h port base shapes wb)).append
    ((stageWords Stage.guesses xs).append (stageWords (fun s => s.indices e) xs))

-- The register banks are transported from the writer and graph passes into the iteration.

-- The register banks are transported from the writer and graph passes into the iteration.

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
