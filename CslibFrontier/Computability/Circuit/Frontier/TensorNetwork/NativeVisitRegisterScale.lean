/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitDimensionBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames

/-!
# A common scale for the physical shrinking registers

The width and graph pointers stay below the current allocation frontier. The initial input
reservations bound the two private cursors. Together with the live number of positions and
the width recurrence these inequalities bound every input to the shrinking row writer.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity

open WordRAM Geometry ShrinkVertexStep ForbiddenRows

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- Addresses of the numbered widths and all persistent graph arrays. -/
structure CursorAllocated (c : Cursor) : Prop where
  widths : c.widths ≤ c.base
  colors : c.graph.colors ≤ c.base
  offsets : c.graph.offsets ≤ c.base
  targets : c.graph.targets ≤ c.base
  shifts : c.graph.shifts ≤ c.base

theorem entry_allocated (n j base widths guesses cap : ℕ) (hw : widths ≤ base) :
    CursorAllocated (entryCursor n j base widths guesses cap) := by
  constructor <;> dsimp only [entryCursor, NativeChildGraph.rawGraph, NativeNextLabels.output,
    NativeNextLabels.labelBase, NativeNextLabels.frontier, NativeNextLabels.scratchBase,
    Arrays.toTables] <;> omega

theorem next_allocated (x : FrameLayout) (n : ℕ) : CursorAllocated (x.nextCursor T n) := by
  apply entry_allocated
  dsimp only [FrameLayout.frontier, FrameLayout.work, workspace]
  omega

theorem layout_allocated (suffix shapes depth n : ℕ) (c : Cursor) (raw : ℕ)
    (hc : CursorAllocated c) (pos : 0 < n) : ∀ x ∈ publicLayouts T suffix shapes depth n c raw,
      CursorAllocated x.cursor ∧ c.base ≤ x.cursor.base ∧ 0 < x.n := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts]
  | succ k ih =>
    let x : FrameLayout := ⟨n, T.inputLanes suffix k, c, raw, shapes⟩
    have mono : c.base ≤ (x.nextCursor T (T.nextBases n)).base := by
      rw [Visit.Address.step_eq]
      change c.base ≤ c.base + _ + _ + _
      omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl | tail
    · exact ⟨hc, le_rfl, pos⟩
    · obtain ⟨safe, base, hn⟩ := ih (T.nextBases n) _ _ (next_allocated T x _)
        (Visit.Schedule.positive_next T pos) y tail
      exact ⟨safe, mono.trans base, hn⟩

/-- This scale depends only on the root reservations and physical dimensions. -/
def visitScale (T : BlockTables K D) (suffix depth n : ℕ) (c : Cursor) :=
  let V := n * 2 ^ T.inputLanes suffix depth
  c.base + 2 * V * Visit.Address.unit T + V + width T depth c.widthBound

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity
