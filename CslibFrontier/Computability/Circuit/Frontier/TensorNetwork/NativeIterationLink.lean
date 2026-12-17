/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage

import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextBlockLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets

/-!
# Physical handoff between two selected blocks of the same tables

A refreshed graph and network determine the next admitted widths and routes. The linking
program labels that graph above the completed block, preserving its full output region.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- First free word after the refreshed route array. -/
def FrameLayout.frontier (x : FrameLayout) (T : BlockTables K D) :=
  (x.work T).arrays.routes.route + x.nodes T * 2 ^ T.port * T.degree * 2 ^ x.suffix

namespace Capacity

omit [Field K] [DecidableEq D] in
/-- Every word of the final shrinking arena lies below the refreshed frontier. -/
theorem arenaEnd_le_frontier (T : BlockTables K D) (x : FrameLayout) :
    (x.arena T).routes + (x.arena T).count ≤ x.frontier T := by
  obtain ⟨count, _, _⟩ := final_layout T.grid T.port x.suffix T.degrees.tail x.n
    (T.degrees.headD T.port) x.cursor
  change (x.arena T).count = x.nodes T * 2 ^ T.port * 2 ^ (T.port + x.suffix) at count
  rw [count]
  dsimp only [FrameLayout.frontier, FrameLayout.work, workspace]
  omega

end Capacity

omit [Field K] [DecidableEq D] in
/-- The current workspace starts no later than its first free word. -/
theorem FrameLayout.base_le_frontier (x : FrameLayout) (T : BlockTables K D) :
    x.cursor.base ≤ x.frontier T := by
  have low : x.cursor.base ≤ (x.arena T).routes :=
    (final_layout T.grid T.port x.suffix T.degrees.tail x.n (T.degrees.headD T.port) x.cursor).2.2
  exact low.trans ((Nat.le_add_right ..).trans (Capacity.arenaEnd_le_frontier T x))

namespace Stage

def frontier (s : Stage T v) := s.layoutArgs.frontier T

/-- Adjacent stages share the actual refreshed mathematical network and its physical
width base. Graph initialization starts directly at the predecessor's first free word. -/
structure Follows (s u : Stage T v) : Prop where
  nodes : u.n = s.nodes * 2 ^ T.port
  lanes : shrinkBits (T.degrees.headD T.port) (laneBits T.port u.suffix T.degrees.tail) = s.suffix
  graph : HEq u.A s.graph
  network : HEq u.N s.network
  cursor : u.cursor = entryCursor u.n (T.degrees.headD T.port) s.frontier
    s.work.arrays.widths.width u.cursor.guesses u.cursor.widthBound

-- Compare register banks across the route scanner and graph label initializer.

end Stage

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
