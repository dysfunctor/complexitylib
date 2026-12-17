/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockStep
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationClock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextBlockLabels

/-!
# Initialize the next block from a physical numbered network

After a producer has written widths and routes, the two graph passes produce all the graph
inputs of the next block. The typed guess history and the grid table survive in low memory.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

/-- Input cursor built by extracting the base route and labeling its incidences. -/
def entryCursor (n j base widths guesses cap : ℕ) : Cursor :=
  let bd := n * 2 ^ j
  let G := NativeChildGraph.rawGraph base bd
  let labels := G.inverse + bd
  ⟨(NativeNextLabels.output G n j labels).toTables, NativeNextLabels.frontier n j labels,
    widths, guesses, cap⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
