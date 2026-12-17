/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordHistory

/-!
# Counting contraction records in a weighted iteration

The record count follows the chosen history of the physical tensor network. At
depth zero an original vertex costs one occurrence. Each block's recursive
count charges its local maps and fields and all old vertices at their owners.
A fixed exponential bound applies independently of input size or term choices.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open RotationMap Finset

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- A common amplification for the records and maximum wire width in one full block. -/
def recordGrowth := max 2 (max B.fieldGrowth
  ((refreshRecordCount (2 ^ B.port) B.degree (Fintype.card D) + 1) *
    prefixRecordFactor B.port B.degrees))

namespace VertexIteration

variable {B}

variable {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F)

end VertexIteration

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
