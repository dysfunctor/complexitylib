/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLayoutGrowth
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage

/-!
# Word growth of the actual emitted shrinking registers

Addresses, dimensions and the suffix span bound the complete bank. Holding the tables fixed,
a single exponent covers both child branches, all inner degrees, and all register indices.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity

open WordRAM Geometry ShrinkVertexStep LayoutExpression
open Turing.MultiTapeTM (PolyBounded)

variable {K D : Type} [Fintype D]

/-- The eleven public scalars and the number of suffix positions determine the scale. -/
def registerScale (x : FrameLayout) := max (largest (LayoutForms.inputs x)) (2 ^ x.suffix)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity
