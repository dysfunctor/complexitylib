/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePrefixForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# A native writer for the full shrinking register prefix

Every degree uses its actual ordered, admission and selected child programs. The complete
unrolled row is computed from eleven scalar dimensions, cursor pointers and graph addresses.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {α K D : Type} {A : Subsemiring (α → ℕ)}

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {α K D : Type} {d : ℕ} {env : α → Fin d → ℕ}

@[expose] def inputs (x : FrameLayout) : Fin 11 → ℕ :=
  ![x.n, x.suffix, x.shapes, x.cursor.base, x.cursor.widths, x.cursor.guesses, x.cursor.widthBound,
    x.cursor.graph.colors, x.cursor.graph.offsets, x.cursor.graph.targets, x.cursor.graph.shifts]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms
