/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition
public import CslibFrontier.Computability.WordRAM.LayoutExpressionPhase
import all CslibFrontier.Computability.WordRAM.LayoutExpressionRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# One complete native visit from compact public registers

A linked call writes the row and leaves the next fourteen words in the same low registers.
The final call writes the terminal row. Both can reuse arbitrary prior scratch contents.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {K D : Type} [Fintype D]

def current (T : BlockTables K D) (linked : Bool) (s : State) :=
  layout T s (if linked then s.remaining + 1 else 0)

def nextNodes (T : BlockTables K D) (linked : Bool) (s : State) :=
  if linked then T.nextBases s.n else 0

def nextSuffix (T : BlockTables K D) (linked : Bool) (s : State) :=
  if linked then T.inputLanes s.suffix s.remaining else 0

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit
