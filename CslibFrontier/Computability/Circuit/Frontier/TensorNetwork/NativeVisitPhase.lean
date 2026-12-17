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

def successor (T : BlockTables K D) (i t : Params) (linked : Bool) (s : State) :=
  if linked then advance T i t s else s

def row (T : BlockTables K D) (i t : Params) (linked : Bool) (s : State) : InputWords :=
  let x := current T linked s
  let n := nextNodes T linked s
  .mk (rowSize i t T)
    (if n = 0 then x.lastWords T i t else x.linkWords T i t n (nextSuffix T linked s))

private theorem sup_append_words {a b : ℕ} (f : Fin a → ℕ) (g : Fin b → ℕ) :
    Finset.univ.sup (Fin.append f g) = max (Finset.univ.sup f) (Finset.univ.sup g) := by
  apply Nat.le_antisymm
  · refine Finset.sup_le (fun i _ => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (Finset.le_sup (f := f) (Finset.mem_univ j)).trans (le_max_left ..)
    · rw [Fin.append_right]
      exact (Finset.le_sup (f := g) (Finset.mem_univ j)).trans (le_max_right ..)
  · refine max_le (Finset.sup_le (fun j _ => ?_)) (Finset.sup_le (fun j _ => ?_))
    · exact (Fin.append_left f g j).symm.trans_le
        (Finset.le_sup (f := Fin.append f g) (Finset.mem_univ _))
    · exact (Fin.append_right f g j).symm.trans_le
        (Finset.le_sup (f := Fin.append f g) (Finset.mem_univ _))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit
