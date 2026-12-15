/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCompleteFrame
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeComputedFrameSuffix
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeComputedRefreshRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.WordRAM.LayoutExpressionRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition

/-!
# Assemble the complete frame writer's registers from the live visit state
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {K D : Type} [Fintype D]

/-- The fixed scratch bank, the two destinations and all refresh/graph parameters have
expressions in the current visit registers. -/
theorem writerBank (T : BlockTables K D) (i t : Params) (scratch : ℕ)
    {k next suffix : State → ℕ} (hk : Scalar inputs k) (hn : Scalar inputs next)
    (hr : Scalar inputs suffix) :
    Bank inputs (fun s => (CompleteFrame.initial T i t scratch (layout T s (k s))
      (next s) (suffix s) s.address (fun _ => 0)).regs) := by
  have read (j : Fin 14) := Scalar.input (env := inputs) j
  have n : Scalar inputs State.n := read 0
  have shaped : Scalar inputs State.shapes := read 2
  have base : Scalar inputs (fun s => s.cursor.base) := read 3
  have widths : Scalar inputs (fun s => s.cursor.widths) := read 4
  have guesses : Scalar inputs (fun s => s.cursor.guesses) := read 5
  have widthBound : Scalar inputs (fun s => s.cursor.widthBound) := read 6
  have colors : Scalar inputs (fun s => s.cursor.graph.colors) := read 7
  have offsets : Scalar inputs (fun s => s.cursor.graph.offsets) := read 8
  have targets : Scalar inputs (fun s => s.cursor.graph.targets) := read 9
  have shifts : Scalar inputs (fun s => s.cursor.graph.shifts) := read 10
  have raw : Scalar inputs State.raw := read 11
  have address : Scalar inputs State.address := read 12
  have lanes := laneForm T k hk
  dsimp only [CompleteFrame.initial, Row.initial, LayoutForms.inputs, layout,
    ComputedSuffix.initial, ComputedSuffix.extra, ComputedRefresh.initial, ComputedRefresh.extra,
    TerminalArena.initial, ArenaSetup.initial, NativeOrdered.banks]
  layout_forms

theorem initial_mem (T : BlockTables K D) (i t : Params) (scratch : ℕ) (x : FrameLayout)
    (next suffix addr : ℕ) (mem : ℕ → ℕ) :
    CompleteFrame.initial T i t scratch x next suffix addr mem =
      ⟨(CompleteFrame.initial T i t scratch x next suffix addr (fun _ => 0)).regs, mem⟩ := by
  dsimp only [CompleteFrame.initial, Row.initial, ComputedSuffix.initial, ComputedRefresh.initial,
    TerminalArena.initial, ArenaSetup.initial, NativeOrdered.banks]

/-- At a linked visit both the next state and the current writer arguments are produced
in one register bank. -/
theorem linkedBank (T : BlockTables K D) (i t : Params) (scratch : ℕ) :
    Bank inputs (fun s => Fin.append (inputs (advance T i t s))
      (CompleteFrame.initial T i t scratch (layout T s (s.remaining + 1)) (T.nextBases s.n)
        (T.inputLanes s.suffix s.remaining) s.address (fun _ => 0)).regs) := by
  have k : Scalar inputs State.remaining := Scalar.input 1
  apply Bank.append (advanceBank T i t)
  exact writerBank T i t scratch (k.add (Scalar.literal 1)) ((advanceBank T i t) 0)
    (laneForm T _ k)

/-- The last visit sets the two successor words to zero. -/
theorem finalBank (T : BlockTables K D) (i t : Params) (scratch : ℕ) :
    Bank inputs (fun s => (CompleteFrame.initial T i t scratch (layout T s 0) 0 0 s.address
      (fun _ => 0)).regs) :=
  writerBank T i t scratch (Scalar.literal 0) (Scalar.literal 0) (Scalar.literal 0)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit
