/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRegisterForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshGraphAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshAdmissionLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshDecoder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshTableAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegionAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionVisit
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionFrame
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingPortBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock

/-!
# Register expressions for the refresh checker and the restored graph writer

Every word in these banks is calculated from the public frame, including the upper width limit
used to check arbitrary refresh indices.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock LayoutExpression
open RefreshNumbering PortRefresh BundlePlan
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords

variable {K D α : Type} [Fintype D] (T : BlockTables K D)
  {A : Subsemiring (α → ℕ)} {f : α → FrameLayout}

/-- Both the pre-refresh node count and the terminal arena are native functions of the frame. -/
theorem arena_bank (n : Word A (fun x => (f x).n))
    (r : Dimension A (fun x => (f x).suffix))
    (base : Word A (fun x => (f x).cursor.base)) :
    Word A (fun x => (f x).nodes T) ∧ RegisterForms.ArenaData (A := A)
      (fun x => (f x).arena T) := by
  let p := TerminalArena.plan T.port T.degrees.tail (T.degrees.headD T.port)
  have atBase : Word A (fun x => p.base (f x).n (f x).suffix (f x).cursor.base) := by
    dsimp only [TerminalArena.Plan.base]
    layout_arithmetic
  constructor
  · have eq (x) : (f x).nodes T = (f x).n * beforeRefresh T.degrees.tail (2 ^ tagBits T.degree) :=
      beforeRefresh_scale T.degrees.tail (f x).n _
    simp_rw [eq]
    layout_arithmetic
  · have eq : (fun x => (f x).arena T) = fun x =>
        arena ((f x).n * p.nodes) p.degree (T.port + (f x).suffix) (2 ^ T.port)
          (p.base (f x).n (f x).suffix (f x).cursor.base) :=
      funext fun _ => TerminalArena.finalArena_eq ..
    rw [eq]
    exact RegisterForms.arenaData _ _ (n.mul (Word.literal _))
      ((Dimension.literal _).add r) atBase

private theorem scan_forms (n : Word A (fun x => (f x).nodes T))
    (r : Dimension A (fun x => (f x).suffix))
    (raw : Word A (fun x => (f x).raw))
    (bound : Word A (fun x => (f x).cursor.widthBound))
    (arena : RegisterForms.ArenaData (A := A) (fun x => (f x).arena T)) :
    Columns A (fun x =>
      let a := (f x).arena T
      let nodes := (f x).nodes T
      (RefreshNumbering.NativeGraphAdmission.initial (refreshArrays a) nodes T.port (f x).suffix
        T.resolution T.power T.degree T.portCharge (Fintype.card D) (middleBound T (f x))
        (f x).raw (refreshCopies a nodes (f x).suffix) (refreshDemands a nodes (f x).suffix)
        T.portRate (fun _ => 0)).regs) := by
  obtain ⟨_, _, _, count, _, widths, routes⟩ := arena
  have span : Dimension A (fun x => T.port + (f x).suffix) := (Dimension.literal T.port).add r
  dsimp only [RefreshNumbering.NativeGraphAdmission.initial, NativeShape.initial,
    LeafProcessor.clearInput, NativeRegionScan.initial, NativeGridCopies.initial,
    NativeDemandTable.initial, NativeAdmissionLoop.initial, NativeAdmissionLoop.Layout.row,
    NativeTableAdmission.initial, NativeRegionAdmission.initial, NativeScore.initial,
    refreshCopies, refreshDemands, refreshArrays, middleBound, NativeRefreshDecoder.layout,
    NativeOrdered.banks]
  layout_arithmetic

private theorem writer_forms (n : Word A (fun x => (f x).nodes T))
    (r : Dimension A (fun x => (f x).suffix))
    (raw : Word A (fun x => (f x).raw))
    (arena : RegisterForms.ArenaData (A := A) (fun x => (f x).arena T)) :
    Columns A (fun x => (f x).refreshWords T) := by
  obtain ⟨_, _, _, _, _, widths, routes⟩ := arena
  have span : Dimension A (fun x => T.port + (f x).suffix) := (Dimension.literal T.port).add r
  dsimp only [FrameLayout.refreshWords, FrameLayout.work, workspace,
    NativePortTables.handoffInitial, NativePortTables.initial, NativePortTables.writerInput,
    NativeShape.handoffInitial,
    NativeShape.initial, NativeShape.scanArrays, LeafProcessor.clearInput, NativeRegionScan.initial,
    NativeGridCopies.initial, NativeIndexedPayload.handoffInitial, NativeIndexedPayload.initial,
    NativeIndexedPayload.copyRegs, NativeSelectedHeaders.initial, NativeHandoff.initial,
    NativeWidths.initial, NativeRoute.initial, NativeOrdered.banks]
  layout_arithmetic

/-- All deciding registers up to the next-graph link are expressions in the public frame. -/
theorem decision_bank (i t : Params) (n : Word A (fun x => (f x).n))
    (r : Dimension A (fun x => (f x).suffix))
    (raw : Word A (fun x => (f x).raw))
    (shapes : Word A (fun x => (f x).shapes))
    (c : RegisterForms.CursorData (A := A) (fun x => (f x).cursor)) :
    Columns A (fun x => (initialState T i t (f x) (fun _ => 0)).regs) := by
  obtain ⟨nodes, arena⟩ := arena_bank T n r c.base
  dsimp only [initialState, NativeOrdered.banks]
  apply Columns.append _ (writer_forms T nodes r raw arena)
  apply Columns.append _ (scan_forms T nodes r raw c.widthBound arena)
  exact args_forms (A := A) T.grid i t T.port T.degrees.tail
    (T.degrees.headD T.port) c n r shapes


variable {d : ℕ} {env : α → Fin d → ℕ}

theorem arena_forms (n : Scalar env (fun x => (f x).n))
    (r : Scalar env (fun x => (f x).suffix))
    (base : Scalar env (fun x => (f x).cursor.base)) :
    Scalar env (fun x => (f x).nodes T) ∧ LayoutForms.ArenaData (env := env)
      (fun x => (f x).arena T) :=
  arena_bank T n (Scalar.dimension r) base

/-- All deciding registers up to the next-graph link are expressions in the public frame. -/
theorem decision_forms (i t : Params) (n : Scalar env (fun x => (f x).n))
    (r : Scalar env (fun x => (f x).suffix))
    (raw : Scalar env (fun x => (f x).raw))
    (shapes : Scalar env (fun x => (f x).shapes))
    (c : LayoutForms.CursorData (env := env) (fun x => (f x).cursor)) :
    Bank env (fun x => (initialState T i t (f x) (fun _ => 0)).regs) :=
  decision_bank T i t n (Scalar.dimension r) raw shapes c

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
