/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRefreshForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionVisit
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionLink
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextBlockLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Generating complete deciding rows from the fourteen public visit words

There are fixed native row writers for interior and final visits. Every register that the
decision loop loads is written, including the successor graph arguments on an interior visit.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock ForbiddenRows LayoutExpression

variable {K D : Type} [Fintype D] (T : BlockTables K D)

def visitWords (i t : Params) (link : Bool) (s : Visit.State) : Fin (rowSize T i t) → ℕ :=
  if link then (rowState T i t (Visit.layout T s (s.remaining + 1))
    (some (T.inputLanes s.suffix s.remaining)) (fun _ => 0)).regs
  else (rowState T i t (Visit.layout T s 0) none (fun _ => 0)).regs

theorem label_bank {α : Type} {A : Subsemiring (α → ℕ)}
    {n r routes base : α → ℕ} (j : ℕ) (nF : Word A n)
    (rF : Dimension A r)
    (routesF : Word A routes) (baseF : Word A base) :
    Columns A (fun x => labelRegs (n x) j (r x) (routes x) (base x)) := by
  have expanded := RegisterForms.shrinkDimension j rF
  dsimp only [labelRegs, NativeNextLabels.routeInitial, NativeRoutedBase.initial,
    NativeNextLabels.initial, NativeIncidences.initial, NativeBaseColors.initial,
    NativeOffsets.initial, NativeNextLabels.coloring, NativeNextLabels.scratchBase,
    NativeNextLabels.output, NativeNextLabels.labelBase, NativeChildGraph.rawGraph,
    NativeOrdered.banks]
  layout_arithmetic

theorem visit_forms (i t : Params) (link : Bool) : Bank Visit.inputs (visitWords T i t link) := by
  have read (j : Fin 14) := Scalar.input (env := Visit.inputs) j
  have n : Scalar Visit.inputs Visit.State.n := read 0
  have k : Scalar Visit.inputs Visit.State.remaining := read 1
  have c : LayoutForms.CursorData (env := Visit.inputs) Visit.State.cursor :=
    ⟨⟨read 7, read 8, read 9, read 10⟩, read 3, read 4, read 5, read 6⟩
  have core (h : Visit.State → ℕ) (hs : Scalar Visit.inputs h) :
      Bank Visit.inputs
        (fun s => (initialState T i t (Visit.layout T s (h s)) (fun _ => 0)).regs) :=
    decision_forms T i t n (Visit.laneForm T h hs) (read 11) (read 2) c
  unfold visitWords
  cases link with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, rowState, NativeOrdered.banks]
    exact Bank.append (core _ (Scalar.literal 0)) (Bank.constant _)
  | true =>
    simp only [↓reduceIte, rowState, NativeOrdered.banks]
    let f (s : Visit.State) := Visit.layout T s (s.remaining + 1)
    have suc := k.add (Scalar.literal 1)
    have suffix : Scalar Visit.inputs (fun s => (f s).suffix) := Visit.laneForm T _ suc
    obtain ⟨nodes, arena⟩ := arena_forms T (f := f) n suffix c.base
    have routes : Scalar Visit.inputs (fun s => ((f s).arena T).routes) := arena.routes
    have address : Scalar Visit.inputs (fun s => ((f s).work T).arrays.routes.route) := by
      dsimp only [FrameLayout.work, workspace]
      layout_forms
    have endAt : Scalar Visit.inputs (fun s => (f s).frontier T) := by
      dsimp only [FrameLayout.frontier]
      layout_forms
    have next : Scalar Visit.inputs (fun s => T.nextBases s.n) :=
      (Visit.before T.degrees n).mul (Scalar.literal _)
    exact Bank.append (core _ suc) (label_bank _ next (Scalar.dimension
      (LayoutForms.lanes T.port T.degrees.tail (Visit.laneForm T _ k))) address endAt)

/-- Produce the very row loaded by the loop, retaining every outside address. -/
theorem row_writer (i t : Params) (link : Bool) :
    ∃ (scratch ticks : ℕ) (p : Code .exact ((14 + scratch) + 2)),
      ∀ s dst (mem : ℕ → ℕ) w, (∀ j, Fits w (visitWords T i t link s j)) →
        Fits w (dst + rowSize T i t) →
        ∃ y, ExecWithin w p (Row.initial (Visit.inputs s) scratch dst mem) y ticks ∧
          (InputWords.mk _ (visitWords T i t link s)).At dst y.mem ∧
          ∀ a, a < dst ∨ dst + rowSize T i t ≤ a → y.mem a = mem a := by
  obtain ⟨scratch, ticks, p, build⟩ := (visit_forms T i t link).writer_for_outputs
  refine ⟨scratch, ticks, p, ?_⟩
  intro s dst mem w fit cap
  obtain ⟨y, run, image⟩ := build s dst mem w fit cap
  refine ⟨y, run, ?_, ?_⟩
  · intro j
    rw [image, ScratchInput.installPrefix_read j.isLt]
    exact List.getD_ofFn _ j 0
  · intro a outside
    rw [image]
    exact ScratchInput.installPrefix_outside outside

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
