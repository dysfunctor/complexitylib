/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCompleteFrame
public import CslibFrontier.Computability.WordRAM.LayoutExpressionAssignments
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionTotals
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames

/-!
# Compute the transition between two visits to the public frame writer

At a linked visit, the counter has already been decremented. It counts visits after the next
one. Both the memory cursor and the private tape offsets advance by the public recurrence.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit

open WordRAM Geometry ShrinkVertexStep ForbiddenRows LayoutExpression LayoutForms

variable {K D : Type} [Fintype D]

structure State where
  n : ℕ
  suffix : ℕ
  remaining : ℕ
  cursor : Cursor
  raw : ℕ
  shapes : ℕ
  address : ℕ

def inputs (s : State) : Fin 14 → ℕ :=
  ![s.n, s.remaining, s.shapes, s.cursor.base, s.cursor.widths, s.cursor.guesses,
    s.cursor.widthBound, s.cursor.graph.colors, s.cursor.graph.offsets,
    s.cursor.graph.targets, s.cursor.graph.shifts, s.raw, s.address, s.suffix]

def layout (T : BlockTables K D) (s : State) (k : ℕ) : FrameLayout :=
  ⟨s.n, T.inputLanes s.suffix k, s.cursor, s.raw, s.shapes⟩

def advanceAt (T : BlockTables K D) (s : State) (depth rowWords : ℕ) : State :=
  let x := layout T s depth
  let next := T.nextBases s.n
  { s with
    n := next
    cursor := x.nextCursor T next
    raw := s.raw + x.indexWords T
    address := s.address + rowWords }

def advance (T : BlockTables K D) (i t : Params) (s : State) : State :=
  advanceAt T s (s.remaining + 1) (rowSize i t T)

/-- The state passed to the following visit represents exactly the tail of the public layout. -/
theorem layouts_advance (T : BlockTables K D) (i t : Params) (s : State) :
    let a := advance T i t s
    publicLayouts T s.suffix s.shapes (s.remaining + 2) s.n s.cursor s.raw =
      layout T s (s.remaining + 1) ::
        publicLayouts T a.suffix a.shapes (a.remaining + 1) a.n a.cursor a.raw := rfl

private theorem before {α : Type} {d : ℕ} {env : α → Fin d → ℕ} {f : α → ℕ}
    (js : List ℕ) (h : Scalar env f) : Scalar env (fun x => beforeRefresh js (f x)) := by
  have eq (x) : beforeRefresh js (f x) = f x * beforeRefresh js 1 := by
    simpa using beforeRefresh_scale js (f x) 1
  simp_rw [eq]
  exact h.mul (Scalar.literal _)

theorem laneForm (T : BlockTables K D) (k : State → ℕ) (h : Scalar inputs k) :
    Scalar inputs (fun s => T.inputLanes s.suffix (k s)) := by
  simp_rw [BlockTables.inputLanes_eq]
  exact (h.mul (Scalar.literal _)).add (Scalar.input 13)

/-- Update a public visit with the chosen suffix depth and register-row stride. -/
theorem advanceAtBank (T : BlockTables K D) (depth : State → ℕ) (rowWords : ℕ)
    (height : Scalar inputs depth) :
    Bank inputs (fun s => inputs (advanceAt T s (depth s) rowWords)) := by
  let x (s : State) := layout T s (depth s)
  have read (j : Fin 14) := Scalar.input (env := inputs) j
  have n : Scalar inputs State.n := read 0
  have k : Scalar inputs State.remaining := read 1
  have shapes : Scalar inputs State.shapes := read 2
  have base : Scalar inputs (fun s => s.cursor.base) := read 3
  have guesses : Scalar inputs (fun s => s.cursor.guesses) := read 5
  have bound : Scalar inputs (fun s => s.cursor.widthBound) := read 6
  have raw : Scalar inputs State.raw := read 11
  have address : Scalar inputs State.address := read 12
  have root : Scalar inputs State.suffix := read 13
  have suffix : Scalar inputs (fun s => (x s).suffix) := laneForm T _ height
  have cg : Scalar inputs (fun s => (x s).cursor.guesses) := guesses
  have cb : Scalar inputs (fun s => (x s).cursor.widthBound) := bound
  have next : Scalar inputs (fun s => T.nextBases s.n) :=
    (before T.degrees n).mul (Scalar.literal _)
  have nodes : Scalar inputs (fun s => (x s).nodes T) :=
    before T.degrees.tail (n.mul (Scalar.literal _))
  let p := TerminalArena.plan T.port T.degrees.tail (T.degrees.headD T.port)
  have start : Scalar inputs (fun s => p.base s.n (x s).suffix s.cursor.base) := by
    dsimp only [TerminalArena.Plan.base]
    layout_forms
  have arenaEq : (fun s => (x s).arena T) = fun s =>
      arena (s.n * p.nodes) p.degree (T.port + (x s).suffix) (2 ^ T.port)
        (p.base s.n (x s).suffix s.cursor.base) :=
    funext fun _ => TerminalArena.finalArena_eq ..
  have arenaForm : ArenaData (env := inputs) (fun s => (x s).arena T) := by
    rw [arenaEq]
    exact arenaData _ _ (n.mul (Scalar.literal _)) ((Scalar.literal _).add suffix) start
  have routes : Scalar inputs (fun s => ((x s).arena T).routes) := arenaForm.routes
  have width : Scalar inputs (fun s => ((x s).work T).arrays.widths.width) := by
    dsimp only [FrameLayout.work, workspace]
    layout_forms
  have free : Scalar inputs (fun s => (x s).frontier T) := by
    dsimp only [FrameLayout.frontier, FrameLayout.work, workspace]
    layout_forms
  have words : Scalar inputs (fun s => (x s).guessWords T) := by
    let js := (T.degrees.headD T.port) :: T.degrees.tail
    have eq (s : State) : (x s).guessWords T =
        (s.n * 2 ^ (x s).suffix) * guessRows T.port 0 js 1 * 8 := by
      change guessRows T.port (x s).suffix js s.n * 8 = _
      simpa only [Nat.mul_one] using
        congrArg (· * 8) (guessRows_scale T.port (x s).suffix s.n js 1)
    simp_rw [eq]
    layout_forms
  have indices : Scalar inputs (fun s => (x s).indexWords T) := by
    dsimp only [FrameLayout.indexWords]
    layout_forms
  change Bank inputs (fun s => ![T.nextBases s.n, s.remaining, s.shapes,
    ((x s).nextCursor T (T.nextBases s.n)).base, ((x s).nextCursor T (T.nextBases s.n)).widths,
    ((x s).nextCursor T (T.nextBases s.n)).guesses,
    ((x s).nextCursor T (T.nextBases s.n)).widthBound,
    ((x s).nextCursor T (T.nextBases s.n)).graph.colors,
    ((x s).nextCursor T (T.nextBases s.n)).graph.offsets,
    ((x s).nextCursor T (T.nextBases s.n)).graph.targets,
    ((x s).nextCursor T (T.nextBases s.n)).graph.shifts,
    s.raw + (x s).indexWords T, s.address + rowWords, s.suffix])
  dsimp only [FrameLayout.nextCursor, entryCursor, NativeChildGraph.rawGraph,
    NativeNextLabels.output, NativeNextLabels.labelBase, Arrays.toTables,
    NativeNextLabels.frontier, NativeNextLabels.scratchBase]
  layout_forms

/-- Each successor word is computed from the fourteen current public words. -/
theorem advanceBank (T : BlockTables K D) (i t : Params) :
    Bank inputs (fun s => inputs (advance T i t s)) :=
  advanceAtBank T _ _ ((Scalar.input 1).add (Scalar.literal 1))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit
