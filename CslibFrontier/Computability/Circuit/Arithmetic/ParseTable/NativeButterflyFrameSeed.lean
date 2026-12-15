/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry

/-!
# Supply the frame-generating loop with the actual root allocation
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.FrameSeed

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock ForbiddenRows LayoutExpression

variable {K D : Type} [Fintype D]

structure Fields where
  height : ℕ
  guesses : ℕ
  raw : ℕ
  shapes : ℕ
  widths : ℕ
  base : ℕ
  suffix : ℕ
  depth : ℕ
  port : ℕ

def words (a : Fields) : Fin 9 → ℕ :=
  ![a.height, a.guesses, a.raw, a.shapes, a.widths, a.base, a.suffix, a.depth, a.port]

def state (T : BlockTables K D) (a : Fields) : Visit.State :=
  let c := entryCursor a.height (T.degrees.headD T.port) (rootBase a.height T.degree a.widths)
    a.widths a.guesses a.port
  ⟨a.height, a.suffix, a.depth, c, a.raw, a.shapes, a.base⟩

def fields (T : BlockTables K D) (i t : Params) (base suffix depth port : ℕ) : Fields :=
  let h := T.inputLanes suffix depth
  let g := base + rowSize i t T * depth
  let raw := g + guessSize T suffix depth h
  let shapes := inputEnd T i t base suffix depth h
  ⟨h, g, raw, shapes, shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1),
    base, suffix, depth, port⟩

private def initial (extra : ℕ) (s : Visit.State) : Fin (Visit.Control.regs extra) → ℕ :=
  Fin.append (Fin.append (Visit.inputs s) (fun _ : Fin extra => 0)) ![0, 1]

private theorem live {e : ℕ} (s : Visit.State) (mem : ℕ → ℕ) :
    Visit.Control.Live s (⟨initial e s, mem⟩ : Data _) := by
  constructor
  · intro j
    change Fin.append _ _ ((j.castAdd e).castAdd 2) = _
    simp only [Fin.append_left]
  · exact Fin.append_right ..
  · exact Fin.append_right ..

private theorem stateBank (T : BlockTables K D) (e : ℕ) :
    Bank words (fun a => initial e (state T a)) := by
  have read (j : Fin 9) := Scalar.input (env := words) j
  have hn : Scalar words Fields.height := read 0
  have hg : Scalar words Fields.guesses := read 1
  have hr : Scalar words Fields.raw := read 2
  have hs : Scalar words Fields.shapes := read 3
  have hw : Scalar words Fields.widths := read 4
  have hb : Scalar words Fields.base := read 5
  have ht : Scalar words Fields.suffix := read 6
  have hd : Scalar words Fields.depth := read 7
  have hp : Scalar words Fields.port := read 8
  dsimp only [initial, Visit.inputs, state, entryCursor, rootBase, NativeChildGraph.rawGraph,
    NativeNextLabels.output, NativeNextLabels.labelBase, NativeNextLabels.frontier,
    NativeNextLabels.scratchBase, Arrays.toTables]
  layout_forms

/-- Public root words, loop initialization words and the complete schedule capacity. -/
def writerBound (T : BlockTables K D) (i t : Params) (a : Fields) :=
  max (max (Finset.univ.sup (words a)) (max (Finset.univ.sup (Visit.inputs (state T a))) 1))
    (Visit.Schedule.capacity T i t (state T a))

/-- From the nine scalar allocator fields, initialize the loop and produce the root frames. -/
theorem writer_with_capacity (T : BlockTables K D) (i t : Params) :
    ∃ (extra cost : ℕ) (p : Code .exact (9 + extra)),
      ∀ a (x : Data (9 + extra)) w, (∀ j, x.regs (j.castAdd extra) = words a j) →
        0 < a.height → Fits w (writerBound T i t a) →
        ∃ y, ExecWithin w p x y (cost * (a.depth + 1)) ∧
          y.mem = (Visit.Schedule.image T i t (state T a) a.depth).install a.base x.mem := by
  obtain ⟨e, per, body, run⟩ := Visit.Schedule.writer_with_capacity T i t
  have forms := Bank.append (f := fun a => words a) (fun j => Scalar.input j) (stateBank T e)
  obtain ⟨extra, overhead, prog, go⟩ := Assignments.phase_for_outputs forms body
  refine ⟨extra, overhead + per + 3, prog, ?_⟩
  intro a x w reads pos cap
  obtain ⟨u, exec, written⟩ := run (state T a) _ w (live _ x.mem) pos (cap.of_le (le_max_right ..))
  have initFit : Fits w (max (Finset.univ.sup (words a))
      (max (Finset.univ.sup (Visit.inputs (state T a))) 1)) := cap.of_le (le_max_left ..)
  have fit (j) : Fits w (Fin.append (words a) (initial e (state T a)) j) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      exact (initFit.of_le (le_max_left ..)).of_le
        (Finset.le_sup (f := words a) (Finset.mem_univ k))
    · rw [Fin.append_right]
      have stateFit := initFit.of_le (le_max_right ..)
      refine Fin.addCases (fun b => ?_) (fun b => ?_) k
      · simp only [initial, Fin.append_left]
        refine Fin.addCases (fun z => ?_) (fun z => ?_) b
        · rw [Fin.append_left]
          exact (stateFit.of_le (le_max_left ..)).of_le
            (Finset.le_sup (f := Visit.inputs (state T a)) (Finset.mem_univ z))
        · rw [Fin.append_right]
          exact Nat.two_pow_pos _
      · simp only [initial, Fin.append_right]
        fin_cases b
        · exact Nat.two_pow_pos _
        · exact stateFit.of_le (le_max_right ..)
  obtain ⟨y, both, mem, _⟩ := go a x w u _ reads fit exec
  refine ⟨y, both.mono ?_, mem.trans written⟩
  change overhead + (per * a.depth + 3) ≤ _
  simp only [Nat.mul_succ, Nat.add_mul]
  omega

/-- Package the concrete writer capacity with the native root initializer. -/
theorem exists_writer (T : BlockTables K D) (i t : Params) :
    ∃ (extra cost : ℕ) (p : Code .exact (9 + extra)) (bound : Fields → ℕ),
      ∀ a (x : Data (9 + extra)) w, (∀ j, x.regs (j.castAdd extra) = words a j) →
        0 < a.height → Fits w (bound a) →
        ∃ y, ExecWithin w p x y (cost * (a.depth + 1)) ∧
          y.mem = (Visit.Schedule.image T i t (state T a) a.depth).install a.base x.mem := by
  obtain ⟨extra, cost, p, run⟩ := writer_with_capacity T i t
  exact ⟨extra, cost, p, writerBound T i t, run⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.FrameSeed
