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

private theorem terminalBank (S : ShrinkGrid K) (p : Params) (j out : ℕ) {c : α → Cursor}
    {n r shapes : α → ℕ} (hc : CursorData (A := A) c) (hn : Word A n)
    (hr : Dimension A r) (hs : Word A shapes) :
    Columns A (fun x => (terminalState S p (c x) (n x) j (r x) out (shapes x)
      (fun _ => 0)).regs) := by
  obtain ⟨_, desc, slots, _, ranks, _, _⟩ := arenaData j out hn hr hc.base
  dsimp only [terminalState, NativeOrdered.banks]
  apply Columns.append (prefixBank S p j out hc hn hr hs)
  apply Columns.append <;> exact terminalChild _ _ _ _ _ hc.graph hn hr slots desc ranks

private theorem interiorBank (S : ShrinkGrid K) (p : Params) (j next : ℕ) {c : α → Cursor}
    {n tail shapes : α → ℕ} (hc : CursorData (A := A) c) (hn : Word A n)
    (ht : Dimension A tail) (hs : Word A shapes) :
    Columns A (fun x => (interiorState S p (c x) (n x) j next (tail x) (shapes x)
      (fun _ => 0)).regs) := by
  have hr := shrinkDimension next ht
  obtain ⟨_, desc, slots, _, ranks, _, _⟩ := arenaData j (2 ^ next) hn hr hc.base
  dsimp only [interiorState, NativeOrdered.banks]
  apply Columns.append (prefixBank S p j (2 ^ next) hc hn hr hs)
  apply Columns.append <;> exact interiorChild _ _ _ _ _ hc.graph hn ht slots desc ranks

/-- A fixed expression for every register at every degree of the input table. -/
theorem argumentBank (S : ShrinkGrid K) (i t : Params) (port : ℕ) (js : List ℕ) (j : ℕ)
    {c : α → Cursor} {n suffix shapes : α → ℕ} (hc : CursorData (A := A) c) (hn : Word A n)
    (hr : Dimension A suffix) (hs : Word A shapes) :
    Columns A (fun x => arguments S i t port (suffix x) (shapes x) js (n x) j (c x)) := by
  induction js generalizing c n j with
  | nil => exact terminalBank S t j _ hc hn ((Dimension.literal port).add hr) hs
  | cons next js ih =>
    have tail := lanes port js hr
    exact Columns.append (interiorBank S i j next hc hn tail hs)
      (ih next (advanceData S j next hc hn tail) (hn.mul (Word.literal _)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {α K D : Type} {d : ℕ} {env : α → Fin d → ℕ}

theorem argumentBank (S : ShrinkGrid K) (i t : Params) (port : ℕ) (js : List ℕ) (j : ℕ)
    {c : α → Cursor} {n suffix shapes : α → ℕ} (hc : CursorData (env := env) c) (hn : Scalar env n)
    (hr : Scalar env suffix) (hs : Scalar env shapes) :
    Bank env (fun x => arguments S i t port (suffix x) (shapes x) js (n x) j (c x)) :=
  RegisterForms.argumentBank (A := scalars env) S i t port js j hc hn (Scalar.dimension hr) hs

@[expose] def inputs (x : FrameLayout) : Fin 11 → ℕ :=
  ![x.n, x.suffix, x.shapes, x.cursor.base, x.cursor.widths, x.cursor.guesses, x.cursor.widthBound,
    x.cursor.graph.colors, x.cursor.graph.offsets, x.cursor.graph.targets, x.cursor.graph.shifts]

theorem shrinkBank [Fintype D] (T : BlockTables K D) (i t : Params) :
    Bank inputs (fun x => x.shrinkWords T i t) := by
  have input (j : Fin 11) := Scalar.input (env := inputs) j
  have c : CursorData (env := inputs) FrameLayout.cursor :=
    ⟨⟨input 7, input 8, input 9, input 10⟩, input 3, input 4, input 5, input 6⟩
  exact argumentBank T.grid i t T.port T.degrees.tail (T.degrees.headD T.port) c
    (input 0) (input 1) (input 2)

/-- One exact program emits the shrinking portion of every visit, preserving exterior memory. -/
theorem shrinking_writer_for_outputs [Fintype D] (T : BlockTables K D) (i t : Params) :
    ∃ (scratch ticks : ℕ) (p : Code .exact ((11 + scratch) + 2)),
      ∀ x dst (mem : ℕ → ℕ) w, (∀ j, Fits w (x.shrinkWords T i t j)) →
        Fits w (dst + registers i t T.degrees.tail) →
        ∃ y, ExecWithin w p (Row.initial (inputs x) scratch dst mem) y ticks ∧
          y.mem = ScratchInput.installPrefix mem ((List.ofFn (x.shrinkWords T i t)).getD · 0)
            dst (registers i t T.degrees.tail) :=
  (shrinkBank T i t).writer_for_outputs

/-- Word envelope for the shrinking row writer. -/
theorem exists_shrinking_writer [Fintype D] (T : BlockTables K D) (i t : Params) :
    ∃ (scratch ticks : ℕ) (p : Code .exact ((11 + scratch) + 2)) (bound : FrameLayout → ℕ),
      ∀ x dst (mem : ℕ → ℕ) w, Fits w (bound x) → Fits w (dst + registers i t T.degrees.tail) →
        ∃ y, ExecWithin w p (Row.initial (inputs x) scratch dst mem) y ticks ∧
          y.mem = ScratchInput.installPrefix mem ((List.ofFn (x.shrinkWords T i t)).getD · 0)
            dst (registers i t T.degrees.tail) := by
  obtain ⟨scratch, ticks, p, run⟩ := shrinking_writer_for_outputs T i t
  refine ⟨scratch, ticks, p, fun x => Finset.univ.sup (x.shrinkWords T i t), ?_⟩
  intro x dst mem w fit cap
  exact run x dst mem w
    (fun j => fit.of_le (Finset.le_sup (f := x.shrinkWords T i t) (Finset.mem_univ j))) cap

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms
