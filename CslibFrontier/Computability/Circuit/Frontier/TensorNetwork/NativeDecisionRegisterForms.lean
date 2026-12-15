/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePrefixForms
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Public register expressions for the deciding shrinking schedule

The candidate-independent register rows include the two guard constants and both possible
child graph layouts at every level. Each column is computed from the original frame fields.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock LayoutExpression RegisterForms

variable {α K : Type} {A : Subsemiring (α → ℕ)}

private theorem prefix_forms (S : ShrinkGrid K) (k j out : ℕ) {c : α → Cursor}
    {n r shapes : α → ℕ} (hc : CursorData (A := A) c) (hn : Word A n)
    (hr : Dimension A r) (hs : Word A shapes) :
    Columns A (fun x => (initial k S (c x) (n x) j (r x) out (shapes x) (fun _ => 0)).regs) := by
  obtain ⟨graph, base, width, guesses, _⟩ := hc
  obtain ⟨motifs, desc, slots, _, _, _, _⟩ := arenaData j out hn hr base
  dsimp only [initial, NativeDecidingSlots.start, NativeSelectedSlots.initial, NativeOrdered.banks,
    NativeSelectedSlots.params]
  apply Columns.append
  · apply Columns.append (pieceBank k j graph hn hr base width)
    apply admissionBank S <;> layout_arithmetic
  · apply Columns.append
    · apply Columns.append
      · apply Columns.append
        · layout_arithmetic
        · dsimp only [bundleCount]
          layout_arithmetic
      · layout_arithmetic
    · apply Columns.append <;> apply slotBank <;> layout_arithmetic

/-- Uniform expressions for all registers, including successors selected by the physical verdict. -/
theorem args_forms (S : ShrinkGrid K) (i t : Params) (port : ℕ) (js : List ℕ) (j : ℕ)
    {c : α → Cursor} {n suffix shapes : α → ℕ} (hc : CursorData (A := A) c) (hn : Word A n)
    (hr : Dimension A suffix) (hs : Word A shapes) :
    Columns A (fun x => args S i t port (suffix x) (shapes x) js (n x) j (c x)) := by
  induction js generalizing c n j with
  | nil =>
    let dim := (Dimension.literal (A := A) port).add hr
    obtain ⟨_, desc, slots, _, ranks, _, _⟩ := arenaData j (2 ^ port) hn dim hc.base
    dsimp only [args, Terminal.state, NativeOrdered.banks]
    apply Columns.append (prefix_forms S t.k j _ hc hn dim hs)
    apply Columns.append <;> exact terminalChild _ _ _ _ _ hc.graph hn dim slots desc ranks
  | cons next js ih =>
    have tail := lanes port js hr
    have dim := shrinkDimension next tail
    obtain ⟨_, desc, slots, _, ranks, _, _⟩ := arenaData j (2 ^ next) hn dim hc.base
    dsimp only [args, Interior.state, NativeOrdered.banks]
    apply Columns.append _ (ih next (advanceData S j next hc hn tail) (hn.mul (Word.literal _)))
    apply Columns.append (prefix_forms S i.k j _ hc hn dim hs)
    apply Columns.append <;> exact interiorChild _ _ _ _ _ hc.graph hn tail slots desc ranks

/-- A fixed expression-row writer for the entire deciding shrink bank. -/
theorem shrink_writer {D : Type} [Fintype D] (T : BlockTables K D) (i t : Params) :
    let words := fun f : FrameLayout => args T.grid i t T.port f.suffix f.shapes T.degrees.tail
      f.n (T.degrees.headD T.port) f.cursor
    ∃ (scratch ticks : ℕ) (p : Code .exact ((11 + scratch) + 2)),
      ∀ f dst (mem : ℕ → ℕ) w, (∀ j, Fits w (words f j)) →
        Fits w (dst + size i t T.degrees.tail) →
        ∃ y, ExecWithin w p (LayoutExpression.Row.initial (LayoutForms.inputs f) scratch dst mem) y
          ticks ∧ y.mem = ScratchInput.installPrefix mem ((List.ofFn (words f)).getD · 0) dst
            (size i t T.degrees.tail) := by
  intro words
  have input (j : Fin 11) := LayoutExpression.Scalar.input (env := LayoutForms.inputs) j
  have c : LayoutForms.CursorData (env := LayoutForms.inputs) FrameLayout.cursor :=
    ⟨⟨input 7, input 8, input 9, input 10⟩, input 3, input 4, input 5, input 6⟩
  have columns : LayoutExpression.Bank LayoutForms.inputs words :=
    args_forms (A := scalars LayoutForms.inputs) T.grid i t T.port T.degrees.tail
      (T.degrees.headD T.port) c (input 0) (Scalar.dimension (input 1)) (input 2)
  exact columns.writer_for_outputs

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
