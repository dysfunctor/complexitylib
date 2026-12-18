/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePayloadLevel
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotTable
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

private theorem admissionBank (S : ShrinkGrid K) {m desc guesses shapes widths : α → ℕ}
    (hm : Word A m) (hd : Word A desc) (hg : Word A guesses) (hs : Word A shapes)
    (hw : Word A widths) :
    Columns A (fun x => NativeGraphAdmission.regs S (m x)
      ⟨desc x, guesses x, shapes x, widths x⟩) := by
  intro i
  by_cases inside : i.val - 38 < 11
  · simp only [NativeGraphAdmission.regs, inside, ↓reduceDIte, NativePayloadLevel.arguments]
    layout_column
    layout_arithmetic
  · simp only [NativeGraphAdmission.regs, inside, ↓reduceDIte]
    layout_arithmetic

private theorem slotBank (j out : ℕ) (first : Bool) {n r wb table dst : α → ℕ}
    (hn : Word A n) (hr : Dimension A r) (hw : Word A wb) (ht : Word A table)
    (hd : Word A dst) :
    Columns A (fun x => NativeSlotTable.arguments (n x) j (r x) out first (wb x) (table x)
      (dst x)) := by
  intro i
  by_cases inside : i.val - 29 < 9
  · simp only [NativeSlotTable.arguments, inside, ↓reduceDIte]
    layout_column
    dsimp only [bundleCount]
    layout_arithmetic
  · simp only [NativeSlotTable.arguments, inside, ↓reduceDIte]
    layout_arithmetic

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

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
