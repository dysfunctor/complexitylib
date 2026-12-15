/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedForms
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePayloadLevel
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotTable
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Native expressions for admission and both selected shrinking layouts
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM Geometry ShrinkVertexStep LayoutExpression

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

/-- The complete ordered-piece, admission, cut, and two selected-slot banks at one level. -/
theorem prefixBank (S : ShrinkGrid K) (p : Params) (j out : ℕ) {c : α → Cursor}
    {n r shapes : α → ℕ} (hc : CursorData (A := A) c) (hn : Word A n)
    (hr : Dimension A r) (hs : Word A shapes) :
    Columns A (fun x => (prefixState S p (c x) (n x) j (r x) out (shapes x)
      (fun _ => 0)).regs) := by
  obtain ⟨graph, base, width, guesses, _⟩ := hc
  obtain ⟨motifs, desc, slots, _, _, _, _⟩ := arenaData j out hn hr base
  dsimp only [prefixState, NativeSelectedSlots.initial, NativeOrdered.banks,
    NativeSelectedSlots.params]
  apply Columns.append
  · apply Columns.append
    · apply Columns.append
      · apply Columns.append (pieceBank p.k j graph hn hr base width)
        apply admissionBank S <;> layout_arithmetic
      · layout_arithmetic
    · layout_arithmetic
  · apply Columns.append <;> apply slotBank <;> layout_arithmetic

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {α K : Type} {d : ℕ} {env : α → Fin d → ℕ}

theorem prefixBank (S : ShrinkGrid K) (p : Params) (j out : ℕ) {c : α → Cursor}
    {n r shapes : α → ℕ} (hc : CursorData (env := env) c) (hn : Scalar env n)
    (hr : Scalar env r) (hs : Scalar env shapes) :
    Bank env (fun x => (prefixState S p (c x) (n x) j (r x) out (shapes x) (fun _ => 0)).regs) :=
  RegisterForms.prefixBank (A := scalars env) S p j out hc hn (Scalar.dimension hr) hs

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms
