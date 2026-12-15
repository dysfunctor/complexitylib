/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedForms
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeEndpointRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildRankProducer
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGatheredSlotRanks
import all CslibFrontier.Computability.WordRAM.GroupedRanks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSlotKeyRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSlotKeyRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSlotComparison
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRankedAddresses
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Register expressions for child endpoint sorting and rank-based dart addresses
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {α : Type} {A : Subsemiring (α → ℕ)}

private theorem ownerBank (j : ℕ) (flag : Bool) {G : α → Tables} {r : α → ℕ}
    (hg : Graph (A := A) G) (hr : Dimension A r) :
    Columns A (fun x => (NativeOwner.queryInitial (G x) j (r x) flag 0 (fun _ => 0)).regs) := by
  obtain ⟨colors, offsets, targets, shifts⟩ := hg
  have expanded := shrinkDimension j hr
  dsimp only [NativeOwner.queryInitial]
  apply Columns.update _ _ (Word.literal _)
  apply Columns.update _ _ (Word.literal _)
  layout_arithmetic

private theorem endpointBank (j : ℕ) (flag : Bool) {G : α → Tables}
    {r arcs slots desc base : α → ℕ} (hg : Graph (A := A) G) (hr : Dimension A r)
    (ha : Word A arcs) (hs : Word A slots) (hd : Word A desc) (hb : Word A base) :
    Columns A (fun x => (NativeEndpointRows.publicInitial (G x) j (r x) flag (arcs x)
      (slots x) (desc x) (base x) (fun _ => 0)).regs) := by
  dsimp only [NativeEndpointRows.publicInitial]
  apply Columns.append (Columns.constant _)
  apply Columns.append
  · exact fun i => ownerBank j flag hg hr (i.castAdd 3)
  · layout_arithmetic

private theorem slotRanks (j out : ℕ) {n r count slots desc ord key : α → ℕ}
    (hn : Word A n) (hr : Dimension A r) (hc : Word A count) (hs : Word A slots)
    (hd : Word A desc) (ho : Word A ord) (hk : Word A key) :
    Columns A (fun x => (NativeGatheredSlotRanks.initial (n x) j (r x) out (count x) (slots x)
      (desc x) (ord x) (key x) (fun _ => 0)).regs) := by
  have expanded := shrinkDimension j hr
  dsimp only [NativeGatheredSlotRanks.initial, NativeChildSlotKeyRows.initial,
    NativeChildSlotKeyRow.initial, NativeChildSlotComparison.initial,
    GroupedRanks.initial, arcCount]
  layout_arithmetic

/-- Either orientation's complete sorting, ranking and numbered-dart bank. -/
theorem dartBank (k j out : ℕ) (flag : Bool) {G : α → Tables}
    {n r positions arcs slots desc base : α → ℕ} (hg : Graph (A := A) G)
    (hn : Word A n) (hr : Dimension A r) (hp : Word A positions) (ha : Word A arcs)
    (hs : Word A slots) (hd : Word A desc) (hb : Word A base) :
    Columns A (fun x => (NativeChildDartTable.initial k (n x) j (r x) out (positions x) (arcs x)
      (slots x) (desc x) (base x) (G x) flag (fun _ => 0)).regs) := by
  dsimp only [NativeChildDartTable.initial, NativeOrdered.banks, NativeChildRankProducer.initial]
  apply Columns.append
  · apply Columns.append
    · exact sortBank k ha hp hb (endpointBank j flag hg hr ha hs hd hb)
    · apply slotRanks j out hn hr ha hs hd <;> layout_arithmetic
  · dsimp only [NativeRankedAddresses.initial, NativeChildDartTable.dartBase,
      NativeChildRankProducer.rankBase]
    layout_arithmetic

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {α : Type} {d : ℕ} {env : α → Fin d → ℕ}

theorem dartBank (k j out : ℕ) (flag : Bool) {G : α → Tables}
    {n r positions arcs slots desc base : α → ℕ} (hg : Graph (env := env) G)
    (hn : Scalar env n) (hr : Scalar env r) (hp : Scalar env positions) (ha : Scalar env arcs)
    (hs : Scalar env slots) (hd : Scalar env desc) (hb : Scalar env base) :
    Bank env (fun x => (NativeChildDartTable.initial k (n x) j (r x) out (positions x) (arcs x)
      (slots x) (desc x) (base x) (G x) flag (fun _ => 0)).regs) :=
  RegisterForms.dartBank (A := scalars env) k j out flag hg hn (Scalar.dimension hr) hp ha hs hd hb

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms
