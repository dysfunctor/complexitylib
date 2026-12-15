/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCursorForms
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRecord
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeySort
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePieceAssembly
import all CslibFrontier.Algorithms.WordRAM.CountingSort

/-!
# Register expressions for ordered arc grouping and the shrinking piece table
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM ShrinkVertexStep Geometry LayoutExpression Cslib.Algorithms.WordRAM

variable {α : Type} {A : Subsemiring (α → ℕ)}

theorem arcBank (j : ℕ) {G : α → Tables} {r count base : α → ℕ} (hg : Graph (A := A) G)
    (hr : Dimension A r) (hc : Word A count) (hb : Word A base) :
    Columns A (fun x => (NativeArc.initial (G x) j (r x) 0 (count x) (base x)
      (fun _ => 0)).regs) := by
  obtain ⟨colors, offsets, targets, shifts⟩ := hg
  intro i
  dsimp only [NativeArc.initial]
  by_cases zero : i = 0
  · simp only [ite_eq_left zero]
    layout_arithmetic
  by_cases small : i.val < 15
  · simp only [ite_eq_right zero, dite_eq_left small]
    layout_column
    have expanded := shrinkDimension j hr
    layout_arithmetic
  by_cases atCount : i = 15
  · simpa only [ite_eq_right zero, dite_eq_right small, ite_eq_left atCount] using hc
  by_cases atBase : i = 16
  · simpa only [ite_eq_right zero, dite_eq_right small, ite_eq_right atCount,
      ite_eq_left atBase] using hb
  simp only [ite_eq_right zero, dite_eq_right small, ite_eq_right atCount, ite_eq_right atBase]
  layout_arithmetic

theorem sortBank (k : ℕ) {R : ℕ} {src dst base : α → ℕ} {start : α → Data R}
    (hs : Word A src) (hd : Word A dst) (hb : Word A base)
    (args : Columns A (fun x => (start x).regs)) :
    Columns A (fun x => (NativeKeySort.initial k (src x) (dst x) (base x) (start x)).regs) := by
  dsimp only [NativeKeySort.initial]
  apply Columns.append args
  apply Columns.append _ (Columns.constant _)
  apply Columns.snoc _ hb
  intro i
  fin_cases i
  · exact hd
  · exact hs
  · exact Word.literal 2
  · exact Word.literal 0
  · exact hb

theorem orderedBank (k j : ℕ) {G : α → Tables} {n r base : α → ℕ} (hg : Graph (A := A) G)
    (hn : Word A n) (hr : Dimension A r) (hb : Word A base) :
    Columns A (fun x => (NativeOrdered.initial k (G x) (n x) j (r x) (base x)
      (fun _ => 0)).regs) := by
  have src : Word A (fun x => arcCount (n x) j (r x)) := by
    have expanded := shrinkDimension j hr
    dsimp only [arcCount]
    layout_arithmetic
  have dst : Word A (fun x => bundleCount (n x) j (r x)) := by
    dsimp only [bundleCount]
    layout_arithmetic
  dsimp only [NativeOrdered.initial, NativeOrdered.banks]
  apply Columns.append
  · apply Columns.append
    · exact sortBank k src dst hb (arcBank j hg hr src hb)
    · apply arcBank j hg hr src
      layout_arithmetic
  · dsimp only [NativeOrdered.scatterRegs]
    layout_arithmetic

theorem pieceBank (k j : ℕ) {G : α → Tables} {n r base wb : α → ℕ} (hg : Graph (A := A) G)
    (hn : Word A n) (hr : Dimension A r) (hb : Word A base) (hw : Word A wb) :
    Columns A (fun x => (NativePieceTable.initial k (G x) (n x) j (r x) (base x) (wb x)
      (fun _ => 0)).regs) := by
  dsimp only [NativePieceTable.initial, NativeOrdered.banks]
  apply Columns.append (orderedBank k j hg hn hr hb)
  have expanded := shrinkDimension j hr
  dsimp only [NativePieceTable.regs, bundleCount, arcCount]
  layout_arithmetic

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms

open WordRAM ShrinkVertexStep Geometry LayoutExpression Cslib.Algorithms.WordRAM

variable {α : Type} {d : ℕ} {env : α → Fin d → ℕ}

theorem arcBank (j : ℕ) {G : α → Tables} {r count base : α → ℕ} (hg : Graph (env := env) G)
    (hr : Scalar env r) (hc : Scalar env count) (hb : Scalar env base) :
    Bank env (fun x => (NativeArc.initial (G x) j (r x) 0 (count x) (base x)
      (fun _ => 0)).regs) :=
  RegisterForms.arcBank (A := scalars env) j hg (Scalar.dimension hr) hc hb

theorem sortBank (k : ℕ) {R : ℕ} {src dst base : α → ℕ} {start : α → Data R}
    (hs : Scalar env src) (hd : Scalar env dst) (hb : Scalar env base)
    (args : Bank env (fun x => (start x).regs)) :
    Bank env (fun x => (NativeKeySort.initial k (src x) (dst x) (base x) (start x)).regs) :=
  RegisterForms.sortBank (A := scalars env) k hs hd hb args

theorem orderedBank (k j : ℕ) {G : α → Tables} {n r base : α → ℕ} (hg : Graph (env := env) G)
    (hn : Scalar env n) (hr : Scalar env r) (hb : Scalar env base) :
    Bank env (fun x => (NativeOrdered.initial k (G x) (n x) j (r x) (base x)
      (fun _ => 0)).regs) :=
  RegisterForms.orderedBank (A := scalars env) k j hg hn (Scalar.dimension hr) hb

theorem pieceBank (k j : ℕ) {G : α → Tables} {n r base wb : α → ℕ} (hg : Graph (env := env) G)
    (hn : Scalar env n) (hr : Scalar env r) (hb : Scalar env base) (hw : Scalar env wb) :
    Bank env (fun x => (NativePieceTable.initial k (G x) (n x) j (r x) (base x) (wb x)
      (fun _ => 0)).regs) :=
  RegisterForms.pieceBank (A := scalars env) k j hg hn (Scalar.dimension hr) hb hw

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.LayoutForms
