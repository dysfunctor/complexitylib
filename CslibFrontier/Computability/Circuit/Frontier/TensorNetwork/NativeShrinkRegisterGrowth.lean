/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLayoutGrowth
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage

/-!
# Word growth of the actual emitted shrinking registers

Addresses, dimensions and the suffix span bound the complete bank. Holding the tables fixed,
a single exponent covers both child branches, all inner degrees, and all register indices.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity

open WordRAM Geometry ShrinkVertexStep LayoutExpression
open Turing.MultiTapeTM (PolyBounded)

variable {K D : Type} [Fintype D]

/-- The eleven public scalars and the number of suffix positions determine the scale. -/
def registerScale (x : FrameLayout) := max (largest (LayoutForms.inputs x)) (2 ^ x.suffix)

theorem shrinkRegisters_le (T : BlockTables K D) (i t : Params) :
    ∃ k : ℕ, ∀ x : FrameLayout,
      largest (x.shrinkWords T i t) ≤ (registerScale x + 2) ^ k := by
  let A := polynomial registerScale
  have input (j : Fin 11) : Word A (fun x => LayoutForms.inputs x j) :=
    (PolyBounded.self (size := registerScale)).mono (fun x =>
      (Finset.le_sup (f := LayoutForms.inputs x) (Finset.mem_univ j)).trans (le_max_left ..))
  have c : RegisterForms.CursorData (A := A) FrameLayout.cursor :=
    ⟨⟨input 7, input 8, input 9, input 10⟩, input 3, input 4, input 5, input 6⟩
  have dimension : Dimension A FrameLayout.suffix :=
    ⟨input 1, (PolyBounded.self (size := registerScale)).mono (fun _ => le_max_right ..)⟩
  have bank : Columns A (fun x : FrameLayout => x.shrinkWords T i t) :=
    RegisterForms.argumentBank T.grid i t T.port T.degrees.tail (T.degrees.headD T.port) c
      (input 0) dimension (input 2)
  exact bank.exists_sup_le_pow

theorem shrinkRegisters_fits (T : BlockTables K D) (i t : Params) :
    ∃ k : ℕ, ∀ (x : FrameLayout) w, Fits w (registerScale x) →
      Fits (k * (w + 1) + 1) (largest (x.shrinkWords T i t)) := by
  obtain ⟨k, bound⟩ := shrinkRegisters_le T i t
  exact ⟨k, fun x _ fit => fits_of_polynomial_le (bound x) fit⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity
