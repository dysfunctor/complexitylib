/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyPrivateInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry

/-!
# One history-independent capacity for the generated butterfly iteration
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.FrameSeed

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock

variable {K D : Type} [Fintype D]

def capacity (T : BlockTables K D) (i t : Params) (prep : Fields → ℕ) (a : Fields) :=
  Capacity.largest (![startupBound T i t a.base a.height a.port, prep a,
    Capacity.visits T i t (rootLayouts T i t a.suffix a.depth a.height a.port a.base a.shapes
      a.widths), Capacity.width T a.depth a.port,
    Capacity.largest (fun z => (T.grid.shape z).bound)]
    : Fin 5 → ℕ)

theorem capacity_spec [Field K] [DecidableEq D] (T : BlockTables K D) (enc : T.Encoding)
    (i t : Params) (prep : Fields → ℕ) (a : Fields) {w : ℕ} (fit : Fits w (capacity T i t prep a)) :
    Fits w (startupBound T i t a.base a.height a.port) ∧ Fits w (prep a) ∧
      (∀ x ∈ rootLayouts T i t a.suffix a.depth a.height a.port a.base a.shapes a.widths,
        x.WordLimits T i t w ∧ Fits w (T.fieldGrowth * (x.cursor.widthBound + 1))) ∧
      ∀ z, Fits w (T.grid.shape z).bound := by
  let xs := rootLayouts T i t a.suffix a.depth a.height a.port a.base a.shapes a.widths
  have stages : Fits w (Capacity.visits T i t xs) := Capacity.entry fit 2
  have widths : Fits w (Capacity.width T a.depth a.port) := Capacity.entry fit 3
  refine ⟨Capacity.entry fit 0, Capacity.entry fit 1, ?_,
    fun z => Capacity.entry (f := fun z => (T.grid.shape z).bound) (Capacity.entry fit 4) z⟩
  intro x hx
  refine ⟨Capacity.visits_fits T enc i t stages x hx, widths.of_le ?_⟩
  exact Capacity.widths_le T _ _ _ _ _ _ x hx

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.FrameSeed
