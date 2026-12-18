/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable

/-!
# Physical order for the immediate prepared records of a shrinking vertex

Number child half-wires first and old half-wires next. The latter follow the
actual stable placement row, with departures before arrivals for each owner.
A final order on the local party records extends this exact prefix.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

variable {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- The physical half-wire width comes from the original departure dart, or
from the inverse-routed dart at an arrival, as read by the original tensor. -/
theorem prepare_oldHalf (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)
    (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j))
    (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    let eval := step.preparedTerm N term S grid
    eval.prepare v h bits (step.halfKey v u s) =
      some ⟨N.width (A.halfArc u.val s), eval.oldAssignment v h bits u (A.halfArc u.val s)⟩ := by
  intro eval
  let args := h.1 (step.fiberEquiv v u)
  cases s with
  | inl s => exact congrArg some (step.originalArguments_departure v N u args s).symm
  | inr s => exact congrArg some (step.originalArguments_arrival v N u args s).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
