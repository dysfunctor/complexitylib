/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource

/-!
# Raw CD half-wire ordinals from the numbered graph

The original CD motif ordinal and the selected orientation give the literal
address on the globally numbered old half-wire tape.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout ShrinkVertexStep

/-- Decode a numbered dart into its position-major oriented half-wire ordinal. -/
def halfWireOrdinal (degree lanes dart : ℕ) (incoming : Bool) : ℕ :=
  let baseSlot := dart / lanes
  let position := baseSlot / degree * lanes + dart % lanes
  let slot := baseSlot % degree
  position * (degree + degree) + (if incoming then degree else 0) + slot

/-- The word computed by the arithmetic decoder is the actual original half-slot ordinal. -/
theorem halfWireOrdinal_arc {n d bits : ℕ} (e : Arc n d bits) (incoming : Bool) :
    let slot : Fin d := let ((_, j), _) := e; j
    halfWireOrdinal d (2 ^ bits) (arcNumber n d bits e).val incoming =
      (positionNumber n bits (site e)).val * (d + d) +
        (finSumFinEquiv (if incoming then Sum.inr slot else Sum.inl slot :
          Fin d ⊕ Fin d)).val := by
  obtain ⟨⟨x, slot⟩, lane⟩ := e
  intro k
  obtain ⟨row, suffix, base, port, _⟩ :=
    PlacementTable.Tables.arcNumber_coordinates (x, slot) lane
  dsimp only [halfWireOrdinal]
  rw [row, suffix, base, port]
  have pos : (positionNumber n bits (site ((x, slot), lane))).val =
      x.val * 2 ^ bits + (BitString.equivFin bits lane).val := by
    change _ + 2 ^ bits * x.val = _
    ac_rfl
  rw [pos]
  cases incoming <;> simp [k, finSumFinEquiv, add_assoc, Nat.add_comm d slot.val]

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (atC : Bool)

/-- The actual CD endpoint is the original numbered motif dart or its actual route. -/
theorem cdEndpoint_route :
    step.cdEndpoint v m atC =
      if step.geometry.cdIncoming m.motif atC then A.route (step.motifArc m.motif)
      else step.motifArc m.motif := by
  apply step.inputNumbering.edges.injective
  change step.inputNumbering.edges (step.inputNumbering.edges.symm _) = _
  rw [Equiv.apply_symm_apply, cdDart, apply_ite step.inputNumbering.edges,
    step.inputNumbering_route, motifArc, Equiv.apply_symm_apply]

/-- The old hidden-bank request takes only the numbered motif arc, the route and the side bit. -/
theorem cdHalfWireOrdinal :
    let incoming := step.geometry.cdIncoming m.motif atC
    let a := if incoming then A.route (step.motifArc m.motif) else step.motifArc m.motif
    let e := step.cdEndpoint v m atC
    let slot := let ((_, k), _) := e; k
    halfWireOrdinal (2 ^ j) (2 ^ shrinkBits j r) (arcNumber n _ _ a).val incoming =
      (positionNumber n _ (site e)).val * (2 ^ j + 2 ^ j) +
        (finSumFinEquiv (if incoming then Sum.inr slot else Sum.inl slot :
          Fin (2 ^ j) ⊕ Fin (2 ^ j))).val := by
  intro incoming a e slot
  have actual : e = a := step.cdEndpoint_route v m atC
  rw [← actual]
  exact halfWireOrdinal_arc e incoming

end ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
