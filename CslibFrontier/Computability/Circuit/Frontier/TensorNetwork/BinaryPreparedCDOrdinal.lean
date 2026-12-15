/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkNumbering
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifArc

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
  let z := (BitString.equivFin bits lane).val
  let H := 2 ^ bits
  have hH : 0 < H := Nat.two_pow_pos _
  have hd : 0 < d := Nat.zero_lt_of_lt slot.isLt
  have hZ : z < H := (BitString.equivFin bits lane).isLt
  change halfWireOrdinal d H (z + H * (slot.val + d * x.val)) incoming =
    (z + H * x.val) * (d + d) + _
  have divLane : (z + H * (slot.val + d * x.val)) / H = slot.val + d * x.val := by
    rw [Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hZ, Nat.zero_add]
  have modLane : (z + H * (slot.val + d * x.val)) % H = z := by
    rw [Nat.mul_comm H, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hZ]
  have divSlot : (slot.val + d * x.val) / d = x.val := by
    rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt slot.isLt, Nat.zero_add]
  have modSlot : (slot.val + d * x.val) % d = slot.val := by
    rw [Nat.mul_comm d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt slot.isLt]
  dsimp only [halfWireOrdinal]
  rw [divLane, modLane, divSlot, modSlot]
  cases incoming
  · change (x.val * H + z) * (d + d) + 0 + slot.val =
      (z + H * x.val) * (d + d) + slot.val
    ring
  · change (x.val * H + z) * (d + d) + d + slot.val =
      (z + H * x.val) * (d + d) + (d + slot.val)
    ring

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
  let num := inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute
  let a := step.motifArc m.motif
  have eEq : num.edges a = m.motif.val := num.edges.apply_symm_apply _
  have route (a : Arc n (2 ^ j) (shrinkBits j r)) :
      num.edges (A.route a) = step.geometry.move (num.edges a) := by
    obtain ⟨a, g⟩ := a
    exact (step.inputRoute a g).symm
  change num.edges.symm (step.geometry.cdDart m.motif atC) = _
  unfold cdDart
  by_cases incoming : step.geometry.cdIncoming m.motif atC
  · rw [ite_eq_left incoming, ite_eq_left incoming]
    apply num.edges.injective
    rw [Equiv.apply_symm_apply]
    exact ((route a).trans (congrArg step.geometry.move eEq)).symm
  · rw [ite_eq_right incoming, ite_eq_right incoming]
    rfl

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
