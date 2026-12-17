/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkSlotComparison
import Mathlib.Order.Preorder.Finite

/-!
# Grouped sorted ranks are the actual numbered child slots

Sort the full physical slot enumeration by its actual endpoint and normalized
identifier. Every group has exactly the output degree because it includes
the actual zero-width padding. The ordinal modulo this degree recovers the
source or destination rank used in the selected numbered child graph.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "k" => tagBits (2 ^ j)
local notation "G" => ShrinkVertexStep.geometry step
local notation "pad" => cyclicTag (tagNumbers k)
local notation "Id" => Geometry.PaddedSlot G (ShrinkVertexStep.layout step) out

/-- The order on this term's actual physical identifiers. -/
@[instance_reducible] def slotOrder : LinearOrder Id :=
  (G).compactIdentifierOrder supplyNumbers step.layout out (Nat.two_pow_pos j)

/-- The actual endpoint and local rank in the direction chosen for the scan. -/
def rankedEndpoint (outgoing : Bool) : Id ≃
    Position (Fin n) (Fin k → ZMod 2) (BitString r) × Fin out :=
  letI := step.slotOrder
  (G).relativeSlots step.commute step.layout outgoing pad

private theorem rankedEndpoint_ref (outgoing : Bool)
    (v : Position (Fin n) (Fin k → ZMod 2) (BitString r))
    (a : {i : Id // (G).paddedEnd pad step.layout outgoing i = v}) :
    letI := step.slotOrder
    (step.rankedEndpoint outgoing a.val).2 =
      (G).relativeRank step.commute step.layout outgoing pad v a := by
  obtain ⟨a, rfl⟩ := a
  rfl

/-- The slot ordinal within an endpoint group compares its normalized identifier. -/
theorem rankedEndpoint_lt (outgoing : Bool) (a b : Id)
    (same : (G).paddedEnd pad step.layout outgoing a = (G).paddedEnd pad step.layout outgoing b) :
    (step.rankedEndpoint outgoing a).2 < (step.rankedEndpoint outgoing b).2 ↔
      step.childSlotKey outgoing a < step.childSlotKey outgoing b := by
  let := step.slotOrder
  let v := (G).paddedEnd pad step.layout outgoing a
  let aa : {i : Id // (G).paddedEnd pad step.layout outgoing i = v} := ⟨a, rfl⟩
  let bb : {i : Id // (G).paddedEnd pad step.layout outgoing i = v} := ⟨b, same.symm⟩
  let move := (G).relativeFiber (out := out) step.commute step.layout outgoing pad v
  let reference := {i : Id // (G).paddedEnd pad step.layout outgoing i = laneZero v}
  have card : Fintype.card reference = out := by
    simpa only [reference, ← Nat.card_eq_fintype_card] using
      (G).card_paddedEnd pad step.layout outgoing out (laneZero v)
  let ref : reference ≃o Fin out := (Fintype.orderIsoFinOfCardEq reference card).symm
  have rank (i : {i : Id // (G).paddedEnd pad step.layout outgoing i = v}) :
      (step.rankedEndpoint outgoing i.val).2 = ref (move i) :=
    step.rankedEndpoint_ref outgoing v i
  rw [show a = aa.val from rfl, show b = bb.val from rfl, rank aa, rank bb, ref.lt_iff_lt]
  change ((G).compactIdentifierKey supplyNumbers step.layout out (Nat.two_pow_pos j)
      ((G).shiftSlot (-laneCoord v) a) : Fin _) <
    (G).compactIdentifierKey supplyNumbers step.layout out (Nat.two_pow_pos j)
      ((G).shiftSlot (-laneCoord v) b) ↔ _
  unfold childSlotKey slotReference
  rw [← same]

/-- The actual outgoing or incoming numbered child dart for this physical arc. -/
def slotDart (outgoing : Bool) (a : Id) : Arc (n * 2 ^ k) out r :=
  letI := step.slotOrder
  GeometryNumbering.endpoint G step.commute step.layout pad
    (packedNumbers n k) outgoing a

/-- The two directions refer to the same child arc before and after its actual route. -/
theorem slotDart_route (a : Id) : B.route (step.slotDart true a) = step.slotDart false a := by
  let := step.slotOrder
  let src := (G).relativeSlots step.commute step.layout true pad (out := out)
  let dst := (G).relativeSlots step.commute step.layout false pad (out := out)
  let z := baseCoordinates (src a)
  let b := (G).inBaseCoordinates step.commute step.layout pad z
  have arrived : b = baseCoordinates (dst a) := by
    simp only [b, z, src, dst, inBaseCoordinates, relativeRoute, Equiv.trans_apply,
      Equiv.symm_apply_apply]
  have route : B.route (GeometryNumbering.darts (packedNumbers n k) z) =
      GeometryNumbering.darts (packedNumbers n k) b := step.outputRoute z
  exact route.trans (congrArg (GeometryNumbering.darts (packedNumbers n k)) arrived)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
