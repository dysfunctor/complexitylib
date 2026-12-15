/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySlotEnumeration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifArc

/-!
# Endpoint addresses of the three physical motif roles

The old CD arc has a source and a routed target. Its source thickness chooses which is C and
which is D, including the thin–thin case. The merged and opposite positions come from reading
C with the two possible layouts. The remote position comes from D with the selected layout.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Layout bit passed to the old position's owner query for this role. -/
def roleLayout (first : Bool) : Site → Bool
  | .opposite => !first
  | _ => first

/-- True when the role reads the routed CD target, false when it reads the original source. -/
def roleAtTarget (thick : Bool) : Site → Bool
  | .remote => !thick
  | _ => thick

/-- The two numerical arguments of the existing native placement query give the actual
role position. The original arc and its routed image are taken on the numbered graph. -/
theorem roleSite_owner (m : step.geometry.Motif) (role : Site) :
    let arc := step.motifArc m
    let old := if roleAtTarget (step.geometry.thick m.val) role then A.route arc else arc
    step.slotPositionNumber (step.geometry.roleSite step.layout m role) =
      step.layoutOwner (roleLayout step.layout role) (positionNumber _ _ (site old)) := by
  let G := step.geometry
  let num := inputNumbering A G (readShrinkLane j r) step.inputRoute
  let arc := step.motifArc m
  have src (first : Bool) : step.layoutOwner first (positionNumber _ _ (site arc)) =
      step.slotPositionNumber (G.place first m.val) := by
    rw [layoutOwner, Equiv.symm_apply_apply]
    change positionNumber _ _ (step.outputNumbering.nodes
      (G.relocate first (num.nodes (site arc)))) = _
    rw [← num.source_eq, relocate_oldPosition]
    exact congrArg (fun e => step.slotPositionNumber (G.place first e))
      (num.edges.apply_symm_apply _)
  have dst (first : Bool) : step.layoutOwner first (positionNumber _ _ (site (A.route arc))) =
      step.slotPositionNumber (G.place first (G.move m.val)) := by
    rw [layoutOwner, Equiv.symm_apply_apply]
    change positionNumber _ _ (step.outputNumbering.nodes
      (G.relocate first (num.nodes ((site ∘ A.route) arc)))) = _
    rw [← num.target_eq]
    change step.slotPositionNumber (G.relocate first (oldPosition (G.move (num.edges arc)))) = _
    rw [relocate_oldPosition]
    exact congrArg (fun e => step.slotPositionNumber (G.place first (G.move e)))
      (num.edges.apply_symm_apply _)
  cases role with
  | merged =>
    change step.slotPositionNumber ((G.endSlots step.layout (G.assignedBundle m)).1) = _
    rw [← G.place_thinEnd]
    cases h : G.thick m.val <;> simpa [roleAtTarget, roleLayout, thinEnd, G, h, arc] using
      (by first | exact (src step.layout).symm | exact (dst step.layout).symm)
  | opposite =>
    change step.slotPositionNumber ((G.endSlots (!step.layout) (G.assignedBundle m)).1) = _
    rw [← G.place_thinEnd]
    cases h : G.thick m.val <;> simpa [roleAtTarget, roleLayout, thinEnd, G, h, arc] using
      (by first | exact (src (!step.layout)).symm | exact (dst (!step.layout)).symm)
  | remote =>
    change step.slotPositionNumber (G.place step.layout (G.otherEnd m)) = _
    cases h : G.thick m.val <;> simpa [roleAtTarget, roleLayout, otherEnd, G, h, arc] using
      (by first | exact (dst step.layout).symm | exact (src step.layout).symm)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
