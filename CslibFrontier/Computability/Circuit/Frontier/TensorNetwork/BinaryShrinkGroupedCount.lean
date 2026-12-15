/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGroupedRanks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeEndpointRows

/-!
# Count smaller keys in the actual fixed-degree endpoint groups

The endpoint gather preserves scratch order within each group. The local rank
of any entry is the number of smaller normalized keys in that group, even
before rearranging the gathered tape.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout
open PlacementTable PlacementTable.NativeEndpointRows

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "V" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "Id" => Geometry.PaddedSlot (ShrinkVertexStep.geometry step)
  (ShrinkVertexStep.layout step) out

/-- The native endpoint gather's physical row order, before ordering inside each group. -/
def groupedSlots (outgoing : Bool) : Fin V × Fin out ≃ Id :=
  (Equiv.sigmaEquivProd _ _).symm.trans
    ((Equiv.sigmaCongrRight (sourceAt (key step outgoing) (regular step outgoing))).trans
      ((Equiv.sigmaFiberEquiv (key step outgoing)).trans step.slotRow))

private theorem groupedSlots_apply (outgoing : Bool) (pos : Fin V) (i : Fin out) :
    step.groupedSlots outgoing (pos, i) =
      step.slotRow (sourceAt (key step outgoing) (regular step outgoing) pos i).val := by
  simp only [groupedSlots, Equiv.trans_apply, Equiv.sigmaEquivProd_symm_apply,
    Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]

/-- The position index of a gathered row is its actual endpoint. -/
theorem groupedSlots_group (outgoing : Bool) (pos : Fin V) (i : Fin out) :
    step.slotGroup outgoing (step.groupedSlots outgoing (pos, i)) = pos := by
  rw [step.groupedSlots_apply]
  exact (sourceAt (key step outgoing) (regular step outgoing) pos i).property

/-- The row payload of the endpoint gather is the actual scratch ordinal. -/
theorem groupedSlots_scratch (outgoing : Bool) (pos : Fin V) (i : Fin out) :
    step.slotRow.symm (step.groupedSlots outgoing (pos, i)) =
      (sourceAt (key step outgoing) (regular step outgoing) pos i).val := by
  rw [step.groupedSlots_apply, Equiv.symm_apply_apply]

/-- The actual endpoint ranks run through every local slot in a gathered group. -/
def groupedLocalRank (outgoing : Bool) (pos : Fin V) : Fin out ≃ Fin out :=
  let group := step.groupedSlots outgoing
  let p := step.slotPositionNumber.symm pos
  let fiber := {a : Id // step.slotGroup outgoing a = pos}
  let gathered : Fin out ≃ fiber :=
    { toFun := fun i => ⟨group (pos, i), step.groupedSlots_group outgoing pos i⟩
      invFun := fun a => (group.symm a.val).2
      left_inv := fun i => congrArg Prod.snd (group.symm_apply_apply (pos, i))
      right_inv := by
        intro a
        apply Subtype.ext
        have eq := step.groupedSlots_group outgoing (group.symm a.val).1 (group.symm a.val).2
        change step.slotGroup outgoing (group (group.symm a.val)) = _ at eq
        rw [group.apply_symm_apply, a.property] at eq
        change group (pos, (group.symm a.val).2) = a.val
        rw [show (pos, (group.symm a.val).2) = group.symm a.val from Prod.ext eq rfl]
        exact group.apply_symm_apply _ }
  let endpoint := step.rankedEndpoint outgoing
  let ranked : fiber ≃ Fin out :=
    { toFun := fun a => (endpoint a.val).2
      invFun := fun i => ⟨endpoint.symm (p, i), by
        change step.slotPositionNumber (endpoint (endpoint.symm (p, i))).1 = pos
        rw [endpoint.apply_symm_apply]
        exact step.slotPositionNumber.apply_symm_apply pos⟩
      left_inv := by
        intro a
        apply Subtype.ext
        have eq : (endpoint a.val).1 = p :=
          step.slotPositionNumber.injective (a.property.trans
            (step.slotPositionNumber.apply_symm_apply pos).symm)
        change endpoint.symm (p, (endpoint a.val).2) = a.val
        rw [show (p, (endpoint a.val).2) = endpoint a.val from Prod.ext eq.symm rfl]
        exact endpoint.symm_apply_apply _
      right_inv := fun i => congrArg Prod.snd (endpoint.apply_symm_apply (p, i)) }
  gathered.trans ranked

/-- Counting keys below one gathered row gives that row's exact numbered local slot. -/
theorem groupedSlots_rank (outgoing : Bool) (pos : Fin V) (i : Fin out) :
    let group := step.groupedSlots outgoing
    let a := group (pos, i)
    let ((_, port), _) := step.slotDart outgoing a
    (∑ h : Fin out, if step.childSlotKey outgoing (group (pos, h)) <
      step.childSlotKey outgoing a then 1 else 0) =
      port.val := by
  intro group a
  let rank := step.groupedLocalRank outgoing pos
  have cmp (h : Fin out) : step.childSlotKey outgoing (group (pos, h)) <
        step.childSlotKey outgoing a ↔ rank h < rank i := by
    apply (step.rankedEndpoint_lt outgoing _ _ ?_).symm
    apply step.slotPositionNumber.injective
    exact (step.groupedSlots_group outgoing pos h).trans
      (step.groupedSlots_group outgoing pos i).symm
  change _ = (rank i).val
  simp only [cmp]
  rw [Equiv.sum_comp rank (fun b : Fin out => if b < rank i then 1 else 0)]
  rw [Finset.sum_boole]
  rw [Nat.cast_id]
  have setEq : (Finset.univ.filter fun h => h < rank i) = Finset.Iio (rank i) := by
    ext h
    simp
  rw [setEq]
  exact Fin.card_Iio _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
