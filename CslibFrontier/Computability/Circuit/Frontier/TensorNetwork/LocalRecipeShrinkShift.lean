/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStageLeaves
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftShrinkFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeBundleShift
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftShrinkSelector
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkExteriorPlacement
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOwnerPieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftPrivatePieces

/-!
# The stage data of a shrinking stage under lane translation

Translating the remaining lane of a position `v` by `t` gives the position `shiftNum t v`, whose
old tensors, private words, local maps and records correspond to those of `v`
(`ShrinkVertexStep.fiberShift`, `ShrinkVertexStep.privShift`, `ShrinkVertexStep.localMapShift`,
`ShrinkVertexStep.recordsShift`). The orders fixing the layout of a stage at `v`
(`ShrinkVertexStep.ShrinkOrders`) therefore transport to orders at `shiftNum t v`.

Two selected grid terms in the relative bundle order, one read at `v` and one at its translate,
have the same stage data (`ShrinkVertexStep.shrinkStageData`) in transported orders when the input
widths agree on the translated demand darts of the local maps of `v` and the numerical payloads
agree at the translated motifs. So the recipe `ShrinkVertexStep.shrinkRecipe` agrees as well,
by `ShrinkVertexStep.shrinkStageData_recipe`, and the leaf bundles (`ShrinkVertexStep.leafBundle`)
at the two positions shift-match (`Recipe.Bundle.ShiftMatch`) along the correspondences of the
records and of the old tensors.

## Main definitions

* `ShrinkVertexStep.ShrinkOrders.shift`: the orders at `v`, transported to `shiftNum t v`.

## Main results

* `ShrinkVertexStep.shrinkStageData_shift`: translated selections whose local reads agree have
  equal stage data in transported orders.
* `ShrinkVertexStep.leafBundle_shiftMatch`: their leaf bundles shift-match.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Recipe SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)

/-! ### Orders at a position and at its translate -/

namespace ShrinkOrders

variable {v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r}

/-- The orders at a position, transported to its translate: each object at the translate is
numbered as its counterpart at the position. -/
@[expose] def shift (O : step.ShrinkOrders v) : step.ShrinkOrders (shiftNum t v) where
  count := O.count
  order := (step.recordsShift t v).symm.trans O.order
  ownerCount := O.ownerCount
  owners := (step.fiberShift t v).symm.trans O.owners
  privCount := O.privCount
  privOrder := (step.privShift t v).symm.trans O.privOrder
  mapCount := O.mapCount
  mapOrder := (step.localMapShift t v).symm.trans O.mapOrder
  incCount := O.incCount
  inc := O.inc

variable {step t} (O : step.ShrinkOrders v)

/-- The transported record order numbers a translated record as the original. -/
@[simp] theorem shift_order (k : step.Records v) :
    (O.shift step t).order (step.recordsShift t v k) = O.order k :=
  congrArg O.order ((step.recordsShift t v).symm_apply_apply k)

/-- The transported owner order numbers a translated old tensor as the original. -/
@[simp] theorem shift_owners (u : {u // step.place u = v}) :
    (O.shift step t).owners (step.fiberShift t v u) = O.owners u :=
  congrArg O.owners ((step.fiberShift t v).symm_apply_apply u)

end ShrinkOrders

/-! ### The stage data at a position and at its translate -/

variable {K : Type} [CommSemiring K] {N N' : A.Network K}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {S : ShrinkGrid K} (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (grid' : S.SelectedGridTerm (step.inputNetwork N') term')
  (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)
  {count : ℕ} (order : step.Records v ≃ Fin count)
  {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)

local notation "here" => step.outputNumbering.nodes.symm v
local notation "rel" => relativeBundleOrder step.geometry

open Cslib.ForMathlib.Fin

private theorem received_of_local_widths
    (width : ∀ m : step.geometry.LocalMap step.layout here,
      term'.width (step.geometry.shiftMotif t m.motif) = term.width m.motif) :
    levelRecWidth B (shiftNum t v) (step.outputNumbering.network term'.network).width =
      levelRecWidth B v (step.outputNumbering.network term.network).width := by
  apply levelRecWidth_shiftNum
  intro s
  let num := step.outputNumbering (out := out)
  let a := num.edges.symm (B.halfArc v s)
  have incident : step.geometry.paddedEnd (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))
        step.layout true a = here ∨
      step.geometry.paddedEnd (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))
        step.layout false a = here := by
    cases s with
    | inl i =>
      left
      apply num.nodes.eq_symm_apply.mpr
      unfold a
      rw [← num.source_eq, Equiv.apply_symm_apply, Level.site_halfArc_inl]
    | inr i =>
      right
      apply num.nodes.eq_symm_apply.mpr
      unfold a
      rw [← num.target_eq, Equiv.apply_symm_apply, Function.comp_apply,
        Level.site_route_halfArc_inr]
  change step.geometry.paddedWidth term'.width (num.edges.symm (shiftNum t (B.halfArc v s))) =
    step.geometry.paddedWidth term.width a
  rw [show num.edges.symm (shiftNum t (B.halfArc v s)) = step.geometry.shiftSlot t a from
    num.edges.injective (by unfold a num; rw [Equiv.apply_symm_apply, outputEdges_shiftSlot,
      Equiv.apply_symm_apply])]
  clear_value a
  rcases a with ⟨e, mo, i⟩ | ⟨p, i⟩
  · obtain ⟨p, hp⟩ : ∃ p, step.geometry.roleSite step.layout mo
        (SixPartyLayout.site step.layout p) = here :=
      incident.elim (fun h => ⟨supplySrc e, h⟩) (fun h => ⟨supplyTgt e, h⟩)
    let m : step.geometry.LocalMap step.layout here := ⟨⟨(mo, _), hp⟩, p, rfl⟩
    change balancedBlockSize (term'.width (step.geometry.shiftMotif t m.motif) e) _ i =
      balancedBlockSize (term.width m.motif e) _ i
    rw [width m]
  · rfl

/-- **Translated selections have equal stage data.** A selected grid term at `v` and one at
`shiftNum t v`, both in the relative bundle order, have the same stage data in the orders at `v`
and their transports, with each parameter numbered by `number` of its scalar, when the input
widths at the translate agree with those at `v` on the translated demand darts of the local maps
of `v`, and the numerical payloads at the translated motifs agree with those at `v`. -/
theorem shrinkStageData_shift {mc : ℕ}
    (maps : step.geometry.LocalMap step.layout here ≃ Fin mc)
    {c : Party → ℕ} (inc : ∀ p, Fin (c p) ≃ Incident p) (number : K → ℕ)
    (ho : term.order = rel) (ho' : term'.order = rel)
    (demand : ∀ m : step.geometry.LocalMap step.layout here, ∀ e,
      (rel).DemandDart m.motif e →
        (step.inputNetwork N').width (shiftDart t e) = (step.inputNetwork N).width e)
    (payload : ∀ m : step.geometry.LocalMap step.layout here, ∀ e,
      ((grid'.choice (step.localMapShift t v m).motif).val e).val =
        ((grid.choice m.motif).val e).val) :
    step.shrinkStageData N' term' (shiftNum t v) ((step.fiberShift t v).symm.trans owners)
        ((step.privShift t v).symm.trans privOrder) ((step.recordsShift t v).symm.trans order)
        S grid' ((step.localMapShift t v).symm.trans maps) inc
        (fun m => number ∘ S.scalar (grid'.direction m.motif)) =
      step.shrinkStageData N term v owners privOrder order S grid maps inc
        (fun m => number ∘ S.scalar (grid.direction m.motif)) := by
  have slot (u : {u // step.geometry.relocate step.layout u = here}) :
      step.geometry.slotWidth (step.inputNetwork N').width (shiftOld t u.val) =
        step.geometry.slotWidth (step.inputNetwork N).width u.val := by
    funext s
    cases s with
    | inl i =>
      obtain ⟨m, hm⟩ := (rel).exists_localMap_demandDart step.layout here (incidentDart u.val i)
        (.inl u.property)
      change (step.inputNetwork N').width (incidentDart (shiftOld t u.val) i) = _
      rw [incidentDart_laneShift]
      exact demand m _ hm
    | inr i =>
      obtain ⟨m, hm⟩ := (rel).exists_localMap_demandDart step.layout here
        (step.geometry.move.symm (incidentDart u.val i))
        (.inr (by rw [Equiv.apply_symm_apply]; exact u.property))
      change (step.inputNetwork N').width
        (step.geometry.move.symm (incidentDart (shiftOld t u.val) i)) = _
      rw [incidentDart_laneShift, move_symm_laneShift _ step.commute]
      exact demand m _ hm
  have dem (m : step.geometry.LocalMap step.layout here) :
      term'.order.demandAt (step.inputNetwork N').width (step.localMapShift t v m).motif =
        term.order.demandAt (step.inputNetwork N).width m.motif := by
    rw [ho', ho, localMapShift_motif, demandAt_laneShift _ step.commute t m.motif (demand m)]
  have width (m : step.geometry.LocalMap step.layout here) :
      term'.width (step.geometry.shiftMotif t m.motif) = term.width m.motif := by
    rw [← localMapShift_motif]
    exact ShrinkGrid.SelectedGridTerm.width_eq_of_demand S grid grid' (dem m) (payload m)
  have received := step.received_of_local_widths t v width
  have widths (a : step.geometry.LocalSite step.layout here) (e : Private step.layout a.val.2) :
      term'.width (step.geometry.shiftMotif t a.val.1) e.val = term.width a.val.1 e.val := by
    exact congrFun (width ⟨a, supplySrc e.val, e.property.2⟩) e.val
  unfold shrinkStageData
  rw [step.fiberWidth_shift t v owners slot, step.privateWidth_shift t v privOrder widths,
    step.shrinkFields_shift grid grid' t v order owners privOrder ho ho' received
      slot widths demand]
  congr 1
  · exact congrArg List.ofFn (funext fun i =>
      step.shrinkMap_shift N term v S grid (fun key => order key) (maps.symm i)
        (inc (maps.symm i).party) t N' term' grid' number (dem _) (payload _))
  · exact congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun k =>
      step.halfPiece_shift t v owners slot (owners.symm i) (Equiv.symm finSumFinEquiv k)))

variable {k : ℕ} {scalar : Fin k → K} in
/-- **The leaf bundles of translated selections shift-match.** Under the hypotheses of
`ShrinkVertexStep.shrinkStageData_shift`, the leaf bundle at `v` in orders `O` and the leaf bundle
at `shiftNum t v` in the transported orders have equal data and number corresponding records and
old tensors alike, for any banks over one scalar list with a left inverse `label`. -/
theorem leafBundle_shiftMatch (O : step.ShrinkOrders v) (label : K → ℕ)
    (hlabel : ∀ i, label (scalar i) = i.val) (ho : term.order = rel) (ho' : term'.order = rel)
    (demand : ∀ m : step.geometry.LocalMap step.layout here, ∀ e,
      (rel).DemandDart m.motif e →
        (step.inputNetwork N').width (shiftDart t e) = (step.inputNetwork N).width e)
    (payload : ∀ m : step.geometry.LocalMap step.layout here, ∀ e,
      ((grid'.choice (step.localMapShift t v m).motif).val e).val =
        ((grid.choice m.motif).val e).val)
    (bank : (step.preparedTerm N term S grid).ScalarBank v scalar)
    (bank' : (step.preparedTerm N' term' S grid').ScalarBank (shiftNum t v) scalar) :
    Bundle.ShiftMatch (step.leafBundle N term v grid O bank)
      (step.leafBundle N' term' (shiftNum t v) grid' (O.shift step t) bank')
      (step.recordsShift t v) (step.fiberShift t v) := by
  refine ⟨?_, fun a => congrArg Fin.val (O.shift_order a),
    fun u => congrArg Fin.val (O.shift_owners u)⟩
  have hn : (fun m a => (bank.number m a).val) =
      fun m : step.geometry.LocalMap step.layout here =>
        label ∘ S.scalar (grid.direction m.motif) :=
    funext fun m => funext fun a => bank.number_val_of_index label hlabel m a
  have hn' : (fun m a => (bank'.number m a).val) =
      fun m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm (shiftNum t v)) =>
        label ∘ S.scalar (grid'.direction m.motif) :=
    funext fun m => funext fun a => bank'.number_val_of_index label hlabel m a
  exact congrArg LocalData.shrink ((congrArg (step.shrinkStageData N' term' _ _ _ _ S grid' _
    O.inc) hn').trans ((step.shrinkStageData_shift t grid grid' v O.order O.owners O.privOrder
      O.mapOrder O.inc label ho ho' demand payload).trans
    (congrArg (step.shrinkStageData N term v _ _ _ S grid _ O.inc) hn).symm))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
