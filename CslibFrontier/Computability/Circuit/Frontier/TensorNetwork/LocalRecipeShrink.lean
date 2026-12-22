/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkFields
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# The recipe of one shrinking stage

The recipe of the stage data `ShrinkVertexStep.shrinkData` represents the selected shrinking
summand `ShrinkVertexStep.preparedTerm` at its position: its hidden choices are the words of
`ShrinkVertexStep.hiddenWord`, its fields read the prepared words, each of its selector maps
decodes the parameters of its local map, and its old outputs read the received bits of the old
tensors of the fiber.

The received bits of a position are its departures, then its arrivals (`BinaryLane.levelRec`),
both at this stage and at the old tensors.

## Main results

* `ShrinkVertexStep.encodes_mapSpec`: each selector map decodes its local map.
* `ShrinkVertexStep.shrinkRepresents`: the recipe represents the selected shrinking summand.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Recipe Geometry SixPartyLayout NativeMotifInput

section Lists

theorem readAll_take_drop (env : Env) (l : List Src) (a b : ℕ) :
    Src.readAll env ((l.drop a).take b) = ((Src.readAll env l).drop a).take b := by
  simp [Src.readAll, List.map_take, List.map_drop]

end Lists

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)
  {k : ℕ} {scalar : Fin k → K} (bank : (step.preparedTerm N term S grid).ScalarBank v scalar)
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

local notation "eval" => step.preparedTerm N term S grid
local notation "fields" => step.shrinkFields N term S grid v O

/-- The scalar table of a selector map numbers every key of its local map. -/
theorem table_mapSpec (sel : Fin (S.shape (grid.direction m.motif)).count)
    (src : SourceFields ((S.shape (grid.direction m.motif)).width sel) m.party)
    (o : BitString (targetWidth (fun e => S.power * (grid.direction m.motif e).val) m.party)) :
    ((step.mapSpec N term S grid v O bank m).table.getD sel []).getD
      (BitString.lsbValue ((List.ofFn fun i => List.ofFn (src (O.inc m.party i))).flatten ++
        List.ofFn o)) 0 = (bank.number m ⟨sel, m.party, src, o⟩).val := by
  let P := fun e : Incident m.party =>
    BitString ((S.shape (grid.direction m.motif)).width sel e.val)
  let W := fun i => (S.shape (grid.direction m.motif)).width sel (O.inc m.party i)
  let key : BitString (step.keyWidth N term S grid v O m sel) :=
    Fin.appendEquiv _ _ ((sliceFields W).symm ((Equiv.piCongrLeft P (O.inc m.party)).symm src), o)
  have hkey : List.ofFn key =
      (List.ofFn fun i => List.ofFn (src (O.inc m.party i))).flatten ++ List.ofFn o := by
    change List.ofFn (Fin.append ((sliceFields W).symm
      ((Equiv.piCongrLeft P (O.inc m.party)).symm src)) o) = _
    rw [List.ofFn_fin_append, ofFn_sliceFields_symm]
    simp only [Equiv.piCongrLeft_symm_apply]
  have decode : step.decodeKey N term S grid v O m sel (BitString.equivFin _ key) =
      ⟨sel, m.party, src, o⟩ := by
    unfold decodeKey
    rw [Equiv.symm_apply_apply]
    simp only [key, W, P, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [← hkey, BitString.lsbValue_ofFn, mapSpec]
  simp only [List.getD_ofFn]
  rw [decode]

/-- Each selector map decodes the parameters of its local map. -/
theorem encodes_mapSpec (z : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    ((step.mapSpec N term S grid v O bank m).toSelectorMap fields).Encodes
      ((eval).selectParameters v z bits m) (fun a => (bank.number m a).val)
      (step.shrinkEnv N term v O z bits) := by
  refine SelectorMap.encodes_partyEntryLabels S
    (term.order.demandAt (WidthNetwork.width (step.inputNetwork N)) m.motif)
    (grid.direction m.motif) (grid.choice m.motif).val m.party
    (step.demandWord v N term (ContractionReads.actual _ _) z.1 m)
    (cast (congrArg (fun w => SourceFields w m.party) (grid.width_eq m.motif))
      (step.preparedMapSupply N term v z bits m))
    _ _ (fun a => (bank.number m a).val) (O.inc m.party) rfl rfl rfl ?_ rfl ?_ ?_ ?_ ?_
  · simp only [SelectorMap.supplyBits, MapSpec.toSelectorMap, mapSpec, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [shrinkFields_getD, read_supplyRecord,
      ofFn_snd_of_eq (step.sourceWord_of_prepare N term S grid v z bits
        (step.prepareWord_mapSupply N term v S grid z bits m (O.inc m.party i)))]
    rfl
  · intro i sel
    simp only [MapSpec.toSelectorMap, mapSpec, List.getD_ofFn]
  · intro c
    simp only [MapSpec.toSelectorMap, mapSpec, List.mem_map]
    constructor
    · rintro ⟨e, -, rfl⟩
      exact ⟨e, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨e, by cases e <;> simp [allSupplies], rfl⟩
  · intro i
    simp only [MapSpec.toSelectorMap, mapSpec]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      Option.map_some, Option.getD_some, readAll_take_drop, shrinkFields_getD,
      read_demandRecord, ofFn_snd_of_eq (step.sourceWord_of_prepare N term S grid v z bits
        (step.prepareWord_demand N term v S grid z bits m))]
    dsimp only
    have lengths {a b c : ℕ} (x : BitString a) :
        List.ofFn (BitString.zeroExtend (d' := b * c) x) =
          List.ofFn (BitString.zeroExtend (d' := ∑ _ : Fin b, c) x) := by
      exact congrArg (fun n => List.ofFn (BitString.zeroExtend (d' := n) x)) (by simp)
    rw [lengths]
    exact drop_take_ofFn_const _ i
  · intro sel src o
    exact step.table_mapSpec N term S grid v O bank m sel src o

omit m

/-- The recipe of the stage data represents the selected shrinking summand at its position. -/
noncomputable def shrinkRepresents :
    Represents (step.shrinkData N term S grid v O bank).recipe (eval) v bank
      (fun bits => levelRec B v bits) (fun u bits => levelRec A u.val bits)
      (O.order.trans (finCongr (by simp [shrinkData, shrinkFields])))
      (O.owners.trans (finCongr (by simp [shrinkData]))) :=
  Represents.ofMaps _ _ v bank (O.mapOrder.trans (finCongr (by simp [shrinkData])))
    (step.hiddenWord N term v O.owners O.privOrder)
    (fun z bits key => by
      refine (step.read_recordPieces N term S grid v O z bits key).symm.trans ?_
      congr 1
      simp only [Fin.getElem_fin, StageData.recipe, shrinkData, shrinkFields, List.getElem_map,
        List.getElem_ofFn]
      congr 2
      exact O.order.eq_symm_apply.mpr (Fin.ext rfl))
    (fun z bits u => by
      refine (step.read_oldOut N term S grid v O z bits u).trans ?_
      congr 1
      simp only [Fin.getElem_fin, StageData.recipe, shrinkData, List.getElem_map,
        List.getElem_ofFn]
      congr 2
      funext i
      congr 1
      exact O.owners.eq_symm_apply.mpr (Fin.ext rfl))
    (fun z bits m => by
      convert step.encodes_mapSpec N term S grid v O bank m z bits using 2
      · simp only [Fin.getElem_fin, StageData.recipe, shrinkData, List.getElem_map,
          List.getElem_ofFn]
        congr 2
        exact O.mapOrder.symm_apply_eq.mpr (Fin.ext rfl)
      · rfl)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
