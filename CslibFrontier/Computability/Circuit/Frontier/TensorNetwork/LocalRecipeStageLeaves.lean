/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrink
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeBundleMatch

/-!
# Stage data and bundles of the shrinking and refresh leaves

The recipes `ShrinkVertexStep.shrinkRecipe` and `RefreshNumbering.refreshRecipe` of one stage at
one position are local recipes. Local data (`Recipe.LocalData`) stores a stage as the unresolved
data `Recipe.StageData` or `Recipe.CopyStageData`, whose recipe resolves every field reference.
This file gives the stage data of both stages and shows that their recipes are the recipes of
the stage, so the representation proofs `ShrinkVertexStep.shrinkRepresents` and
`RefreshNumbering.refreshRepresents` give a bundle (`Recipe.Bundle`) at every position.

The layout of a stage depends on orders of its records, owners, private words, maps, incident
supplies, tie ends and directions. `ShrinkVertexStep.ShrinkOrders` and
`RefreshNumbering.RefreshOrders` collect them, so that a family of orders at every position can
be chosen once for a whole construction.

## Main definitions

* `ShrinkVertexStep.ShrinkOrders`, `RefreshNumbering.RefreshOrders`: the orders fixing the layout
  of a stage at one position.
* `ShrinkVertexStep.shrinkStageData`: the stage data of a shrinking stage.
* `RefreshNumbering.refreshCopyMap`, `RefreshNumbering.refreshStageData`: the port map and the
  stage data of a refresh stage.
* `ShrinkVertexStep.leafBundle`, `RefreshNumbering.leafBundle`: the bundles of the two stages.
* `RefreshNumbering.ownerOrder`: the order of the single owner of a restored position.

## Main results

* `ShrinkVertexStep.shrinkStageData_recipe`, `RefreshNumbering.refreshStageData_recipe`: the
  recipes of the stage data are `shrinkRecipe` and `refreshRecipe`.
* `RefreshNumbering.table_refreshCopyMap`: when the parameters at the port are numbered
  through their scalars, the table of the port map is the catalog
  `RotationMap.RefreshTable.portCatalog` of the template table.
* `ShrinkVertexStep.leafBundle_match`, `RefreshNumbering.leafBundle_match`: two bundles of one
  stage at one position, in the same orders, match.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout PortRefresh RotationMap

namespace ShrinkVertexStep

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B)

/-- The orders fixing the layout of the recipe of a shrinking stage at one position. -/
structure ShrinkOrders (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) where
  /-- The number of immediate records. -/
  count : ℕ
  /-- The address order of the immediate records. -/
  order : step.Records v ≃ Fin count
  /-- The number of old tensors in the fiber. -/
  ownerCount : ℕ
  /-- The order of the old tensors in the fiber. -/
  owners : {u // step.place u = v} ≃ Fin ownerCount
  /-- The number of private supply words. -/
  privCount : ℕ
  /-- The order of the private supply words in the hidden word. -/
  privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin privCount
  /-- The number of local maps. -/
  mapCount : ℕ
  /-- The order of the local maps. -/
  mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃
    Fin mapCount
  /-- The number of incident supplies of each party. -/
  incCount : Party → ℕ
  /-- The order of the incident supplies of each party. -/
  inc : ∀ p, Fin (incCount p) ≃ Incident p

variable (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) [CommSemiring K]

section StageData

variable {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)
  {count : ℕ} (order : step.Records v ≃ Fin count)
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term) {mc : ℕ}
  (mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃ Fin mc)
  {c : Party → ℕ} (inc : ∀ p, Fin (c p) ≃ Incident p)
  (number : ∀ m, ((step.preparedTerm N term S grid).mapParameters v m).Parameter → ℕ)

/-- The stage data of a shrinking stage at a position: the prepared fields in address order,
the party map of every local map in map order, and the old half-wires of every owner. -/
def shrinkStageData : StageData where
  hidden := step.fiberWidth N v owners + step.privateWidth N term v privOrder
  fields := step.shrinkFields N term v owners privOrder order S grid
  maps := List.ofFn fun i => step.shrinkMap N term v S grid (fun key => order key)
    (mapOrder.symm i) (inc (mapOrder.symm i).party) (number (mapOrder.symm i))
  oldOut := List.ofFn fun o => List.ofFn fun i =>
    step.halfPiece N v owners (owners.symm o) (finSumFinEquiv.symm i)

/-- The recipe of the stage data of a shrinking stage is `shrinkRecipe`. -/
theorem shrinkStageData_recipe :
    (step.shrinkStageData N term v owners privOrder order S grid mapOrder inc number).recipe =
      step.shrinkRecipe N term v owners privOrder order S grid mapOrder inc number := by
  simp only [StageData.recipe, shrinkStageData, shrinkRecipe, List.map_ofFn]
  rfl

end StageData

variable {S : ShrinkGrid K} (grid : S.SelectedGridTerm (step.inputNetwork N) term) {k : ℕ}
  {scalar : Fin k → K}

/-- The bundle of a shrinking stage at a position: its stage data in the orders `O`, with the
scalar numbers of the bank. -/
noncomputable def leafBundle (O : step.ShrinkOrders v)
    (bank : (step.preparedTerm N term S grid).ScalarBank v scalar) :
    Bundle (step.preparedTerm N term S grid) v bank (fun bits => levelRec B v bits)
      (fun u bits => levelRec A u.val bits) where
  data := .shrink (step.shrinkStageData N term v O.owners O.privOrder O.order S grid O.mapOrder
    O.inc fun m a => (bank.number m a).val)
  order := O.order.trans (finCongr (by simp [LocalData.recipe, StageData.recipe, shrinkStageData,
    shrinkFields]))
  owners := O.owners.trans (finCongr (by simp [LocalData.recipe, StageData.recipe,
    shrinkStageData]))
  rep := by
    refine (step.shrinkRepresents N term v O.owners O.privOrder O.order S grid O.mapOrder O.inc
      bank).congr ?_ (fun _ => rfl) (fun _ => rfl)
    exact (step.shrinkStageData_recipe ..).symm

/-- The bundle numbers the records as `O.order` does. -/
private theorem leafBundle_order (O : step.ShrinkOrders v)
    (bank : (step.preparedTerm N term S grid).ScalarBank v scalar) (a : step.Records v) :
    ((step.leafBundle N term v grid O bank).order a : ℕ) = O.order a :=
  rfl

/-- The bundle numbers the owners as `O.owners` does. -/
private theorem leafBundle_owners (O : step.ShrinkOrders v)
    (bank : (step.preparedTerm N term S grid).ScalarBank v scalar) (u : {u // step.place u = v}) :
    ((step.leafBundle N term v grid O bank).owners u : ℕ) = O.owners u :=
  rfl

variable {N term} in
/-- Two bundles of one shrinking stage at a position, in the same orders, match. -/
theorem leafBundle_match {N' : A.Network K}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    {S' : ShrinkGrid K} (grid' : S'.SelectedGridTerm (step.inputNetwork N') term')
    (O : step.ShrinkOrders v) (bank : (step.preparedTerm N term S grid).ScalarBank v scalar)
    (bank' : (step.preparedTerm N' term' S' grid').ScalarBank v scalar) :
    Bundle.Match (step.leafBundle N term v grid O bank)
      (step.leafBundle N' term' v grid' O bank') :=
  ⟨show LocalData.skel (.shrink _) = LocalData.skel (.shrink _) from rfl,
    fun a => (step.leafBundle_order N term v grid O bank a).trans
      (step.leafBundle_order N' term' v grid' O bank' a).symm,
    fun u => (step.leafBundle_owners N term v grid O bank u).trans
      (step.leafBundle_owners N' term' v grid' O bank' u).symm⟩

end ShrinkVertexStep

namespace RefreshNumbering

/-- The orders fixing the layout of the recipe of a refresh stage at one restored position. -/
structure RefreshOrders {D : Type} {n p r : ℕ} (ports : RotationMap (Fin (2 ^ p)) D) (pad : ℕ)
    (v : Fin (n * 2 ^ p) × BitString r) where
  /-- The number of immediate records. -/
  count : ℕ
  /-- The address order of the immediate records. -/
  order : Records (ports := ports) (pad := pad) v ≃ Fin count
  /-- The number of incident expander arcs. -/
  incCount : ℕ
  /-- The order of the incident expander arcs. -/
  inc : Fin incCount ≃ ports.PortArcs (finProdFinEquiv.symm v.1).2
  /-- The number of tie ends. -/
  tieCount : ℕ
  /-- The order of the tie ends, the demand of the port map. -/
  ties : Fin tieCount ≃ RefreshTable.TieEnd (finProdFinEquiv.symm v.1).2
  /-- The number of expander directions. -/
  dirCount : ℕ
  /-- The order of the expander directions. -/
  dirs : D ≃ Fin dirCount

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)

/-- The original tensor is the only owner of a restored position. -/
def ownerOrder : {u // vertices n p r u = v} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := original v
  left_inv u := Subtype.ext ((vertices n p r).injective
    ((original v).property.trans u.property.symm))
  right_inv _ := Subsingleton.elim _ _

variable (term : (plan L N).PortTerm (G := ports) (K := K))

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "T" => BundlePlan.PortTerm.template term (Prod.fst (here))

section StageData

variable {count : ℕ} (order : Records (ports := ports) (pad := pad) v ≃ Fin count)
  {m tc b : ℕ} (inc : Fin m ≃ ports.PortArcs (finProdFinEquiv.symm v.1).2)
  (ties : Fin tc ≃ RefreshTable.TieEnd (finProdFinEquiv.symm v.1).2) (dirs : D ≃ Fin b)
  (number : (BundlePlan.PortTerm.template term
    (Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v).1).table.PortParameter → ℕ)

/-- The grouped port map of a refresh stage, with the incident arcs given by their addresses
and the output chunk of every copy given by its pieces. All other entries are those of
`SelectorMap.tabulatedPort`. -/
def refreshCopyMap : CopyMapSpec :=
  -- The supply sources and demand chunks of `tabulatedPort` are left empty: the entries read from
  -- `port` do not depend on them, and this map gives its supply and demand as field addresses.
  let port := SelectorMap.tabulatedPort (T) (here).2 number inc ties dirs [] []
  { copies := port.copies
    headerBits := port.headerBits
    selectors := port.selectors
    anchor := port.anchor
    supply := List.ofFn fun i => order (.arc (inc i))
    widths := port.widths
    checks := port.checks
    demand := List.ofFn fun i : Fin (T).copies =>
      demandPieces L N ports hn nl slots v term order ties i
    table := port.table }

/-- **The table is a catalog.** If `number` numbers each parameter at the port by `label` of its
scalar, the table of the port map is the catalog of the template table at the port. -/
theorem table_refreshCopyMap (label : K → ℕ)
    (hnumber : ∀ x : (T).table.PortParameter, x.port = (finProdFinEquiv.symm v.1).2 →
      number x = label ((T).parameters.scalar x)) :
    (refreshCopyMap L N ports hn nl slots v term order inc ties dirs number).table =
      (T).table.portCatalog inc ties label :=
  congrArg List.ofFn (funext fun _ => congrArg List.ofFn (funext fun _ =>
    hnumber _ (RefreshTable.port_decodePortKey ..)))

/-- The stage data of a refresh stage at a restored position: the prepared fields in address
order, the grouped port map, and the whole hidden word for the original tensor. -/
def refreshStageData : CopyStageData where
  hidden := hiddenWidth L N ports hn nl slots v
  pieces := refreshFields L N ports hn nl slots v term order
  maps := [refreshCopyMap L N ports hn nl slots v term order inc ties dirs number]
  oldOut := [[.hid 0 (hiddenWidth L N ports hn nl slots v)]]

/-- The recipe of the stage data of a refresh stage is `refreshRecipe`. -/
theorem refreshStageData_recipe :
    (refreshStageData L N ports hn nl slots v term order inc ties dirs number).recipe =
      refreshRecipe L N ports hn nl slots v term order inc ties dirs number := by
  simp only [CopyStageData.recipe, refreshStageData, refreshRecipe, List.map_cons, List.map_nil,
    refreshSelector, CopyMapSpec.toSelectorMap, refreshCopyMap, SelectorMap.tabulatedPort,
    List.map_ofFn]
  rfl

end StageData

variable [CommSemiring K] {k : ℕ} {scalar : Fin k → K}

/-- The bundle of a refresh stage at a restored position: its stage data in the orders `O`, with
the scalar numbers of the bank. -/
noncomputable def leafBundle (O : RefreshOrders ports pad v)
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar) :
    Bundle (preparedTerm (hn := hn) (nl := nl) (slots := slots) term) v bank
      (fun bits => levelRec (L.refresh ports hn nl slots) v bits)
      (fun u bits => levelRec L u.val bits) where
  data := .refresh (refreshStageData L N ports hn nl slots v term O.order O.inc O.ties O.dirs
    fun x => (bank.number () x).val)
  order := O.order.trans (finCongr (by simp [LocalData.recipe, CopyStageData.recipe,
    refreshStageData, refreshFields]))
  owners := ownerOrder v
  rep := by
    refine (refreshRepresents L N ports hn nl slots v term O.order O.inc O.ties O.dirs bank
      (ownerOrder v)).congr ?_ (fun _ => rfl) (fun _ => rfl)
    exact (refreshStageData_recipe ..).symm

/-- The bundle numbers the records as `O.order` does. -/
theorem leafBundle_order (O : RefreshOrders ports pad v)
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)
    (a : Records (ports := ports) (pad := pad) v) :
    ((leafBundle L N ports hn nl slots v term O bank).order a : ℕ) = O.order a :=
  rfl

variable {N} in
/-- Two bundles of one refresh at a restored position, in the same orders, match. -/
theorem leafBundle_match {N' : L.Network K} (term' : (plan L N').PortTerm (G := ports) (K := K))
    (O : RefreshOrders ports pad v)
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)
    (bank' : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term').ScalarBank v scalar) :
    Bundle.Match (leafBundle L N ports hn nl slots v term O bank)
      (leafBundle L N' ports hn nl slots v term' O bank') :=
  ⟨show LocalData.skel (.refresh _) = LocalData.skel (.refresh _) from rfl,
    fun a => (leafBundle_order L N ports hn nl slots v term O bank a).trans
      (leafBundle_order L N' ports hn nl slots v term' O bank' a).symm,
    fun _ => congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)⟩

end RefreshNumbering

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
