/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkCongr
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource

/-!
# The stage data of one shrinking stage under lane translation

The stage data `ShrinkVertexStep.shrinkData` of a selected shrinking summand at a position `v`
holds only numbers: offsets, widths, record numbers and bank-free scalar catalogs. Translating the
remaining lane of `v` by `t` gives the position `shiftNum t v`, whose fiber, local maps, private
words and records correspond to those of `v` (`ShrinkVertexStep.recordsShift` and its companions).
Two selections, one at `v` and one at `shiftNum t v`, have equal stage data when they read the
same numbers at corresponding places and their orders correspond.

`ShrinkVertexStep.ShrinkDataShift` collects these numbers.
`ShrinkVertexStep.ShrinkDataShift.of_halo` obtains them, in the relative bundle order, from input
widths that agree on the halo of `v` up to translation and payloads that agree at the motifs with
a site at `v` up to translation; the output widths of the half-wires of `v` follow
(`ShrinkVertexStep.outWide_shiftNum_of_halo`).

## Main definitions

* `ShrinkVertexStep.ShrinkOrders.shift`: the orders at `v`, transported to `shiftNum t v`.
* `ShrinkVertexStep.ShrinkOrders.Compatible`: orders at `v` and at `shiftNum t v` that agree under
  the correspondences.
* `ShrinkVertexStep.ShrinkDataShift`: the numbers read by the stage data agree under translation.

## Main results

* `ShrinkVertexStep.ShrinkOrders.Compatible.eq_shift`: compatible orders are the transported ones.
* `ShrinkVertexStep.ShrinkDataShift.of_halo`: the numbers agree, from the halo.
* `ShrinkVertexStep.ShrinkDataShift.shrinkData_eq_of_index` gives equality of the stage data
  for any common scalar list equipped with a left inverse.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

/-! ### Grid data at two motifs -/

namespace ShrinkGrid

variable {K : Type} [Field K] (S : ShrinkGrid K)
  {X T L : Type} [AddGroup T] {d : ℕ} {G : Geometry X T L d}
  {N N' : G.InputNetwork K} {first : Bool} {out : ℕ} {next : Equiv.Perm T}
  {term : G.PackedTerm N first out next} {term' : G.PackedTerm N' first out next}
  (data : S.SelectedGridTerm N term) (data' : S.SelectedGridTerm N' term') {m m' : G.Motif}

/-- The grid direction of a motif is fixed by its demand, across two motifs. -/
theorem SelectedGridTerm.direction_eq_of_demand
    (hd : term'.order.demandAt N'.width m' = term.order.demandAt N.width m) :
    data'.direction m' = data.direction m :=
  funext fun e => Fin.ext ((data'.direction_eq m' e).trans
    ((congrArg (fun old => gridDirection old S.resolution S.power e) hd).trans
      (data.direction_eq m e).symm))

/-- The selected payload of a motif is fixed by its demand and its numerical payload, across two
motifs. -/
theorem SelectedGridTerm.choice_heq_of_demand
    (hd : term'.order.demandAt N'.width m' = term.order.demandAt N.width m)
    (hv : ∀ p, ((data'.choice m').val p).val = ((data.choice m).val p).val) :
    HEq (data'.choice m') (data.choice m) :=
  admitted_heq S hd (congrArg (fun old => gridCopies old S.resolution S.power) hd)
    (congrArg (fun z => (S.shape z).bound) (data.direction_eq_of_demand S data' hd)) _ _ hv

/-- The selected supply widths of a motif are fixed by its demand and its numerical payload,
across two motifs. -/
theorem SelectedGridTerm.width_eq_of_demand
    (hd : term'.order.demandAt N'.width m' = term.order.demandAt N.width m)
    (hv : ∀ p, ((data'.choice m').val p).val = ((data.choice m).val p).val) :
    term'.width m' = term.width m :=
  (data'.width_eq m').trans ((admittedWidth_eq S hd
    (congrArg (fun old => gridCopies old S.resolution S.power) hd)
    (congrArg (fun z => (S.shape z).bound) (data.direction_eq_of_demand S data' hd)) _ _
    (data.choice_heq_of_demand S data' hd hv)).trans (data.width_eq m).symm)

end ShrinkGrid

namespace BinaryLane.ShrinkVertexStep

open Recipe Geometry NativeMotifInput

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)
  {v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r}

/-! ### Orders at a position and at its translate -/

namespace ShrinkOrders

/-- The orders at a position, transported to its translate. -/
def shift (O : step.ShrinkOrders v) : step.ShrinkOrders (shiftNum t v) where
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

/-- Orders at a position and at its translate that agree under the correspondences. -/
structure Compatible (O : step.ShrinkOrders v) (O' : step.ShrinkOrders (shiftNum t v)) : Prop where
  /-- Corresponding records have the same number. -/
  order : ∀ k, (O'.order (step.recordsShift t v k) : ℕ) = O.order k
  /-- Corresponding old tensors have the same number. -/
  owners : ∀ u, (O'.owners (step.fiberShift t v u) : ℕ) = O.owners u
  /-- Corresponding private words have the same number. -/
  priv : ∀ x, (O'.privOrder (step.privShift t v x) : ℕ) = O.privOrder x
  /-- Corresponding local maps have the same number. -/
  maps : ∀ m, (O'.mapOrder (step.localMapShift t v m) : ℕ) = O.mapOrder m
  /-- Every incident supply has the same number. -/
  inc : ∀ p e, ((O'.inc p).symm e : ℕ) = (O.inc p).symm e

variable {step t} (O : step.ShrinkOrders v)

@[simp] theorem shift_order (k : step.Records v) :
    (O.shift step t).order (step.recordsShift t v k) = O.order k :=
  congrArg O.order ((step.recordsShift t v).symm_apply_apply k)

@[simp] theorem shift_owners (u : {u // step.place u = v}) :
    (O.shift step t).owners (step.fiberShift t v u) = O.owners u :=
  congrArg O.owners ((step.fiberShift t v).symm_apply_apply u)

@[simp] theorem shift_privOrder
    (x : (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) :
    (O.shift step t).privOrder (step.privShift t v x) = O.privOrder x :=
  congrArg O.privOrder ((step.privShift t v).symm_apply_apply x)

@[simp] theorem shift_mapOrder
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    (O.shift step t).mapOrder (step.localMapShift t v m) = O.mapOrder m :=
  congrArg O.mapOrder ((step.localMapShift t v).symm_apply_apply m)

theorem shift_order_symm (i : Fin (O.shift step t).count) :
    (O.shift step t).order.symm i = step.recordsShift t v (O.order.symm i) :=
  rfl

theorem shift_owners_symm (o : Fin (O.shift step t).ownerCount) :
    (O.shift step t).owners.symm o = step.fiberShift t v (O.owners.symm o) :=
  rfl

theorem shift_mapOrder_symm (i : Fin (O.shift step t).mapCount) :
    (O.shift step t).mapOrder.symm i = step.localMapShift t v (O.mapOrder.symm i) :=
  rfl

variable (step t) in
/-- The transported orders are compatible. -/
theorem compatible_shift : O.Compatible step t (O.shift step t) where
  order k := by rw [shift_order]
  owners u := by rw [shift_owners]
  priv x := by rw [shift_privOrder]
  maps m := by rw [shift_mapOrder]
  inc _ _ := rfl

/-- **Compatible orders are the transported orders.** -/
theorem Compatible.eq_shift {O' : step.ShrinkOrders (shiftNum t v)} (h : O.Compatible step t O') :
    O' = O.shift step t := by
  obtain ⟨c', ord', oc', own', pc', priv', mc', maps', ic', inc'⟩ := O'
  obtain rfl : c' = O.count :=
    Fin.equiv_iff_eq.mp ⟨ord'.symm.trans ((step.recordsShift t v).symm.trans O.order)⟩
  obtain rfl : oc' = O.ownerCount :=
    Fin.equiv_iff_eq.mp ⟨own'.symm.trans ((step.fiberShift t v).symm.trans O.owners)⟩
  obtain rfl : pc' = O.privCount :=
    Fin.equiv_iff_eq.mp ⟨priv'.symm.trans ((step.privShift t v).symm.trans O.privOrder)⟩
  obtain rfl : mc' = O.mapCount :=
    Fin.equiv_iff_eq.mp ⟨maps'.symm.trans ((step.localMapShift t v).symm.trans O.mapOrder)⟩
  obtain rfl : ic' = O.incCount :=
    funext fun p => Fin.equiv_iff_eq.mp ⟨(inc' p).trans (O.inc p).symm⟩
  have ho (k) : ord' k = O.order ((step.recordsShift t v).symm k) := Fin.ext (by
    simpa using h.order ((step.recordsShift t v).symm k))
  have hw (u) : own' u = O.owners ((step.fiberShift t v).symm u) := Fin.ext (by
    simpa using h.owners ((step.fiberShift t v).symm u))
  have hp (x) : priv' x = O.privOrder ((step.privShift t v).symm x) := Fin.ext (by
    simpa using h.priv ((step.privShift t v).symm x))
  have hm (m) : maps' m = O.mapOrder ((step.localMapShift t v).symm m) := Fin.ext (by
    simpa using h.maps ((step.localMapShift t v).symm m))
  have hi (p) : inc' p = O.inc p :=
    Equiv.symm_bijective.injective (Equiv.ext fun e => Fin.ext (h.inc p e))
  simp only [shift, mk.injEq, heq_eq_eq, true_and]
  exact ⟨Equiv.ext ho, Equiv.ext hw, Equiv.ext hp, Equiv.ext hm, funext hi⟩

end ShrinkOrders

/-! ### The numbers read by the stage data, under translation -/

variable {K : Type} [Field K] (S : ShrinkGrid K) {N N' : A.Network K}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
  (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (grid' : S.SelectedGridTerm (step.inputNetwork N') term')

local notation "wide" => WidthNetwork.width (step.inputNetwork N)
local notation "wide'" => WidthNetwork.width (step.inputNetwork N')
local notation "outWide" => WidthNetwork.width (step.outputNumbering.network term.network)
local notation "outWide'" => WidthNetwork.width (step.outputNumbering.network term'.network)

variable (v) in
/-- The numbers read by the stage data of a selected grid term at `v` and of a selected grid term
at `shiftNum t v` agree under translation: both bundle orders are the relative bundle order, and
the input widths of the half-wires of corresponding old tensors, the demand, thick widths, supply
widths, grid direction and payload of corresponding motifs with a site at the positions, and the
output widths of the half-wires of the positions agree. -/
structure ShrinkDataShift : Prop where
  /-- The bundle order at `v` is the relative bundle order. -/
  order : term.order = relativeBundleOrder step.geometry
  /-- The bundle order at the translate is the relative bundle order. -/
  order' : term'.order = relativeBundleOrder step.geometry
  /-- The half-wire widths of corresponding old tensors of the fibers agree. -/
  slot : ∀ u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v},
    step.geometry.slotWidth wide' (shiftOld t u.val) = step.geometry.slotWidth wide u.val
  /-- The demands of corresponding local motifs agree. -/
  demand : ∀ a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v),
    term'.order.demandAt wide' (step.geometry.shiftMotif t a.val.1) =
      term.order.demandAt wide a.val.1
  /-- The thick AB widths of corresponding local motifs agree. -/
  abWidths : ∀ a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v),
    term'.order.abWidths wide' (step.geometry.shiftMotif t a.val.1) =
      term.order.abWidths wide a.val.1
  /-- The supply widths of corresponding local motifs agree. -/
  width : ∀ a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v),
    term'.width (step.geometry.shiftMotif t a.val.1) = term.width a.val.1
  /-- The grid directions of corresponding local motifs agree. -/
  direction : ∀ a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v),
    grid'.direction (step.geometry.shiftMotif t a.val.1) = grid.direction a.val.1
  /-- The numerical payloads of corresponding local motifs agree. -/
  choice : ∀ (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v))
    (p : Supply),
    ((grid'.choice (step.geometry.shiftMotif t a.val.1)).val p).val =
      ((grid.choice a.val.1).val p).val
  /-- The output widths of the half-wires of the two positions agree. -/
  recv : levelRecWidth B (shiftNum t v) outWide' = levelRecWidth B v outWide

namespace ShrinkDataShift

variable {step t S grid grid'} (h : step.ShrinkDataShift t v S grid grid')
include h

section Motif

variable (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

theorem demand_map : term'.order.demandAt wide' (step.localMapShift t v m).motif =
    term.order.demandAt wide m.motif :=
  h.demand m.fst

theorem abWidths_map : term'.order.abWidths wide' (step.localMapShift t v m).motif =
    term.order.abWidths wide m.motif :=
  h.abWidths m.fst

theorem width_map : term'.width (step.localMapShift t v m).motif = term.width m.motif :=
  h.width m.fst

theorem direction_map : grid'.direction (step.localMapShift t v m).motif = grid.direction m.motif :=
  h.direction m.fst

theorem choice_map (p : Supply) :
    ((grid'.choice (step.localMapShift t v m).motif).val p).val =
      ((grid.choice m.motif).val p).val :=
  h.choice m.fst p

theorem motifIndex_map :
    (term'.order.motifOrder.symm (step.localMapShift t v m).motif).2 =
      (term.order.motifOrder.symm m.motif).2 := by
  rw [h.order, h.order', localMapShift_motif, motifOrder_laneShift _ step.commute]

end Motif

/-! #### Hidden widths and offsets -/

variable (O : step.ShrinkOrders v)

omit [Field K] h in
theorem ownerAt_shift (o : Fin O.ownerCount) :
    (step.ownerAt (shiftNum t v) (O.shift step t).owners o).val =
      shiftOld t (step.ownerAt v O.owners o).val :=
  step.fiberEquiv_fiberShift t v (O.owners.symm o)

theorem halfWidth_shift :
    step.halfWidth N' (shiftNum t v) (O.shift step t).owners = step.halfWidth N v O.owners := by
  funext o i
  exact (congrArg (fun u => step.geometry.slotWidth wide' u (finSumFinEquiv.symm i))
    (ownerAt_shift O o)).trans (congrFun (h.slot (step.ownerAt v O.owners o)) _)

theorem fiberWidth_shift :
    step.fiberWidth N' (shiftNum t v) (O.shift step t).owners = step.fiberWidth N v O.owners := by
  unfold fiberWidth ownerWidth
  rw [h.halfWidth_shift O]
  rfl

theorem halfOffset_shift :
    step.halfOffset N' (shiftNum t v) (O.shift step t).owners = step.halfOffset N v O.owners := by
  unfold halfOffset ownerWidth
  rw [h.halfWidth_shift O]
  rfl

theorem privWidth_shift :
    step.privWidth N' term' (shiftNum t v) (O.shift step t).privOrder =
      step.privWidth N term v O.privOrder :=
  funext fun i => congrFun (h.width (O.privOrder.symm i).1) (O.privOrder.symm i).2.val

theorem privateWidth_shift :
    step.privateWidth N' term' (shiftNum t v) (O.shift step t).privOrder =
      step.privateWidth N term v O.privOrder := by
  unfold privateWidth
  rw [h.privWidth_shift O]
  rfl

theorem privOffset_shift :
    step.privOffset N' term' (shiftNum t v) (O.shift step t).owners (O.shift step t).privOrder =
      step.privOffset N term v O.owners O.privOrder := by
  unfold privOffset
  rw [h.fiberWidth_shift O, h.privWidth_shift O]
  rfl

/-! #### Pieces -/

theorem recvPiece_shift : step.recvPiece N' term' (shiftNum t v) = step.recvPiece N term v := by
  funext s
  unfold recvPiece
  rw [h.recv]

theorem halfPiece_shift (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    step.halfPiece N' (shiftNum t v) (O.shift step t) (step.fiberShift t v u) s =
      step.halfPiece N v O u s := by
  unfold halfPiece
  rw [h.halfOffset_shift O, h.halfWidth_shift O, ShrinkOrders.shift_owners]

theorem privPiece_shift
    (x : (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) :
    step.privPiece N' term' (shiftNum t v) (O.shift step t) (step.privShift t v x) =
      step.privPiece N term v O x := by
  unfold privPiece
  rw [h.privOffset_shift O, h.privWidth_shift O, ShrinkOrders.shift_privOrder]

variable (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

theorem demandPad_shift :
    step.demandPad N' term' S grid' (shiftNum t v) (step.localMapShift t v m) =
      step.demandPad N term S grid v m := by
  unfold demandPad
  rw [h.demand_map m, h.direction_map m]
  rfl

theorem abTape_shift :
    step.abTape (shiftNum t v) N' term' (step.localMapShift t v m) = step.abTape v N term m := by
  unfold abTape
  rw [h.abWidths_map m]

theorem abPieces_shift (outgoing : Bool) (partyEq : m.party = abParty outgoing)
    (partyEq' : (step.localMapShift t v m).party = abParty outgoing) :
    step.abPieces N' term' S grid' (shiftNum t v) (O.shift step t) (step.localMapShift t v m)
        outgoing partyEq' =
      step.abPieces N term S grid v O m outgoing partyEq := by
  unfold abPieces
  simp only [step.abHalfKey_shiftNum t v h.order h.order' m outgoing partyEq partyEq',
    ShrinkOrders.shift_order]
  rw [h.abTape_shift m, h.motifIndex_map m, h.demand_map m, h.demandPad_shift m]
  rfl

theorem cdPieces_shift (atC : Bool) (partyEq : m.party = cdParty atC)
    (partyEq' : (step.localMapShift t v m).party = cdParty atC) :
    step.cdPieces N' term' S grid' (shiftNum t v) (O.shift step t) (step.localMapShift t v m)
        atC partyEq' =
      step.cdPieces N term S grid v O m atC partyEq := by
  unfold cdPieces
  rw [step.cdHalfKey_shiftNum t v m atC partyEq partyEq', ShrinkOrders.shift_order,
    h.demand_map m, h.demandPad_shift m]
  rfl

theorem demandPieces_shift :
    step.demandPieces N' term' S grid' (shiftNum t v) (O.shift step t) (step.localMapShift t v m) =
      step.demandPieces N term S grid v O m := by
  obtain ⟨a, p, hp⟩ := m
  cases p
  · exact h.abPieces_shift O _ true _ _
  · exact h.abPieces_shift O _ false _ _
  · exact h.cdPieces_shift O _ true _ _
  · exact h.cdPieces_shift O _ false _ _
  · exact congrArg (fun w => [Piece.zero w]) (h.demandPad_shift _)
  · exact congrArg (fun w => [Piece.zero w]) (h.demandPad_shift _)

theorem supplyPieces_shift (e : Incident m.party) :
    step.supplyPieces N' term' (shiftNum t v) (O.shift step t) (step.localMapShift t v m) e =
      step.supplyPieces N term v O m e := by
  unfold supplyPieces
  by_cases absorbed : firstGroup e.val = step.layout
  · simp only [absorbed, ↓reduceDIte]
    exact congrArg (fun x => [x])
      (h.privPiece_shift O ⟨m.fst, step.absorbedArgument v m e absorbed⟩)
  · simp only [absorbed, ↓reduceDIte]
    have hk (i : Fin (keptCount (2 ^ j) out step.layout e.val)) :
        step.incidentSlotKey (shiftNum t v) (step.geometry.mapPiece
          (cyclicTag (tagNumbers (tagBits (2 ^ j)))) _ (step.localMapShift t v m) e i) =
        step.recordsShift t v (step.incidentSlotKey v (step.geometry.mapPiece
          (cyclicTag (tagNumbers (tagBits (2 ^ j)))) _ m e i)) :=
      step.incidentSlotKey_shiftNum t v _ _ rfl
    simp only [hk, ShrinkOrders.shift_order]
    rw [h.width_map m]

omit m

theorem recordPieces_shift (key : step.Records v) :
    step.recordPieces N' term' S grid' (shiftNum t v) (O.shift step t)
        (step.recordsShift t v key) =
      step.recordPieces N term S grid v O key := by
  match key with
  | .inl s => exact congrArg (fun f => [f s]) h.recvPiece_shift
  | .inr (.inl (u, s)) => exact congrArg (fun x => [x]) (h.halfPiece_shift O u s)
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => rfl
  | .inr (.inr ⟨⟨p, mo, .inr (.inl ())⟩, owner⟩) =>
    exact h.demandPieces_shift O
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inl e))⟩, owner⟩) =>
    exact h.supplyPieces_shift O
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ e
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inr e))⟩, owner⟩) =>
    exact congrArg (fun x => [x]) (h.privPiece_shift O
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩,
        ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩)

theorem shrinkFields_shift :
    step.shrinkFields N' term' S grid' (shiftNum t v) (O.shift step t) =
      step.shrinkFields N term S grid v O :=
  congrArg List.ofFn (funext fun i => h.recordPieces_shift O (O.order.symm i))

/-! #### Maps and the stage data -/

variable {k : ℕ} {scalar : Fin k → K} (idx : K → ℕ) (hidx : ∀ i, idx (scalar i) = i.val)
  (bank : (step.preparedTerm N term S grid).ScalarBank v scalar)
  (bank' : (step.preparedTerm N' term' S grid').ScalarBank (shiftNum t v) scalar)

omit [Field K] h in
theorem mapSpecOf_shift
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) (copies : ℕ)
    (z : Demand → Fin (S.resolution + 1)) (pay : Supply → ℕ) :
    step.mapSpecOf S (shiftNum t v) (O.shift step t) (step.localMapShift t v m) copies z pay idx =
      step.mapSpecOf S v O m copies z pay idx := by
  have hs (key : PartyRecord step.layout m.party) :
      ((O.shift step t).order (step.partyKey (shiftNum t v) (step.localMapShift t v m) key)).val =
        (O.order (step.partyKey v m key)).val := by
    rw [partyKey_shiftNum, ShrinkOrders.shift_order]
  unfold mapSpecOf
  congr 1
  · exact congrArg List.ofFn (funext fun i => hs _)
  · exact hs _

include hidx in
theorem mapSpec_shift
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    step.mapSpec N' term' S grid' (shiftNum t v) (O.shift step t) bank'
        (step.localMapShift t v m) =
      step.mapSpec N term S grid v O bank m := by
  rw [step.mapSpec_eq_mapSpecOf S v O m N term grid idx hidx bank _ _ _ rfl rfl fun _ => rfl,
    step.mapSpec_eq_mapSpecOf S (shiftNum t v) (O.shift step t) (step.localMapShift t v m) N' term'
      grid' idx hidx bank' _ _ _
      (congrArg (fun old => gridCopies old S.resolution S.power) (h.demand_map m))
      (h.direction_map m) fun e => h.choice_map m e]
  exact mapSpecOf_shift O idx m _ _ _

include hidx in
/-- The stage data at the translate, with the transported orders. -/
theorem shrinkData_shift :
    step.shrinkData N' term' S grid' (shiftNum t v) (O.shift step t) bank' =
      step.shrinkData N term S grid v O bank := by
  unfold shrinkData
  rw [h.fiberWidth_shift O, h.privateWidth_shift O, h.shrinkFields_shift O]
  simp only [ShrinkOrders.shift_mapOrder_symm, h.mapSpec_shift O idx hidx bank bank',
    ShrinkOrders.shift_owners_symm, h.halfPiece_shift O]
  rfl

include hidx in
/-- **Translated selections have equal stage data**, in compatible orders and in any banks whose
scalar list has a left inverse. -/
theorem shrinkData_eq_of_index {O' : step.ShrinkOrders (shiftNum t v)}
    (hO : O.Compatible step t O') :
    step.shrinkData N' term' S grid' (shiftNum t v) O' bank' =
      step.shrinkData N term S grid v O bank := by
  obtain rfl := hO.eq_shift
  exact h.shrinkData_shift O idx hidx bank bank'

end ShrinkDataShift

/-! ### The numbers read, from the halo -/

variable {S grid grid'}

omit [Field K] in
theorem demandAt_shift_of_halo (horder : term.order = relativeBundleOrder step.geometry)
    (horder' : term'.order = relativeBundleOrder step.geometry)
    (hw : ∀ e, step.HaloDart (relativeBundleOrder step.geometry) v e →
      wide' (shiftDart t e) = wide e)
    {mo : step.geometry.Motif} {s : Site}
    (hs : step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm v) :
    term'.order.demandAt wide' (step.geometry.shiftMotif t mo) = term.order.demandAt wide mo := by
  rw [horder, horder']
  exact demandAt_laneShift _ step.commute t mo fun e he => hw e (Or.inr ⟨mo, s, hs, he⟩)

/-- The width of a translated slot incident to `v`, from the halo. -/
theorem paddedWidth_shiftSlot_of_halo (horder : term.order = relativeBundleOrder step.geometry)
    (horder' : term'.order = relativeBundleOrder step.geometry)
    (hw : ∀ e, step.HaloDart (relativeBundleOrder step.geometry) v e →
      wide' (shiftDart t e) = wide e)
    (hc : ∀ mo s, step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm v →
      ∀ p, ((grid'.choice (step.geometry.shiftMotif t mo)).val p).val =
        ((grid.choice mo).val p).val)
    (a : step.geometry.PaddedSlot step.layout out)
    (ha : step.geometry.paddedEnd (cyclicTag (tagNumbers (tagBits (2 ^ j)))) step.layout true a =
        step.outputNumbering.nodes.symm v ∨
      step.geometry.paddedEnd (cyclicTag (tagNumbers (tagBits (2 ^ j)))) step.layout false a =
        step.outputNumbering.nodes.symm v) :
    step.geometry.paddedWidth term'.width (step.geometry.shiftSlot t a) =
      step.geometry.paddedWidth term.width a := by
  rcases a with ⟨e, mo, i⟩ | ⟨p, i⟩
  · obtain ⟨s, hs⟩ : ∃ s, step.geometry.roleSite step.layout mo s =
        step.outputNumbering.nodes.symm v := ha.elim (fun ha => ⟨_, ha⟩) fun ha => ⟨_, ha⟩
    change Fin.balancedBlockSize (term'.width (step.geometry.shiftMotif t mo) e) _ i =
      Fin.balancedBlockSize (term.width mo e) _ i
    rw [grid.width_eq_of_demand S grid'
      (step.demandAt_shift_of_halo t horder horder' hw hs) (hc mo s hs)]
  · rfl

/-- **The output widths of the translated half-wires agree, from the halo.** -/
theorem outWide_shiftNum_of_halo (horder : term.order = relativeBundleOrder step.geometry)
    (horder' : term'.order = relativeBundleOrder step.geometry)
    (hw : ∀ e, step.HaloDart (relativeBundleOrder step.geometry) v e →
      wide' (shiftDart t e) = wide e)
    (hc : ∀ mo s, step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm v →
      ∀ p, ((grid'.choice (step.geometry.shiftMotif t mo)).val p).val =
        ((grid.choice mo).val p).val) (s : Fin out ⊕ Fin out) :
    outWide' (shiftNum t (B.halfArc v s)) = outWide (B.halfArc v s) := by
  let num := step.outputNumbering (out := out)
  have hsym : num.edges.symm (shiftNum t (B.halfArc v s)) =
      step.geometry.shiftSlot t (num.edges.symm (B.halfArc v s)) := by
    apply num.edges.injective
    rw [Equiv.apply_symm_apply, outputEdges_shiftSlot, Equiv.apply_symm_apply]
  change step.geometry.paddedWidth term'.width (num.edges.symm (shiftNum t (B.halfArc v s))) =
    step.geometry.paddedWidth term.width (num.edges.symm (B.halfArc v s))
  rw [hsym]
  apply step.paddedWidth_shiftSlot_of_halo t horder horder' hw hc
  rcases s with i | i
  · refine Or.inl ((num.nodes.symm_apply_eq.mpr ?_).symm)
    rw [← num.source_eq, Equiv.apply_symm_apply]
    rfl
  · refine Or.inr ((num.nodes.symm_apply_eq.mpr ?_).symm)
    rw [← num.target_eq, Equiv.apply_symm_apply]
    change v = BinaryLane.site (B.route (B.route.symm ((v.1, i), v.2)))
    rw [Equiv.apply_symm_apply]
    rfl

/-- **The numbers read by the stage data under translation, from the halo.** Two selected grid
terms in the relative bundle order, one read at `v` and one at `shiftNum t v`, agree on the numbers
read by their stage data when the input widths at the translate agree with those at `v` on the
translated halo of `v`, and the payloads at the translates of the motifs with a site at `v` agree
with theirs. -/
theorem ShrinkDataShift.of_halo (horder : term.order = relativeBundleOrder step.geometry)
    (horder' : term'.order = relativeBundleOrder step.geometry)
    (hw : ∀ e, step.HaloDart (relativeBundleOrder step.geometry) v e →
      wide' (shiftDart t e) = wide e)
    (hc : ∀ mo s, step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm v →
      ∀ p, ((grid'.choice (step.geometry.shiftMotif t mo)).val p).val =
        ((grid.choice mo).val p).val) :
    step.ShrinkDataShift t v S grid grid' := by
  have hd (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) :=
    step.demandAt_shift_of_halo t horder horder' hw a.property
  refine ⟨horder, horder', fun u => funext fun s => ?_, hd, fun a => ?_,
    fun a => grid.width_eq_of_demand S grid' (hd a) (hc _ _ a.property),
    fun a => grid.direction_eq_of_demand S grid' (hd a), fun a => hc _ _ a.property,
    levelRecWidth_shiftNum B t v _ _ (step.outWide_shiftNum_of_halo t horder horder' hw hc)⟩
  · rcases s with i | i
    · change wide' (incidentDart (shiftOld t u.val) i) = wide (incidentDart u.val i)
      rw [incidentDart_laneShift]
      exact hw _ (step.haloDart_incidentDart v _ u i)
    · change wide' (step.geometry.move.symm (incidentDart (shiftOld t u.val) i)) =
        wide (step.geometry.move.symm (incidentDart u.val i))
      rw [incidentDart_laneShift, move_symm_laneShift _ step.commute]
      exact hw _ (step.haloDart_move_symm_incidentDart v _ u i)
  · rw [horder, horder']
    exact abWidths_laneShift _ step.commute t a.val.1 fun e he =>
      hw e (Or.inr ⟨a.val.1, a.val.2, a.property, he⟩)

end BinaryLane.ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking
