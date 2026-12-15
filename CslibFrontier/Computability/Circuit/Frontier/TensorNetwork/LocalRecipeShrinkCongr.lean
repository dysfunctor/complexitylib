/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrink
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityHalo
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource

/-!
# The stage data of one shrinking stage, from its halo

The stage data `ShrinkVertexStep.shrinkData` of a selected shrinking summand at a position reads
only a few numbers of the selection:

* the input widths of the half-wires of the old tensors in the fiber of the position;
* at every motif with a site at the position: its demand and its thick AB widths (the input
  widths of its demand darts), its selected supply widths, its grid direction and its numerical
  payload;
* the output widths of the half-wires of the position (its received bits);
* the scalar numbers of the base tables, through the scalar bank.

For any scalar bank with a left inverse `idx`, the table of each map is a catalog of the grid
direction, the party and the incident order (`ShrinkVertexStep.table_mapSpec_eq_catalog`), so the
bank disappears from the stage data.

`ShrinkVertexStep.ShrinkDataAgree` collects these numbers for two selections at one position;
`ShrinkVertexStep.ShrinkDataAgree.of_halo` obtains them from equal input widths on the halo
(`ShrinkVertexStep.HaloDart`), equal payloads at the motifs with a site at the position, and equal
output widths on the half-wires of the position.

## Main definitions

* `ShrinkVertexStep.shrinkCatalog`: the scalar table of one grid direction and party.
* `ShrinkVertexStep.mapSpecOf`: the selector map of a local map from its copies, its direction
  and its payload.
* `ShrinkVertexStep.ShrinkDataAgree`: the numbers read by the stage data agree.

## Main results

* `ShrinkVertexStep.mapSpec_eq_mapSpecOf`: the selector map is bank-free.
* `ShrinkVertexStep.ShrinkDataAgree.shrinkData_eq`: agreeing selections have equal stage data.
* `ShrinkVertexStep.shrinkData_congr_of_index` derives this equality from the halo.
* `ShrinkVertexStep.needDart_of_haloDart`, `ShrinkVertexStep.needMotif_of_roleSite`: the halo of
  a terminal position lies in the width and row halo `need`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace PreparedContraction

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A : W → Type} {eval : PreparedContraction N M place A} {v : W} {k : ℕ}
  {scalar : Fin k → K}

/-- With a left inverse of the scalar list, every bank numbers each parameter by its value. -/
theorem ScalarBank.number_val_of_index (idx : K → ℕ) (hidx : ∀ i, idx (scalar i) = i.val)
    (bank : eval.ScalarBank v scalar) (m : eval.Map v)
    (a : (eval.mapParameters v m).Parameter) :
    (bank.number m a).val = idx ((eval.mapParameters v m).scalar a) := by
  rw [← bank.value_eq, hidx]

end PreparedContraction

namespace BinaryLane.ShrinkVertexStep

open Recipe Geometry SixPartyLayout NativeMotifInput

/-! ### The scalar catalog of one direction -/

section Catalog

variable {K : Type} (S : ShrinkGrid K) (z : Demand → Fin (S.resolution + 1)) (p : Party)
  {c : ℕ} (inc : Fin c ≃ Incident p)

/-- The width of a key of selector `sel`: its payload slices in incident order, then its output
chunk. -/
def catalogKeyWidth (sel : Fin (S.shape z).count) : ℕ :=
  (∑ i : Fin c, (S.shape z).width sel (inc i)) + targetWidth (fun e => S.power * (z e).val) p

/-- The parameter with selector `sel` and key `t`. -/
def catalogKey (sel : Fin (S.shape z).count) (t : Fin (2 ^ catalogKeyWidth S z p inc sel)) :
    S.PartyParameters z :=
  let w := (Fin.appendEquiv _ _).symm
    ((BitString.equivFin (catalogKeyWidth S z p inc sel)).symm t)
  ⟨sel, p,
    Equiv.piCongrLeft (fun e : Incident p => BitString ((S.shape z).width sel e.val)) inc
      (sliceFields (fun i => (S.shape z).width sel (inc i)) w.1),
    w.2⟩

/-- The scalar table of a direction and a party, numbered by `idx`: `table[sel][key]`. -/
def shrinkCatalog (idx : K → ℕ) : List (List ℕ) :=
  List.ofFn fun sel => List.ofFn fun t => idx (S.scalar z (catalogKey S z p inc sel t))

end Catalog

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {K : Type} [Field K] (S : ShrinkGrid K)

/-! ### The selector map without the bank -/

section MapSpec

variable (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

/-- The selector map of a local map with `copies` copies, grid direction `z` and numerical
payload `pay`, its scalars numbered by `idx`. -/
def mapSpecOf (copies : ℕ) (z : Demand → Fin (S.resolution + 1)) (pay : Supply → ℕ)
    (idx : K → ℕ) : MapSpec where
  copies := copies
  headerBits := S.power
  selectors := (S.shape z).count
  anchor := ((O.inc m.party).symm (anchor m.party)).val
  supply := List.ofFn fun i =>
    (O.order (step.partyKey v m (.inr (.inr (.inl (O.inc m.party i)))))).val
  widths := List.ofFn fun i => List.ofFn fun sel => (S.shape z).width sel (O.inc m.party i)
  checks := allSupplies.map fun e => (List.ofFn fun sel => (S.shape z).width sel e, pay e)
  demand := (O.order (step.partyKey v m (.inr (.inl ())))).val
  chunk := targetWidth (fun e => S.power * (z e).val) m.party
  table := shrinkCatalog S z m.party (O.inc m.party) idx

variable (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  {k : ℕ} {scalar : Fin k → K} (idx : K → ℕ) (hidx : ∀ i, idx (scalar i) = i.val)
  (bank : (step.preparedTerm N term S grid).ScalarBank v scalar)

include hidx in
/-- **The scalar table is a catalog.** With a left inverse `idx` of the scalar list, the scalar
table of a selector map is the catalog of its grid direction, its party and its incident order. -/
theorem table_mapSpec_eq_catalog :
    (step.mapSpec N term S grid v O bank m).table =
      shrinkCatalog S (grid.direction m.motif) m.party (O.inc m.party) idx :=
  congrArg List.ofFn (funext fun _ => congrArg List.ofFn (funext fun _ =>
    bank.number_val_of_index idx hidx m _))

include hidx in
/-- **The selector map is bank-free.** It is fixed by the copy count, the grid direction and the
numerical payload of its motif. -/
theorem mapSpec_eq_mapSpecOf (copies : ℕ) (z : Demand → Fin (S.resolution + 1))
    (pay : Supply → ℕ)
    (hcopies : gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif)
      S.resolution S.power = copies)
    (hz : grid.direction m.motif = z) (hpay : ∀ e, ((grid.choice m.motif).val e).val = pay e) :
    step.mapSpec N term S grid v O bank m = step.mapSpecOf S v O m copies z pay idx := by
  have ht := step.table_mapSpec_eq_catalog S v O m N term grid idx hidx bank
  subst hcopies hz
  obtain rfl : (fun e => ((grid.choice m.motif).val e).val) = pay := funext hpay
  change MapSpec.mk _ _ _ _ _ _ _ _ _ (step.mapSpec N term S grid v O bank m).table = _
  rw [ht]
  rfl

end MapSpec

/-! ### The numbers read by the stage data -/

variable {N N' : A.Network K}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
  (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (grid' : S.SelectedGridTerm (step.inputNetwork N') term')
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)


/-- The numbers read by the stage data of two selected grid terms at one position agree: the
bundle order, the input widths of the half-wires of the fiber, and at every motif with a site at
the position its demand, thick widths, supply widths, grid direction and payload, and the output
widths of the half-wires of the position. -/
structure ShrinkDataAgree : Prop where
  /-- The bundle orders agree. -/
  order : term.order = term'.order
  /-- The half-wire widths of every old tensor of the fiber agree. -/
  slot : ∀ u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v},
    step.geometry.slotWidth (step.inputNetwork N).width u.val =
      step.geometry.slotWidth (step.inputNetwork N').width u.val
  /-- The demands of the local motifs agree. -/
  demand : ∀ a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v),
    term.order.demandAt (step.inputNetwork N).width a.val.1 =
      term'.order.demandAt (step.inputNetwork N').width a.val.1
  /-- The thick AB widths of the local motifs agree. -/
  abWidths : ∀ a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v),
    term.order.abWidths (step.inputNetwork N).width a.val.1 =
      term'.order.abWidths (step.inputNetwork N').width a.val.1
  /-- The supply widths of the local motifs agree. -/
  width : ∀ a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v),
    term.width a.val.1 = term'.width a.val.1
  /-- The grid directions of the local motifs agree. -/
  direction : ∀ a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v),
    grid.direction a.val.1 = grid'.direction a.val.1
  /-- The numerical payloads of the local motifs agree. -/
  choice : ∀ (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v))
    (p : Supply),
    ((grid.choice a.val.1).val p).val = ((grid'.choice a.val.1).val p).val
  /-- The output widths of the half-wires of the position agree. -/
  recv : levelRecWidth B v (step.outputNumbering.network term.network).width =
    levelRecWidth B v (step.outputNumbering.network term'.network).width

namespace ShrinkDataAgree

variable {step S grid grid' v} (h : step.ShrinkDataAgree S grid grid' v)
include h

section Motif

variable (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

theorem demandAt_motif : term.order.demandAt (step.inputNetwork N).width m.motif =
    term'.order.demandAt (step.inputNetwork N').width m.motif :=
  h.demand m.fst

theorem abWidths_motif : term.order.abWidths (step.inputNetwork N).width m.motif =
    term'.order.abWidths (step.inputNetwork N').width m.motif :=
  h.abWidths m.fst

theorem width_motif : term.width m.motif = term'.width m.motif :=
  h.width m.fst

theorem direction_motif : grid.direction m.motif = grid'.direction m.motif :=
  h.direction m.fst

theorem choice_motif (p : Supply) :
    ((grid.choice m.motif).val p).val = ((grid'.choice m.motif).val p).val :=
  h.choice m.fst p

end Motif

/-! #### Hidden widths and offsets -/

section Hidden

variable {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)

theorem halfWidth_eq : step.halfWidth N v owners = step.halfWidth N' v owners :=
  funext fun o => funext fun i =>
    congrFun (h.slot (step.ownerAt v owners o)) (finSumFinEquiv.symm i)

theorem fiberWidth_eq : step.fiberWidth N v owners = step.fiberWidth N' v owners := by
  unfold fiberWidth ownerWidth
  rw [h.halfWidth_eq owners]

theorem halfOffset_eq : step.halfOffset N v owners = step.halfOffset N' v owners := by
  unfold halfOffset ownerWidth
  rw [h.halfWidth_eq owners]

theorem privWidth_eq : step.privWidth N term v privOrder = step.privWidth N' term' v privOrder :=
  funext fun i => congrFun (h.width (privOrder.symm i).1) (privOrder.symm i).2.val

theorem privateWidth_eq :
    step.privateWidth N term v privOrder = step.privateWidth N' term' v privOrder := by
  unfold privateWidth
  rw [h.privWidth_eq privOrder]

theorem privOffset_eq :
    step.privOffset N term v owners privOrder = step.privOffset N' term' v owners privOrder := by
  unfold privOffset
  rw [h.fiberWidth_eq owners, h.privWidth_eq privOrder]

end Hidden

/-! #### Pieces -/

variable (O : step.ShrinkOrders v)

theorem recvPiece_eq : step.recvPiece N term v = step.recvPiece N' term' v := by
  funext s
  unfold recvPiece
  rw [h.recv]

theorem halfPiece_eq : step.halfPiece N v O = step.halfPiece N' v O := by
  funext u s
  unfold halfPiece
  rw [h.halfOffset_eq O.owners, h.halfWidth_eq O.owners]

theorem privPiece_eq : step.privPiece N term v O = step.privPiece N' term' v O := by
  funext x
  unfold privPiece
  rw [h.privOffset_eq O.owners O.privOrder, h.privWidth_eq O.privOrder]

variable (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

theorem demandPad_eq : step.demandPad N term S grid v m = step.demandPad N' term' S grid' v m := by
  unfold demandPad
  rw [h.demandAt_motif m, h.direction_motif m]

theorem abHalfKey_eq (outgoing : Bool) (partyEq : m.party = abParty outgoing)
    (i : Fin (quarter (2 ^ j))) :
    step.abHalfKey v N term m outgoing partyEq i =
      step.abHalfKey v N' term' m outgoing partyEq i := by
  unfold abHalfKey
  congr 1
  rw [h.order]

theorem abTape_eq : step.abTape v N term m = step.abTape v N' term' m := by
  unfold abTape
  rw [h.abWidths_motif m]

theorem abPieces_eq (outgoing : Bool) (partyEq : m.party = abParty outgoing) :
    step.abPieces N term S grid v O m outgoing partyEq =
      step.abPieces N' term' S grid' v O m outgoing partyEq := by
  unfold abPieces
  simp only [h.abHalfKey_eq m outgoing partyEq, h.abTape_eq m, h.demandAt_motif m,
    h.demandPad_eq m]
  rw [h.order]

theorem cdPieces_eq (atC : Bool) (partyEq : m.party = cdParty atC) :
    step.cdPieces N term S grid v O m atC partyEq =
      step.cdPieces N' term' S grid' v O m atC partyEq := by
  unfold cdPieces
  rw [h.demandAt_motif m, h.demandPad_eq m]

theorem demandPieces_eq :
    step.demandPieces N term S grid v O m = step.demandPieces N' term' S grid' v O m := by
  obtain ⟨a, p, hp⟩ := m
  cases p
  · exact h.abPieces_eq O _ true _
  · exact h.abPieces_eq O _ false _
  · exact h.cdPieces_eq O _ true _
  · exact h.cdPieces_eq O _ false _
  · exact congrArg (fun w => [Piece.zero w]) (h.demandPad_eq _)
  · exact congrArg (fun w => [Piece.zero w]) (h.demandPad_eq _)

theorem supplyPieces_eq (e : Incident m.party) :
    step.supplyPieces N term v O m e = step.supplyPieces N' term' v O m e := by
  unfold supplyPieces
  split_ifs
  · rw [h.privPiece_eq O]
  · rw [h.width_motif m]

omit m

theorem recordPieces_eq (key : step.Records v) :
    step.recordPieces N term S grid v O key = step.recordPieces N' term' S grid' v O key := by
  match key with
  | .inl s => exact congrArg (fun f => [f s]) (h.recvPiece_eq)
  | .inr (.inl (u, s)) => exact congrArg (fun f => [f u s]) (h.halfPiece_eq O)
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => rfl
  | .inr (.inr ⟨⟨p, mo, .inr (.inl ())⟩, owner⟩) =>
    exact h.demandPieces_eq O
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inl e))⟩, owner⟩) =>
    exact h.supplyPieces_eq O
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ e
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inr e))⟩, owner⟩) =>
    exact congrArg (fun f => [f ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩,
      ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩])
      (h.privPiece_eq O)

theorem shrinkFields_eq :
    step.shrinkFields N term S grid v O = step.shrinkFields N' term' S grid' v O := by
  unfold shrinkFields
  simp only [h.recordPieces_eq O]

/-! #### Maps and the stage data -/

variable {k : ℕ} {scalar : Fin k → K} (idx : K → ℕ) (hidx : ∀ i, idx (scalar i) = i.val)
  (bank : (step.preparedTerm N term S grid).ScalarBank v scalar)
  (bank' : (step.preparedTerm N' term' S grid').ScalarBank v scalar)

include hidx in
theorem mapSpec_eq (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    step.mapSpec N term S grid v O bank m = step.mapSpec N' term' S grid' v O bank' m := by
  rw [step.mapSpec_eq_mapSpecOf S v O m N term grid idx hidx bank _ _ _ rfl rfl fun _ => rfl,
    step.mapSpec_eq_mapSpecOf S v O m N' term' grid' idx hidx bank' _ _ _
      (congrArg (fun old => gridCopies old S.resolution S.power) (h.demandAt_motif m).symm)
      (h.direction_motif m).symm fun e => (h.choice_motif m e).symm]

include hidx in
/-- **Agreeing selections have equal stage data.** -/
theorem shrinkData_eq :
    step.shrinkData N term S grid v O bank = step.shrinkData N' term' S grid' v O bank' := by
  unfold shrinkData
  rw [h.fiberWidth_eq O.owners, h.privateWidth_eq O.privOrder, h.shrinkFields_eq O,
    h.halfPiece_eq O]
  simp only [h.mapSpec_eq O idx hidx bank bank']

end ShrinkDataAgree

/-! ### The numbers read, from the halo -/

omit [Field K] in
/-- The departures of the old tensors of the fiber of a position are in its halo. -/
theorem haloDart_incidentDart (O : step.geometry.BundleOrder)
    (u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v})
    (i : Fin (2 ^ j)) :
    step.HaloDart O v (incidentDart u.val i) :=
  Or.inl (Or.inl ((step.geometry.place_incidentDart step.layout u.val i).trans u.property))

omit [Field K] in
/-- The arrivals of the old tensors of the fiber of a position are in its halo. -/
theorem haloDart_move_symm_incidentDart (O : step.geometry.BundleOrder)
    (u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v})
    (i : Fin (2 ^ j)) :
    step.HaloDart O v (step.geometry.move.symm (incidentDart u.val i)) := by
  refine Or.inl (Or.inr ?_)
  rw [Equiv.apply_symm_apply]
  exact (step.geometry.place_incidentDart step.layout u.val i).trans u.property

variable {S grid grid' v}

/-- **The numbers read by the stage data, from the halo.** Two selected grid terms with the same
bundle order agree on the numbers read by the stage data at a position when their input widths
agree on the halo of the position, their payloads agree at the motifs with a site at the
position, and their output widths agree on the half-wires of the position. -/
theorem ShrinkDataAgree.of_halo (horder : term.order = term'.order)
    (hw : ∀ e, step.HaloDart term.order v e →
      (step.inputNetwork N).width e = (step.inputNetwork N').width e)
    (hc : ∀ mo s, step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm v →
      ∀ p, ((grid.choice mo).val p).val = ((grid'.choice mo).val p).val)
    (hout : ∀ s, (step.outputNumbering.network term.network).width (B.halfArc v s) =
      (step.outputNumbering.network term'.network).width (B.halfArc v s)) :
    step.ShrinkDataAgree S grid grid' v := by
  have hd (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) :
      term.order.demandAt (step.inputNetwork N).width a.val.1 =
        term'.order.demandAt (step.inputNetwork N').width a.val.1 := by
    rw [← horder]
    exact term.order.demandAt_congr a.val.1 fun e he =>
      hw e (Or.inr ⟨a.val.1, a.val.2, a.property, he⟩)
  refine ⟨horder, fun u => funext fun s => ?_, hd,
    fun a => funext fun i => ?_, fun a => grid.width_congr S grid' a.val.1 (hd a)
      (hc _ _ a.property), fun a => grid.direction_congr S grid' a.val.1 (hd a),
    fun a => hc _ _ a.property, funext fun i => hout _⟩
  · rcases s with i | i
    · exact hw _ (step.haloDart_incidentDart v term.order u i)
    · exact hw _ (step.haloDart_move_symm_incidentDart v term.order u i)
  change (step.inputNetwork N).width (term.order.abArc _ i) =
    (step.inputNetwork N').width (term'.order.abArc _ i)
  rw [← horder]
  exact hw _ (Or.inr ⟨a.val.1, a.val.2, a.property, Or.inl ⟨i, rfl⟩⟩)

/-- **The stage data of a shrinking stage is local**, in any bank whose scalar list has a left
inverse. Two selected grid terms in the relative bundle order have equal stage data at a position
when their input widths agree on its halo, their payloads agree at the motifs with a site at the
position, and their output widths agree on the half-wires of the position. -/
theorem shrinkData_congr_of_index
    (horder : term.order = relativeBundleOrder step.geometry)
    (horder' : term'.order = relativeBundleOrder step.geometry)
    (hw : ∀ e, step.HaloDart (relativeBundleOrder step.geometry) v e →
      (step.inputNetwork N).width e = (step.inputNetwork N').width e)
    (hc : ∀ mo s, step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm v →
      ∀ p, ((grid.choice mo).val p).val = ((grid'.choice mo).val p).val)
    (hout : ∀ s, (step.outputNumbering.network term.network).width (B.halfArc v s) =
      (step.outputNumbering.network term'.network).width (B.halfArc v s))
    (O : step.ShrinkOrders v) {k : ℕ} {scalar : Fin k → K} (idx : K → ℕ)
    (hidx : ∀ i, idx (scalar i) = i.val)
    (bank : (step.preparedTerm N term S grid).ScalarBank v scalar)
    (bank' : (step.preparedTerm N' term' S grid').ScalarBank v scalar) :
    step.shrinkData N term S grid v O bank = step.shrinkData N' term' S grid' v O bank' :=
  (ShrinkDataAgree.of_halo step (horder.trans horder'.symm) (fun e he => hw e (horder ▸ he))
    hc hout).shrinkData_eq O idx hidx bank bank'

/-! ### The halo of a terminal position lies in `need` -/

omit [Field K] in
/-- A motif with a site at a position of `X` is a motif whose payload is read. -/
theorem needMotif_of_roleSite {W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r)}
    {X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)} (hv : v ∈ X)
    {mo : step.geometry.Motif} {s : Site}
    (hs : step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm v) :
    step.NeedMotif W X mo :=
  Or.inl ⟨v, hv, s, hs⟩

omit [Field K] in
/-- The halo of a position of `X` lies in the darts whose width is read. -/
theorem needDart_of_haloDart {W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r)}
    {X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)} (hv : v ∈ X)
    {e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)}
    (he : step.HaloDart (relativeBundleOrder step.geometry) v e) : step.NeedDart W X e := by
  rcases he with he | ⟨mo, s, hs, hd⟩
  · exact Or.inl ⟨v, hv, he⟩
  · exact Or.inr ⟨mo, step.needMotif_of_roleSite hv hs, hd⟩

end BinaryLane.ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking
