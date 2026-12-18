/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkWord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedMapPieces
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedAbsorbedSource
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource

/-!
# The stage data of one shrinking stage

The stage data of a selected shrinking summand at one position lists, for every immediate record
in a fixed order, the pieces of its prepared field:

* a departure or arrival of the position reads its received bits;
* an old half-wire of the fiber and a private supply word read the hidden word;
* the padded demand of an A or B map is a slice of the concatenated thick old half-wires, that
  of a C or D map is its old half-wire, each followed by zero padding;
* a shared incident supply is the concatenation of its child departures and arrivals, and an
  absorbed one is its private word.

Every map is given by the field indices of its supply and demand, its shape widths and checks,
and the scalar numbers of all its keys in the scalar bank.

## Main definitions

* `ShrinkVertexStep.ShrinkOrders`: the orders of records, owners, private words, maps and
  incident supplies fixing the layout.
* `ShrinkVertexStep.recordPieces`: the pieces of the field of each record.
* `ShrinkVertexStep.mapSpec`: the selector map of each local map.
* `ShrinkVertexStep.shrinkData`: the stage data; its recipe is `Recipe.StageData.recipe`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Recipe Geometry SixPartyLayout NativeMotifInput

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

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

variable {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)

local notation "here" => step.outputNumbering.nodes.symm v
local notation "wide" => WidthNetwork.width (step.inputNetwork N)
local notation "outWide" => WidthNetwork.width (step.outputNumbering.network term.network)
local notation "next" => cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))

/-- The received bits of an oriented half-wire of this position. -/
def recvPiece (s : Fin out ⊕ Fin out) : Piece :=
  .recv (Packing.offset (levelRecWidth B v outWide) id (finSumFinEquiv s))
    (levelRecWidth B v outWide (finSumFinEquiv s))

/-- The hidden bits of an oriented half-wire of an old tensor of the fiber. -/
def halfPiece (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) : Piece :=
  .hid (step.halfOffset N v O.owners (O.owners u) (finSumFinEquiv s))
    (step.halfWidth N v O.owners (O.owners u) (finSumFinEquiv s))

/-- The hidden bits of a private supply word. -/
def privPiece (x : (a : step.geometry.LocalSite step.layout here) × Private step.layout a.val.2) :
    Piece :=
  .hid (step.privOffset N term v O.owners O.privOrder (O.privOrder x))
    (step.privWidth N term v O.privOrder (O.privOrder x))

/-- The zero padding after the old demand of a local map. -/
def demandPad (m : step.geometry.LocalMap step.layout here) : ℕ :=
  (∑ _ : Fin (gridCopies (term.order.demandAt wide m.motif) S.resolution S.power),
    targetWidth (fun e => S.power * (grid.direction m.motif e).val) m.party) -
    targetWidth (term.order.demandAt wide m.motif) m.party

/-- The padded demand of an A or B map: its balanced slice of the thick old half-wires. -/
def abPieces (m : step.geometry.LocalMap step.layout here) (outgoing : Bool)
    (partyEq : m.party = abParty outgoing) : List Piece :=
  [.slice (List.ofFn fun i => (O.order (step.abHalfKey v N term m outgoing partyEq i)).val)
      (Packing.offset (fun i => Fin.balancedBlockSize (step.abTape v N term m).extent
        (3 * quarter (2 ^ j)) i) id (term.order.motifOrder.symm m.motif).2)
      (targetWidth (term.order.demandAt wide m.motif) m.party),
    .zero (step.demandPad N term S grid v m)]

/-- The padded demand of a C or D map: its old half-wire. -/
def cdPieces (m : step.geometry.LocalMap step.layout here) (atC : Bool)
    (partyEq : m.party = cdParty atC) : List Piece :=
  [.slice [(O.order (step.cdHalfKey v m atC partyEq)).val] 0
      (targetWidth (term.order.demandAt wide m.motif) m.party),
    .zero (step.demandPad N term S grid v m)]

theorem abParty_true : abParty true = .a := by simp [abParty]
theorem abParty_false : abParty false = .b := by simp [abParty]
theorem cdParty_true : cdParty true = .c := by simp [cdParty]
theorem cdParty_false : cdParty false = .d := by simp [cdParty]

/-- The padded demand of a local map. -/
def demandPieces (m : step.geometry.LocalMap step.layout here) : List Piece :=
  match hp : m.party with
  | .a => step.abPieces N term S grid v O m true (hp.trans abParty_true.symm)
  | .b => step.abPieces N term S grid v O m false (hp.trans abParty_false.symm)
  | .c => step.cdPieces N term S grid v O m true (hp.trans cdParty_true.symm)
  | .d => step.cdPieces N term S grid v O m false (hp.trans cdParty_false.symm)
  | .m => [.zero (step.demandPad N term S grid v m)]
  | .n => [.zero (step.demandPad N term S grid v m)]

/-- An incident supply of a local map: its private word if absorbed, else its child pieces. -/
def supplyPieces (m : step.geometry.LocalMap step.layout here) (e : Incident m.party) :
    List Piece :=
  if absorbed : firstGroup e.val = step.layout then
    [step.privPiece N term v O ⟨m.fst, step.absorbedArgument v m e absorbed⟩]
  else
    [.slice (List.ofFn fun i : Fin (keptCount (2 ^ j) out step.layout e.val) =>
        (O.order (step.incidentSlotKey v (step.geometry.mapPiece next here m e i))).val) 0
      (term.width m.motif e.val)]

/-- The pieces of the prepared field of each immediate record. -/
def recordPieces : step.Records v → List Piece
  | .inl s => [step.recvPiece N term v s]
  | .inr (.inl (u, s)) => [step.halfPiece N v O u s]
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => []
  | .inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩) =>
    step.demandPieces N term S grid v O
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inl e))⟩, owner⟩) =>
    step.supplyPieces N term v O
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ e
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inr e))⟩, owner⟩) =>
    [step.privPiece N term v O ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩,
      ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩]

/-- The pieces of all prepared fields, in address order. -/
def shrinkFields : List (List Piece) :=
  List.ofFn fun i => step.recordPieces N term S grid v O (O.order.symm i)

/-- All supply wires. -/
def allSupplies : List Supply := [.ac, .am, .cm, .dn, .bc, .bn, .cn, .dm]

theorem mem_allSupplies (e : Supply) : e ∈ allSupplies := by
  cases e <;> simp [allSupplies]

variable {k : ℕ} {scalar : Fin k → K}

/-- The width of a key of selector `sel` at a local map: its payload slices on the incident
supplies in incident order, then its output chunk. -/
def keyWidth (m : step.geometry.LocalMap step.layout here)
    (sel : Fin (S.shape (grid.direction m.motif)).count) : ℕ :=
  (∑ i : Fin (O.incCount m.party), (S.shape (grid.direction m.motif)).width sel (O.inc m.party i))
    + targetWidth (fun e => S.power * (grid.direction m.motif e).val) m.party

/-- The parameter of a local map with selector `sel` and key `t`. -/
def decodeKey (m : step.geometry.LocalMap step.layout here)
    (sel : Fin (S.shape (grid.direction m.motif)).count)
    (t : Fin (2 ^ step.keyWidth N term S grid v O m sel)) :
    S.PartyParameters (grid.direction m.motif) :=
  let w := (Fin.appendEquiv _ _).symm
    ((BitString.equivFin (step.keyWidth N term S grid v O m sel)).symm t)
  ⟨sel, m.party,
    Equiv.piCongrLeft (fun e : Incident m.party => BitString
      ((S.shape (grid.direction m.motif)).width sel e.val)) (O.inc m.party)
      (sliceFields (fun i => (S.shape (grid.direction m.motif)).width sel (O.inc m.party i)) w.1),
    w.2⟩

/-- The selector map of a local map. -/
def mapSpec (bank : (step.preparedTerm N term S grid).ScalarBank v scalar)
    (m : step.geometry.LocalMap step.layout here) : MapSpec where
  copies := gridCopies (term.order.demandAt wide m.motif) S.resolution S.power
  headerBits := S.power
  selectors := (S.shape (grid.direction m.motif)).count
  anchor := ((O.inc m.party).symm (anchor m.party)).val
  supply := List.ofFn fun i =>
    (O.order (step.partyKey v m (.inr (.inr (.inl (O.inc m.party i)))))).val
  widths := List.ofFn fun i => List.ofFn fun sel =>
    (S.shape (grid.direction m.motif)).width sel (O.inc m.party i)
  checks := allSupplies.map fun e =>
    (List.ofFn fun sel => (S.shape (grid.direction m.motif)).width sel e,
      ((grid.choice m.motif).val e).val)
  demand := (O.order (step.partyKey v m (.inr (.inl ())))).val
  chunk := targetWidth (fun e => S.power * (grid.direction m.motif e).val) m.party
  table := List.ofFn fun sel => List.ofFn fun t =>
    (bank.number m (step.decodeKey N term S grid v O m sel t)).val

/-- The stage data of a selected shrinking summand at one position. -/
def shrinkData (bank : (step.preparedTerm N term S grid).ScalarBank v scalar) : StageData where
  hidden := step.fiberWidth N v O.owners + step.privateWidth N term v O.privOrder
  fields := step.shrinkFields N term S grid v O
  maps := List.ofFn fun i => step.mapSpec N term S grid v O bank (O.mapOrder.symm i)
  oldOut := List.ofFn fun o => List.ofFn fun i =>
    step.halfPiece N v O (O.owners.symm o) (finSumFinEquiv.symm i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
