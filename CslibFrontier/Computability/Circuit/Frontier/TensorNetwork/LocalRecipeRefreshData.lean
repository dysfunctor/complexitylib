/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkWord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh

/-!
# The stage data of one refresh stage

A refresh stage at a restored position `v` has one grouped port map. Its prepared fields are

* the two external bundles, the restored slots and the incident expander arcs, each an
  oriented half-wire of `v` and so a range of the received bits;
* the old outgoing and incoming half-fields of the original tensor, the hidden word;
* the tie ends of the dense ties, each an old half-field or a segment of an external bundle.

The demand of the port map is the list of its tie ends. Each copy reads the matching slice of
every padded tie end. Since this output chunk is not one block of a single field, the map
data `Recipe.CopyMapSpec` lists the pieces of each output chunk; `Recipe.CopyStageData` is the
corresponding stage data.

The hidden word lays out the old outgoing half-fields in slot order, then the old incoming
ones. This is exactly the received word of the original tensor (`BinaryLane.levelRec`).

## Main definitions

* `Recipe.CopyMapSpec`, `Recipe.CopyStageData`, `Recipe.CopyStageData.recipe`: stage data whose
  output chunks are given by pieces.
* `RefreshNumbering.RefreshOrders`: the orders of records, incident arcs, tie ends and
  directions fixing the layout.
* `RefreshNumbering.hiddenWord`: the hidden word of a refresh stage.
* `RefreshNumbering.refreshData`: the stage data of a refresh stage.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace Recipe

/-- One selector map whose supply fields are given by field indices and whose output chunks are
given by pieces, one list for each copy. -/
structure CopyMapSpec where
  /-- The number of selected copies. -/
  copies : ℕ
  /-- The bits of one selector. -/
  headerBits : ℕ
  /-- The number of admitted selectors. -/
  selectors : ℕ
  /-- The incident field whose header is decoded. -/
  anchor : ℕ
  /-- The field index of each incident supply field, in incident order. -/
  supply : List ℕ
  /-- `widths[e][sel]`: the slice width of selector `sel` on incident field `e`. -/
  widths : List (List ℕ)
  /-- Width rows over selectors with their announced payload totals. -/
  checks : List (List ℕ × ℕ)
  /-- The pieces of the output chunk of each copy. -/
  demand : List (List Piece)
  /-- `table[sel][key]`: the scalar number of each key of selector `sel`. -/
  table : List (List ℕ)
  deriving DecidableEq, Repr

/-- The selector map of a map specification with output chunks given by pieces. -/
def CopyMapSpec.toSelectorMap (fields : List (List Piece)) (d : CopyMapSpec) : SelectorMap where
  copies := d.copies
  headerBits := d.headerBits
  selectors := d.selectors
  anchor := d.anchor
  supply := d.supply.map fun k => fieldSrc fields (fields.getD k [])
  widths := d.widths
  checks := d.checks
  demand := d.demand.map (fieldSrc fields)
  table := d.table

/-- The data of one stage whose maps list the pieces of their output chunks. -/
structure CopyStageData where
  /-- The number of hidden bits. -/
  hidden : ℕ
  /-- The pieces of each prepared field, in address order. -/
  fields : List (List Piece)
  /-- The selector maps. -/
  maps : List CopyMapSpec
  /-- The pieces of the received bits of each owner of the preceding stage. -/
  oldOut : List (List Piece)
  deriving DecidableEq, Repr

/-- The recipe of a stage: resolve every field reference. -/
def CopyStageData.recipe (D : CopyStageData) : LocalRecipe where
  hidden := D.hidden
  fields := D.fields.map (fieldSrc D.fields)
  maps := D.maps.map (CopyMapSpec.toSelectorMap D.fields)
  oldOut := D.oldOut.map (fieldSrc D.fields)

end Recipe

namespace BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap PartyTensor SixPartyLayout

/-- The tie ends at a port: a dense tie with the end lying at that port. -/
abbrev TieEnd {p : ℕ} (j : Fin (2 ^ p)) :=
  (e : RefreshTie (Fin (2 ^ p))) × {l : Fin 2 // ![tieSrc e, tieDst e] l = j}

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
  ties : Fin tieCount ≃ TieEnd (finProdFinEquiv.symm v.1).2
  /-- The number of expander directions. -/
  dirCount : ℕ
  /-- The order of the expander directions. -/
  dirs : D ≃ Fin dirCount

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "P" => plan L N
local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "outNum" => output L ports hn nl slots
local notation "next" => L.refresh ports hn nl slots

/-- The record of an external bundle. -/
def bundleKey (side : Fin 2) : Records (ports := ports) (pad := pad) v := .bundle side

/-- The record of an old half-field. -/
def halfKey (side : Fin 2) (k : Fin (2 ^ p)) : Records (ports := ports) (pad := pad) v :=
  .half side k

/-- The record of a tie end. -/
def tieKey (q : TieEnd (finProdFinEquiv.symm v.1).2) : Records (ports := ports) (pad := pad) v :=
  .tie q.1 q.2

/-- The record of an incident expander arc. -/
def arcKey (e : ports.PortArcs (finProdFinEquiv.symm v.1).2) :
    Records (ports := ports) (pad := pad) v :=
  .arc e

/-- The width of the old outgoing half-field at slot `k`. -/
def outHalfWidth (k : Fin (2 ^ p)) : ℕ := (P).width ((here).1, k) (here).2

/-- The width of the old incoming half-field at slot `k`. -/
def inHalfWidth (k : Fin (2 ^ p)) : ℕ :=
  (P).width ((P).base.symm ((here).1, k))
    (((P).arrival ((P).base.symm ((here).1, k))).symm (here).2)

/-- The width of the hidden word: all old outgoing, then all old incoming half-fields. -/
def hiddenWidth : ℕ :=
  ∑ k, outHalfWidth L N ports hn nl slots v k + ∑ k, inHalfWidth L N ports hn nl slots v k

/-- The hidden word of a refresh stage: the old outgoing half-fields in slot order, then the old
incoming ones. -/
def hiddenWord : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v ≃
    BitString (hiddenWidth L N ports hn nl slots v) :=
  ((sliceFields (outHalfWidth L N ports hn nl slots v)).symm.prodCongr
    (sliceFields (inHalfWidth L N ports hn nl slots v)).symm).trans (Fin.appendEquiv _ _)

/-- The hidden bits of an old half-field: outgoing for side `0`, incoming otherwise. -/
def halfPiece (side : Fin 2) (k : Fin (2 ^ p)) : Piece :=
  if side = 0 then
    .hid (Packing.offset (outHalfWidth L N ports hn nl slots v) id k)
      (outHalfWidth L N ports hn nl slots v k)
  else
    .hid (∑ k, outHalfWidth L N ports hn nl slots v k +
        Packing.offset (inHalfWidth L N ports hn nl slots v) id k)
      (inHalfWidth L N ports hn nl slots v k)

variable (term : (plan L N).PortTerm (G := ports) (K := K))

/-- The width of each restored dart, as in the selected refresh network. -/
def restoredWidth (e : Arc (n * 2 ^ p) d₀ r) : ℕ :=
  (P).slotWidth term.width ((outNum).edges.symm e)

/-- The received bits of an oriented half-wire of this position. -/
def recvPiece (s : Fin d₀ ⊕ Fin d₀) : Piece :=
  .recv (Packing.offset (levelRecWidth next v (restoredWidth L N ports hn nl slots term)) id
      (finSumFinEquiv s))
    (levelRecWidth next v (restoredWidth L N ports hn nl slots term) (finSumFinEquiv s))

/-- The received offset of an oriented half-wire of this position. -/
def recvOffset (s : Fin d₀ ⊕ Fin d₀) : ℕ :=
  Packing.offset (levelRecWidth next v (restoredWidth L N ports hn nl slots term)) id
    (finSumFinEquiv s)

/-- The oriented half-wire of the outgoing external bundle. -/
def outSide : Fin d₀ ⊕ Fin d₀ := .inl ((outNum).edges (here, .inl ())).1.2

/-- The oriented half-wire of the incoming external bundle. -/
def incSide : Fin d₀ ⊕ Fin d₀ :=
  .inr ((next).route ((outNum).edges ((P).base.symm (here), .inl ()))).1.2

/-- The oriented half-wire of an incident expander arc. -/
def arcSide (e : ports.PortArcs (finProdFinEquiv.symm v.1).2) : Fin d₀ ⊕ Fin d₀ :=
  if e.val.1 = (finProdFinEquiv.symm v.1).2 then
    .inl ((outNum).edges (BundlePlan.internalArc (pad := pad) (here).1 e.val)).1.2
  else .inr ((next).route ((outNum).edges
    (BundlePlan.internalArc (pad := pad) (here).1 e.val))).1.2

/-- The field of a tie end: an old half-field at its source end, a segment of an external
bundle at its destination end. -/
def tiePiece : TieEnd (finProdFinEquiv.symm v.1).2 → Piece
  | ⟨(t, j, k), l⟩ =>
    if l.val = 0 then
      if t = 0 then halfPiece L N ports hn nl slots v 0 k
      else halfPiece L N ports hn nl slots v 1 k
    else if t = 0 then
      .recv (recvOffset L N ports hn nl slots v term (outSide L ports hn nl slots v) +
          Packing.offset ((P).width (here)) id j) ((P).width (here) j)
    else
      .recv (recvOffset L N ports hn nl slots v term (incSide L N ports hn nl slots v) +
          Packing.offset ((P).width ((P).base.symm (here))) id
            (((P).arrival ((P).base.symm (here))).symm j))
        ((P).width ((P).base.symm (here)) (((P).arrival ((P).base.symm (here))).symm j))

/-- The pieces of the prepared field of each immediate record. -/
def recordPieces : Records (ports := ports) (pad := pad) v → List Piece
  | .localMap => []
  | .bundle side => [recvPiece L N ports hn nl slots v term
      (if side = 0 then outSide L ports hn nl slots v else incSide L N ports hn nl slots v)]
  | .half side k => [halfPiece L N ports hn nl slots v side k]
  | .restored side slot =>
    [recvPiece L N ports hn nl slots v term
      (if side = 0 then .inl (slots slot) else .inr (slots slot))]
  | .tie e l => [tiePiece L N ports hn nl slots v term ⟨e, l⟩]
  | .arc e =>
    [recvPiece L N ports hn nl slots v term (arcSide L ports hn nl slots v e)]

variable (O : RefreshOrders ports pad v)

/-- The pieces of all prepared fields, in address order. -/
def refreshFields : List (List Piece) :=
  List.ofFn fun i => recordPieces L N ports hn nl slots v term (O.order.symm i)

local notation "T" => BundlePlan.PortTerm.template term
  (Prod.fst (Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v))

/-- The output chunk of copy `i`: the `i`-th slice of every padded tie end, in tie order. -/
def demandPieces (i : ℕ) : List Piece :=
  (List.ofFn fun q : Fin O.tieCount =>
    [.slice [(O.order (tieKey ports v (O.ties q))).val] (i * (T).base (O.ties q).1)
        ((T).base (O.ties q).1),
      .zero ((T).base (O.ties q).1 - ((P).blockWidth (here).1 (O.ties q).1 -
        i * (T).base (O.ties q).1))]).flatten

/-- The width of a key of selector `sel`: its supply slices in incident order, then its demand
in tie order. -/
def keyWidth (sel : Fin (T).table.count) : ℕ :=
  (∑ k : Fin O.incCount, (T).table.width sel (O.inc k).val) +
    ∑ q : Fin O.tieCount, (T).base (O.ties q).1

/-- The port parameter with selector `sel` and key `t`. -/
def decodeKey (sel : Fin (T).table.count)
    (t : Fin (2 ^ keyWidth L N ports hn nl slots v term O sel)) :
    (T).table.PortParameter :=
  let w := (Fin.appendEquiv _ _).symm
    ((BitString.equivFin (keyWidth L N ports hn nl slots v term O sel)).symm t)
  ⟨sel, (here).2,
    fun e l => Equiv.piCongrLeft (fun s : TieEnd (finProdFinEquiv.symm v.1).2 =>
      BitString ((T).base s.1)) O.ties
      (sliceFields (fun q => (T).base (O.ties q).1) w.2) ⟨e, l⟩,
    Equiv.piCongrLeft (fun e : ports.PortArcs (finProdFinEquiv.symm v.1).2 =>
      BitString ((T).table.width sel e.val)) O.inc
      (sliceFields (fun k => (T).table.width sel (O.inc k).val) w.1)⟩

/-- The width rows of all arcs, with their announced payloads, without repetitions. -/
def refreshChecks : List (List ℕ × ℕ) :=
  ((List.finRange (2 ^ p)).flatMap fun a => List.ofFn fun d : Fin O.dirCount =>
    (List.ofFn fun sel => (T).table.width sel (a, O.dirs.symm d),
      (T).payload (a, O.dirs.symm d))).dedup

variable {k : ℕ} {scalar : Fin k → K}
  (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)

/-- The selector map of the grouped port map. -/
def mapSpec : CopyMapSpec where
  copies := (T).copies
  headerBits := (T).headerWidth
  selectors := (T).table.count
  anchor := (O.inc.symm ⟨((here).2, (T).anchor), Or.inl rfl⟩).val
  supply := List.ofFn fun i => (O.order (arcKey ports v (O.inc i))).val
  widths := List.ofFn fun i => List.ofFn fun sel => (T).table.width sel (O.inc i).val
  checks := refreshChecks L N ports hn nl slots v term O
  demand := (List.range (T).copies).map (demandPieces L N ports hn nl slots v term O)
  table := List.ofFn fun sel => List.ofFn fun t =>
    (bank.number () (decodeKey L N ports hn nl slots v term O sel t)).val

/-- The stage data of a refresh stage at one restored position. -/
def refreshData : CopyStageData where
  hidden := hiddenWidth L N ports hn nl slots v
  fields := refreshFields L N ports hn nl slots v term O
  maps := [mapSpec L N ports hn nl slots v term O bank]
  oldOut := [[.hid 0 (hiddenWidth L N ports hn nl slots v)]]

end BinaryLane.RefreshNumbering

end Cslib.Circuits.Frontier.ShrinkPacking
