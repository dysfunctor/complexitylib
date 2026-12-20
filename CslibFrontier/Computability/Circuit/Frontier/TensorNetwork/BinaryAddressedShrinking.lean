/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.AddressedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalRecords

/-!
# Typed map and field reads of one selected shrinking term

A party operation has separate keys for its selected scalar, exterior word,
and supply words. The two orientations of the old half-wires and every
absorbed field are read at their specific keys before evaluating the maps.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

/-- The numbered half-wire key of an old tensor in this relocation fiber. -/
def halfKey (u : {u // step.place u = v}) (slot : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    step.Records v := .inr (.inl (u, slot))

/-- Keys for a party operation and its typed argument words. -/
def partyKey (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (key : PartyRecord step.layout m.party) : step.Records v :=
  .inr (.inr ⟨⟨m.party, m.motif, key⟩, m.roleSite_eq⟩)

/-- The absorbed wire is read at its source party's actual field address. -/
def absorbedKey (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v))
    (e : Private step.layout a.val.2) : step.Records v :=
  .inr (.inr ⟨⟨supplySrc e.val, a.val.1, .inr (.inr (.inr ⟨e.val, rfl, e.property.1⟩))⟩,
    (congrArg (step.geometry.roleSite step.layout a.val.1) e.property.2).trans a.property⟩)

/-- The corresponding numbered source slot, or the numbered arrival slot. -/
def incidentSlotKey (e : step.geometry.IncidentSlots (first := step.layout) (out := out)
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) (step.outputNumbering.nodes.symm v)) :
    step.Records v :=
  let arc := step.outputNumbering.edges e.val
  let ((_, source), _) := arc
  let ((_, target), _) := B.route arc
  .inl (if BinaryLane.site arc = v then .inl source else .inr target)

variable {K : Type} [CommSemiring K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))

/-- Read each independent old half-field at the actual numbered owner and slot. -/
def addressedHalves (reads : ContractionReads (step.Records v) K)
    (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v)) :
    step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v) :=
  fun u =>
    let owner := (step.fiberEquiv v).symm u
    ⟨fun e => reads.field (step.halfKey v owner (.inl e)) _ ((a u).1 e),
      fun e => reads.field (step.halfKey v owner (.inr e)) _ ((a u).2 e)⟩

/-- Route each absorbed field to its source address without changing its width. -/
def addressedPrivate (reads : ContractionReads (step.Records v) K)
    (y : step.geometry.LocalPrivateFields step.layout term.width
      (step.outputNumbering.nodes.symm v)) :
    step.geometry.LocalPrivateFields step.layout term.width (step.outputNumbering.nodes.symm v) :=
  fun a e => reads.field (step.absorbedKey v a e) _ (y a e)

/-- Read the old exterior argument at this party's demand key. -/
def demandWord (reads : ContractionReads (step.Records v) K)
    (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    BitString (targetWidth (term.order.demandAt (step.inputNetwork N).width m.motif) m.party) :=
  let x := extendArgs a
  reads.field (step.partyKey v m (.inr (.inl ()))) _
    (term.order.fieldsAt (step.inputNetwork N).width
      (srcField x) (dstField x) m.motif m.party)

/-- Read each exact-width supply word at its party argument key. -/
def supplyWords (reads : ContractionReads (step.Records v) K)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (supply : SourceFields (term.width m.motif) m.party) :
    SourceFields (term.width m.motif) m.party :=
  fun e => reads.field (step.partyKey v m (.inr (.inr (.inl e)))) _ (supply e)

/-- The installed party map uses the addressed demand, supply, and scalar reads. -/
def addressedMap (reads : ContractionReads (step.Records v) K)
    (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (supply : SourceFields (term.width m.motif) m.party) : K :=
  reads.scalar (step.partyKey v m (.inl ())) (term.entry m.motif m.party
    (step.demandWord v N term reads a m) (step.supplyWords v N term reads m supply))

open scoped Classical in
/-- Evaluate the packed coefficient with the actual typed keys for all its local argument reads. -/
noncomputable def addressedTerm :
    AddressedEvaluation N (step.outputNumbering.network term.network) step.place step.Records where
  read v old reads bits :=
    letI := fiberEnumeration (G := step.geometry) (w := (step.inputNetwork N).width) step.layout
      (step.outputNumbering.nodes.symm v)
    ∑ a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
        (step.outputNumbering.nodes.symm v),
      ∑ y : step.geometry.LocalPrivateFields step.layout term.width
        (step.outputNumbering.nodes.symm v),
      (∏ u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v},
          old ((step.fiberEquiv v).symm u)
            (step.originalArguments N v u (step.addressedHalves v N reads a u))) *
        ∏ m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v),
          step.addressedMap v N term reads (step.addressedHalves v N reads a) m
            (step.geometry.localMapInput term.width term.kept_pos
              (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) _
              (fun e => reads.field (step.incidentSlotKey v e) _
                (step.packedArguments term v bits e))
              (step.addressedPrivate v N term reads y) m)
  correct v bits := (step.termEvaluation N term).correct v bits

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
