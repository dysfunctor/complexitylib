/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryAddressedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNetworkTerms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTerminalJobFrame

/-!
# Prepare a selected shrinking summand from its fixed hidden assignment

The same independent old half-wires and absorbed supply fields supply the
original factors and maps. Assemble the native padded demand and the exact
selector and payload words at the actual addresses of the selected grid.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open BitString (zmodEquivFin)
open Finset Geometry SixPartyLayout Compressor

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

/-- The exact pair of hidden choices summed at this selected packed tensor. -/
abbrev PreparedHidden :=
  step.geometry.FiberArgs (step.inputNetwork N).width step.layout
    (step.outputNumbering.nodes.symm v) ×
  step.geometry.LocalPrivateFields step.layout term.width (step.outputNumbering.nodes.symm v)

/-- The actual supply tuple of a party map on the fixed hidden and shared words. -/
def preparedMapSupply (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    SourceFields (term.width m.motif) m.party :=
  step.geometry.localMapInput term.width term.kept_pos (cyclicTag (zmodEquivFin (tagBits (2 ^ j))))
    _ (step.packedArguments term v bits) h.2 m

variable (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- Produce the source word at the actual immediate record of the selected packed position. -/
def prepareWord (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    step.Records v → Option PreparedWord
  | .inl (.inl slot) => some ⟨_, bits ((v.1, slot), v.2)⟩
  | .inl (.inr slot) => some ⟨_, bits (B.route.symm ((v.1, slot), v.2))⟩
  | .inr (.inl (u, .inl slot)) => some ⟨_, (h.1 (step.fiberEquiv v u)).1 slot⟩
  | .inr (.inl (u, .inr slot)) => some ⟨_, (h.1 (step.fiberEquiv v u)).2 slot⟩
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => none
  | .inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩) =>
    let map : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    let x := step.demandWord v N term (ContractionReads.actual _ _) h.1 map
    let old := term.order.demandAt (step.inputNetwork N).width m
    some ⟨_, S.frameTarget (u := gridCopies old S.resolution S.power) old (grid.direction m) p x⟩
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inl e))⟩, owner⟩) =>
    let map : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    let words : SourceFields (grid.choice m).width p :=
      cast (congrArg (fun w => SourceFields w p) (grid.width_eq m))
        (step.preparedMapSupply N term v h bits map)
    some ⟨_, words e⟩
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inr e))⟩, owner⟩) =>
    some ⟨_, h.2 ⟨(m, SixPartyLayout.site step.layout p), owner⟩
      ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩

/-- The prepared demand record carries precisely the selected native padded word. -/
theorem prepareWord_demand (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    step.prepareWord N term v S grid h bits (step.partyKey v m (.inr (.inl ()))) =
      some ⟨_, S.frameTarget
        (u := gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif)
          S.resolution S.power) (term.order.demandAt (step.inputNetwork N).width m.motif)
        (grid.direction m.motif) m.party
        (step.demandWord v N term (ContractionReads.actual _ _) h.1 m)⟩ := by
  obtain ⟨⟨⟨motif, site⟩, hs⟩, ⟨p, hp⟩⟩ := m
  change SixPartyLayout.site step.layout p = site at hp
  subst site
  rfl

/-- A prepared supply record carries the selected header and payload at its actual width. -/
theorem prepareWord_mapSupply (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (e : Incident m.party) :
    let words : SourceFields (grid.choice m.motif).width m.party :=
      cast (congrArg (fun w => SourceFields w m.party) (grid.width_eq m.motif))
        (step.preparedMapSupply N term v h bits m)
    step.prepareWord N term v S grid h bits (step.partyKey v m (.inr (.inr (.inl e)))) =
      some ⟨_, words e⟩ := by
  obtain ⟨⟨⟨motif, site⟩, hs⟩, ⟨p, hp⟩⟩ := m
  change SixPartyLayout.site step.layout p = site at hp
  subst site
  rfl

/-- The original factor for the actual numbered vertex in the selected fiber. -/
def preparedOldFactor
    (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v)) (u : {u // step.place u = v}) : K :=
  let q := step.fiberEquiv v u
  N.tensor u.val (step.originalArguments N v q (a q))

/-- The installed party map evaluated on the fixed prepared choice. -/
def preparedMapFactor (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) : K :=
  step.addressedMap v N term (ContractionReads.actual _ _) h.1 m
    (step.preparedMapSupply N term v h bits m)

/-- The scalar table of the actual admitted party map. -/
def preparedMapParameters
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    LocalMapParameters K :=
  ⟨gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif) S.resolution S.power,
    S.PartyParameters (grid.direction m.motif), S.scalar (grid.direction m.motif)⟩

/-- Decode parameters using the same demand and supply words as the selected party map. -/
def preparedMapLabels (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    Option (Fin (step.preparedMapParameters N term v S grid m).copies →
      (step.preparedMapParameters N term v S grid m).Parameter) :=
  S.partyEntryLabels (term.order.demandAt (step.inputNetwork N).width m.motif)
    (grid.direction m.motif) (grid.choice m.motif).val m.party
    (step.demandWord v N term (ContractionReads.actual _ _) h.1 m)
    (cast (congrArg (fun w => SourceFields w m.party) (grid.width_eq m.motif))
      (step.preparedMapSupply N term v h bits m))

/-- The addressed map evaluates exactly the scalar list decoded from its own arguments. -/
theorem preparedMapLabels_correct (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    step.preparedMapFactor N term v h bits m =
      (step.preparedMapParameters N term v S grid m).value
        (step.preparedMapLabels N term v S grid h bits m) := by
  unfold preparedMapFactor addressedMap
  change term.entry m.motif m.party _ (step.preparedMapSupply N term v h bits m) = _
  rw [grid.entry_eq]
  rfl

private theorem tensor_eq_preparedNested
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    let First := step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v)
    let Second := step.geometry.LocalPrivateFields step.layout term.width
      (step.outputNumbering.nodes.symm v)
    let Map := step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)
    letI := Fintype.ofFinite First
    letI := Fintype.ofFinite Second
    letI := Fintype.ofFinite Map
    letI := Fintype.ofFinite {u // step.place u = v}
    (step.outputNumbering.network term.network).tensor v bits =
      ∑ a : First, ∑ y : Second,
        (∏ u : {u // step.place u = v}, step.preparedOldFactor N v a u) *
          ∏ m : Map, step.preparedMapFactor N term v (a, y) bits m := by
  classical
  let physical := step.outputNumbering.nodes.symm v
  let w := (step.inputNetwork N).width
  let First := step.geometry.FiberArgs w step.layout physical
  let Second := step.geometry.LocalPrivateFields step.layout term.width physical
  let Map := step.geometry.LocalMap step.layout physical
  let Fiber := {u // step.geometry.relocate step.layout u = physical}
  let prior (a : First) (_ : Second) (q : Fiber) :=
    N.tensor ((step.fiberEquiv v).symm q).val (step.originalArguments N v q (a q))
  let maps (a : First) (y : Second) (m : Map) :=
    step.preparedMapFactor N term v (a, y) bits m
  have tensor : (step.outputNumbering.network term.network).tensor v bits =
      term.evaluateWith physical prior maps :=
    ((step.termEvaluation N term).correct v bits).symm
  refine tensor.trans ?_
  unfold PackedTerm.evaluateWith contractLocalFactors
  let := fiberEnumeration (G := step.geometry) (w := w) step.layout physical
  let : Fintype {u // step.place u = v} := Fintype.ofFinite _
  refine sum_congr (by ext a; simp only [mem_univ]) fun a _ =>
    sum_congr (by ext y; simp only [mem_univ]) fun y _ => ?_
  refine congrArg₂ (· * ·) ?_ (prod_congr (by ext m; simp only [mem_univ]) fun _ _ => rfl)
  exact Fintype.prod_equiv (step.fiberEquiv v).symm (prior a y)
    (step.preparedOldFactor N v a) fun q =>
      congrArg (fun u => N.tensor ((step.fiberEquiv v).symm q).val
        (step.originalArguments N v u (a u))) ((step.fiberEquiv v).apply_symm_apply q).symm

/-- The genuine packed tensor sums the products from these fixed choices. -/
theorem tensor_eq_preparedChoices
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    letI := Fintype.ofFinite (step.PreparedHidden N term v)
    letI := Fintype.ofFinite {u // step.place u = v}
    letI := Fintype.ofFinite
      (step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (step.outputNumbering.network term.network).tensor v bits =
      ∑ h : step.PreparedHidden N term v,
        (∏ u : {u // step.place u = v}, step.preparedOldFactor N v h.1 u) *
          ∏ m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v),
            step.preparedMapFactor N term v h bits m := by
  classical
  let physical := step.outputNumbering.nodes.symm v
  let First := step.geometry.FiberArgs (step.inputNetwork N).width step.layout physical
  let Second := step.geometry.LocalPrivateFields step.layout term.width physical
  let : Fintype First := Fintype.ofFinite _
  let : Fintype Second := Fintype.ofFinite _
  let : Fintype {u // step.place u = v} := Fintype.ofFinite _
  let : Fintype (step.geometry.LocalMap step.layout physical) := Fintype.ofFinite _
  let coeff (h : First × Second) := (∏ u, step.preparedOldFactor N v h.1 u) *
    ∏ m, step.preparedMapFactor N term v h bits m
  exact (step.tensor_eq_preparedNested N term v bits).trans
    ((Fintype.sum_prod_type coeff).symm.trans
      (sum_congr (by ext a; simp only [mem_univ]) fun _ _ => rfl))

/-- Fixing the hidden choice prepares exactly the selected map and original-factor values. -/
noncomputable def preparedTerm :
    PreparedContraction N (step.outputNumbering.network term.network) step.place step.Records where
  Hidden := step.PreparedHidden N term
  hiddenFinite _ := inferInstance
  Map v := step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)
  mapFinite _ := inferInstance
  mapAddress v m := step.partyKey v m (.inl ())
  oldAssignment v h _ u :=
    let phys := step.fiberEquiv v u
    step.originalArguments N v phys (h.1 phys)
  mapValue v h bits m := step.preparedMapFactor N term v h bits m
  mapParameters v := step.preparedMapParameters N term v S grid
  selectParameters v := step.preparedMapLabels N term v S grid
  mapValue_eq v := preparedMapLabels_correct step N term v S grid
  prepare v := step.prepareWord N term v S grid
  correct v := step.tensor_eq_preparedChoices N term v

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
