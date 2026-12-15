/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkData
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLaneNumbering
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource

/-!
# The records of a shrinking stage under lane translation

Translating the remaining lane of a numbered output position by `t` translates the input lanes of
its fiber by the embedding of `t` into the input lane, which leaves the consumed mask, slot and
tag bits unchanged. The two numberings of a shrinking step commute with these translations, so
the fiber, the local sites, the local maps, the private words and the immediate records of a
position correspond to those of the translated position, and every record key read by the stage
data of a position corresponds to the key of the translated position.

## Main definitions

* `BinaryLane.shiftNum`: translation of the lane of a numbered position or arc.
* `BinaryLane.shrinkLaneEmbed`: a remaining lane as an input lane of a shrinking level.
* `ShrinkVertexStep.fiberShift`, `ShrinkVertexStep.localSiteShift`,
  `ShrinkVertexStep.localMapShift`, `ShrinkVertexStep.privShift`, `ShrinkVertexStep.recordsShift`:
  the correspondences at a position and its translate.

## Main results

* `ShrinkVertexStep.place_shiftNum`: the vertex placement commutes with translation.
* `ShrinkVertexStep.outputEdges_shiftSlot`, `Level.halfArc_shiftNum`: the output numbering and the
  half-wires of a position commute with translation.
* `ShrinkVertexStep.partyKey_shiftNum`, `ShrinkVertexStep.incidentSlotKey_shiftNum`,
  `ShrinkVertexStep.cdHalfKey_shiftNum`, `ShrinkVertexStep.abHalfKey_shiftNum`: the record keys of
  the stage data correspond.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout BitString

/-! ### Translation of numbered positions and arcs -/

/-- Translate the lane of a numbered position or arc. -/
def shiftNum {α : Type} {bits : ℕ} (t : BitString bits) (v : α × BitString bits) :
    α × BitString bits :=
  (v.1, v.2 + t)

theorem shiftNum_injective {α : Type} {bits : ℕ} (t : BitString bits) :
    Function.Injective (shiftNum (α := α) t) := by
  rintro ⟨a, g⟩ ⟨b, h⟩ e
  simp only [shiftNum, Prod.mk.injEq, add_left_inj] at e
  obtain ⟨rfl, rfl⟩ := e
  rfl

theorem site_shiftNum {n d r : ℕ} (t : BitString r) (a : Arc n d r) :
    site (shiftNum t a) = shiftNum t (site a) :=
  rfl

/-- The routing of a level commutes with translation. -/
theorem Level.route_shiftNum {n d r : ℕ} (L : Level n d r) (t : BitString r) (a : Arc n d r) :
    L.route (shiftNum t a) = shiftNum t (L.route a) := by
  obtain ⟨b, g⟩ := a
  change (L.base b, g + t + L.shift b) = (L.base b, g + L.shift b + t)
  rw [add_right_comm]

/-- The half-wires of a translated position are the translated half-wires. -/
theorem Level.halfArc_shiftNum {n d r : ℕ} (L : Level n d r) (t : BitString r)
    (v : NumberedPosition n r) (s : Fin d ⊕ Fin d) :
    L.halfArc (shiftNum t v) s = shiftNum t (L.halfArc v s) := by
  rcases s with i | i
  · rfl
  · apply L.route.injective
    change L.route (L.route.symm _) = L.route (shiftNum t (L.route.symm _))
    rw [L.route_shiftNum, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

/-- The received widths of a translated position, from the translated widths. -/
theorem levelRecWidth_shiftNum {n d r : ℕ} (L : Level n d r) (t : BitString r)
    (v : NumberedPosition n r) (w w' : Arc n d r → ℕ)
    (h : ∀ s, w' (shiftNum t (L.halfArc v s)) = w (L.halfArc v s)) :
    levelRecWidth L (shiftNum t v) w' = levelRecWidth L v w := by
  funext i
  unfold levelRecWidth
  rw [L.halfArc_shiftNum]
  exact h _

/-- A remaining lane as an input lane of a shrinking level, with zero mask, slot and tag bits. -/
def shrinkLaneEmbed (j r : ℕ) (t : BitString r) : BitString (shrinkBits j r) :=
  Fin.append 0 (Fin.append 0 (Fin.append 0 t))

/-- Adding an embedded remaining lane translates only the remaining lane of the split. -/
theorem readShrinkLane_add_embed {j r : ℕ} (t : BitString r) (g : BitString (shrinkBits j r)) :
    readShrinkLane j r (g + shrinkLaneEmbed j r t) =
      ((readShrinkLane j r g).1, (readShrinkLane j r g).2.1, (readShrinkLane j r g).2.2.1,
        (readShrinkLane j r g).2.2.2 + t) := by
  have hf {a b : ℕ} (x y : BitString (a + b)) : fstBits (x + y) = fstBits x + fstBits y := rfl
  have hs {a b : ℕ} (x y : BitString (a + b)) : sndBits (x + y) = sndBits x + sndBits y := rfl
  change (fstBits (g + shrinkLaneEmbed j r t),
      BitString.equivFin j (fstBits (sndBits (g + shrinkLaneEmbed j r t))),
      tagVector (tagBits (2 ^ j)) (fstBits (sndBits (sndBits (g + shrinkLaneEmbed j r t)))),
      sndBits (sndBits (sndBits (g + shrinkLaneEmbed j r t)))) =
    (fstBits g, BitString.equivFin j (fstBits (sndBits g)),
      tagVector (tagBits (2 ^ j)) (fstBits (sndBits (sndBits g))),
      sndBits (sndBits (sndBits g)) + t)
  simp only [hf, hs, shrinkLaneEmbed, fstBits_append, sndBits_append, add_zero]

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)

local notation "embed" => shrinkLaneEmbed j r t
local notation "input" => inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute

/-! ### The two numberings -/

theorem inputNodes_shiftNum (u : Fin n × BitString (shrinkBits j r)) :
    (input).nodes (shiftNum embed u) = shiftOld t ((input).nodes u) := by
  obtain ⟨a, g⟩ := u
  change (a, readShrinkLane j r (g + embed)) = _
  rw [readShrinkLane_add_embed]
  rfl

theorem inputEdges_shiftNum (a : Arc n (2 ^ j) (shrinkBits j r)) :
    (input).edges (shiftNum embed a) = shiftDart t ((input).edges a) := by
  obtain ⟨a, g⟩ := a
  change (a, readShrinkLane j r (g + embed)) = _
  rw [readShrinkLane_add_embed]
  rfl

theorem inputEdges_symm_shiftDart
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    (input).edges.symm (shiftDart t e) = shiftNum embed ((input).edges.symm e) := by
  apply (input).edges.injective
  rw [Equiv.apply_symm_apply, inputEdges_shiftNum, Equiv.apply_symm_apply]

/-- The physical position of a translated numbered output position. -/
theorem here_shiftNum (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    step.outputNumbering.nodes.symm (shiftNum t v) =
      shiftPosition t (step.outputNumbering.nodes.symm v) :=
  rfl

theorem outputNodes_shiftPosition
    (p : Position (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r)) :
    step.outputNumbering.nodes (shiftPosition t p) = shiftNum t (step.outputNumbering.nodes p) := by
  obtain ⟨x, k, g⟩ := p
  rfl

/-- **The vertex placement commutes with translation.** -/
theorem place_shiftNum (u : Fin n × BitString (shrinkBits j r)) :
    step.place (shiftNum embed u) = shiftNum t (step.place u) := by
  unfold place
  rw [inputNodes_shiftNum, relocate_laneShift _ step.commute, outputNodes_shiftPosition]

/-- The output numbering commutes with translation. -/
theorem outputEdges_shiftSlot (a : step.geometry.PaddedSlot step.layout out) :
    step.outputNumbering.edges (step.geometry.shiftSlot t a) =
      shiftNum t (step.outputNumbering.edges a) := by
  let _ := step.geometry.compactIdentifierOrder supplyNumbers step.layout out (Nat.two_pow_pos j)
  have h := step.geometry.relativeSlots_shift step.commute step.layout true
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))) t a
  change GeometryNumbering.darts _ (baseCoordinates (step.geometry.relativeSlots step.commute
      step.layout true _ (step.geometry.shiftSlot t a))) =
    shiftNum t (GeometryNumbering.darts _ (baseCoordinates (step.geometry.relativeSlots
      step.commute step.layout true _ a)))
  rw [h]
  generalize step.geometry.relativeSlots _ _ _ _ a = p
  obtain ⟨⟨x, k, g⟩, i⟩ := p
  rfl

/-! ### The correspondences at a position and its translate -/

variable (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

local notation "here" => step.outputNumbering.nodes.symm v
local notation "here'" => step.outputNumbering.nodes.symm (shiftNum t v)

/-- The fiber of a position and the fiber of its translate. -/
def fiberShift : {u // step.place u = v} ≃ {u // step.place u = shiftNum t v} :=
  Equiv.subtypeEquiv ((Equiv.refl _).prodCongr (Equiv.addRight embed)) fun u => by
    change _ ↔ step.place (shiftNum embed u) = _
    rw [step.place_shiftNum]
    exact (shiftNum_injective t).eq_iff.symm

theorem fiberShift_val (u : {u // step.place u = v}) :
    (step.fiberShift t v u).val = shiftNum embed u.val :=
  rfl

theorem fiberEquiv_fiberShift (u : {u // step.place u = v}) :
    (step.fiberEquiv (shiftNum t v) (step.fiberShift t v u)).val =
      shiftOld t (step.fiberEquiv v u).val :=
  step.inputNodes_shiftNum t u.val

/-- The local sites of a position and of its translate. -/
def localSiteShift : step.geometry.LocalSite step.layout here ≃
    step.geometry.LocalSite step.layout here' :=
  Equiv.subtypeEquiv ((step.geometry.motifShift t).prodCongr (Equiv.refl Site)) fun a => by
    rw [here_shiftNum]
    change _ ↔ step.geometry.roleSite _ (step.geometry.shiftMotif t a.1) a.2 = _
    rw [roleSite_laneShift _ step.commute]
    exact (shiftPosition_injective t).eq_iff.symm

theorem localSiteShift_val (a : step.geometry.LocalSite step.layout here) :
    (step.localSiteShift t v a).val = (step.geometry.shiftMotif t a.val.1, a.val.2) :=
  rfl

/-- The local maps of a position and of its translate. -/
def localMapShift : step.geometry.LocalMap step.layout here ≃
    step.geometry.LocalMap step.layout here' where
  toFun m := ⟨step.localSiteShift t v m.1, m.2⟩
  invFun m := ⟨(step.localSiteShift t v).symm m.1, m.2⟩
  left_inv m := Sigma.ext ((step.localSiteShift t v).symm_apply_apply m.1) HEq.rfl
  right_inv m := Sigma.ext ((step.localSiteShift t v).apply_symm_apply m.1) HEq.rfl

theorem localMapShift_motif (m : step.geometry.LocalMap step.layout here) :
    (step.localMapShift t v m).motif = step.geometry.shiftMotif t m.motif :=
  rfl

theorem localMapShift_party (m : step.geometry.LocalMap step.layout here) :
    (step.localMapShift t v m).party = m.party :=
  rfl

/-- The private supply words of a position and of its translate. -/
def privShift :
    ((a : step.geometry.LocalSite step.layout here) × Private step.layout a.val.2) ≃
      ((a : step.geometry.LocalSite step.layout here') × Private step.layout a.val.2) where
  toFun x := ⟨step.localSiteShift t v x.1, x.2⟩
  invFun x := ⟨(step.localSiteShift t v).symm x.1, x.2⟩
  left_inv x := Sigma.ext ((step.localSiteShift t v).symm_apply_apply x.1) HEq.rfl
  right_inv x := Sigma.ext ((step.localSiteShift t v).apply_symm_apply x.1) HEq.rfl

/-- The immediate records of a position and of its translate. -/
def recordsShift : step.Records v ≃ step.Records (shiftNum t v) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr ((step.fiberShift t v).prodCongr (Equiv.refl _))
    (Equiv.subtypeEquiv (Equiv.sigmaCongrRight fun _ =>
      (step.geometry.motifShift t).prodCongr (Equiv.refl _)) fun a => by
        rw [here_shiftNum]
        obtain ⟨p, m, k⟩ := a
        change _ ↔ step.geometry.recordSite _ _ ⟨p, step.geometry.shiftMotif t m, k⟩ = _
        rw [recordSite_laneShift _ step.commute]
        exact (shiftPosition_injective t).eq_iff.symm))

/-! ### The record keys -/

theorem partyKey_shiftNum (m : step.geometry.LocalMap step.layout here)
    (key : PartyRecord step.layout m.party) :
    step.partyKey (shiftNum t v) (step.localMapShift t v m) key =
      step.recordsShift t v (step.partyKey v m key) :=
  rfl

theorem halfKey_shiftNum (u : {u // step.place u = v})
    (u' : {u // step.place u = shiftNum t v}) (hu : u'.val = shiftNum embed u.val)
    {s s' : Fin (2 ^ j) ⊕ Fin (2 ^ j)} (hs : s' = s) :
    step.halfKey (shiftNum t v) u' s' = step.recordsShift t v (step.halfKey v u s) := by
  obtain rfl : u' = step.fiberShift t v u := Subtype.ext hu
  subst hs
  rfl

/-- The departure or arrival key of a translated incident slot. -/
theorem incidentSlotKey_shiftNum
    (a : step.geometry.IncidentSlots (first := step.layout) (out := out)
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))) here)
    (a' : step.geometry.IncidentSlots (first := step.layout) (out := out)
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))) here')
    (ha : a'.val = step.geometry.shiftSlot t a.val) :
    step.incidentSlotKey (shiftNum t v) a' = step.recordsShift t v (step.incidentSlotKey v a) := by
  unfold incidentSlotKey
  rw [ha, outputEdges_shiftSlot]
  generalize step.outputNumbering.edges a.val = arc
  obtain ⟨⟨x, src⟩, g⟩ := arc
  have hr := B.route_shiftNum t ((x, src), g)
  dsimp only
  generalize B.route ((x, src), g) = z at hr ⊢
  obtain ⟨⟨y, tgt⟩, g'⟩ := z
  rw [hr]
  change Sum.inl (if site (shiftNum t ((x, src), g)) = shiftNum t v then _ else _) =
    Sum.inl (if site ((x, src), g) = v then _ else _)
  rw [site_shiftNum]
  simp only [(shiftNum_injective t).eq_iff]
  rfl

theorem orientedHalfKey_congr {e₁ e₂ : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j)} (he : e₁ = e₂) (incoming : Bool)
    (o₁ : step.geometry.relocate step.layout (oldPosition e₁) = here)
    (o₂ : step.geometry.relocate step.layout (oldPosition e₂) = here) :
    step.orientedHalfKey v e₁ incoming o₁ = step.orientedHalfKey v e₂ incoming o₂ := by
  subst he
  rfl

/-- The record of a translated oriented old dart. -/
theorem orientedHalfKey_shiftNum
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) (incoming : Bool)
    (o : step.geometry.relocate step.layout (oldPosition e) = here)
    (o' : step.geometry.relocate step.layout (oldPosition (shiftDart t e)) = here') :
    step.orientedHalfKey (shiftNum t v) (shiftDart t e) incoming o' =
      step.recordsShift t v (step.orientedHalfKey v e incoming o) := by
  unfold orientedHalfKey
  dsimp only
  apply step.halfKey_shiftNum
  · change site ((input).edges.symm (shiftDart t e)) = _
    rw [inputEdges_symm_shiftDart]
    rfl
  · change (if incoming then Sum.inr (arcSlot ((input).edges.symm (shiftDart t e))) else
      Sum.inl (arcSlot ((input).edges.symm (shiftDart t e)))) = _
    rw [inputEdges_symm_shiftDart]
    rfl

/-- The CD demand key of a translated map. -/
theorem cdHalfKey_shiftNum (m : step.geometry.LocalMap step.layout here) (atC : Bool)
    (partyEq : m.party = cdParty atC)
    (partyEq' : (step.localMapShift t v m).party = cdParty atC) :
    step.cdHalfKey (shiftNum t v) (step.localMapShift t v m) atC partyEq' =
      step.recordsShift t v (step.cdHalfKey v m atC partyEq) := by
  have he : step.cdEndpoint (shiftNum t v) (step.localMapShift t v m) atC =
      shiftNum embed (step.cdEndpoint v m atC) := by
    change (input).edges.symm (step.geometry.cdDart (step.geometry.shiftMotif t m.motif) atC) =
      shiftNum embed ((input).edges.symm (step.geometry.cdDart m.motif atC))
    rw [cdDart_laneShift _ step.commute, inputEdges_symm_shiftDart]
  unfold cdHalfKey
  dsimp only
  apply step.halfKey_shiftNum
  · change site (step.cdEndpoint (shiftNum t v) (step.localMapShift t v m) atC) = _
    rw [he]
    rfl
  · rw [localMapShift_motif, cdIncoming_laneShift, he]
    rfl

/-- The AB demand keys of a translated map, in the relative bundle order. -/
theorem abHalfKey_shiftNum {K : Type} [Field K] {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (horder : term.order = relativeBundleOrder step.geometry)
    (horder' : term'.order = relativeBundleOrder step.geometry)
    (m : step.geometry.LocalMap step.layout here) (outgoing : Bool)
    (partyEq : m.party = abParty outgoing)
    (partyEq' : (step.localMapShift t v m).party = abParty outgoing) (i : Fin (quarter (2 ^ j))) :
    step.abHalfKey (shiftNum t v) N' term' (step.localMapShift t v m) outgoing partyEq' i =
      step.recordsShift t v (step.abHalfKey v N term m outgoing partyEq i) := by
  have he : term'.order.abDart (step.localMapShift t v m).motif outgoing i =
      shiftDart t (term.order.abDart m.motif outgoing i) := by
    rw [horder, horder', localMapShift_motif, abDart_laneShift _ step.commute]
  unfold abHalfKey
  refine (step.orientedHalfKey_congr (shiftNum t v) he _ _ (he ▸ ?_)).trans
    (step.orientedHalfKey_shiftNum t v _ _ ?_ _)
  · rw [term'.order.abDart_owner, ← partyEq', (step.localMapShift t v m).roleSite_eq]
  · rw [term.order.abDart_owner, ← partyEq, m.roleSite_eq]

end ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
