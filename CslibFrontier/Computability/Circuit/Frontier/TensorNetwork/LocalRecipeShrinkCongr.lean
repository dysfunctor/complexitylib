/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStageLeaves
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridLocality

/-!
# The stage data of a shrinking stage is local

The stage data `ShrinkVertexStep.shrinkStageData` of a selected shrinking summand at a position
reads only a few numbers of the selection:

* the bundle order of the packed term;
* the input widths of the half-wires of the old tensors in the fiber of the position;
* at every motif with a site at the position: its demand and its thick AB widths, its selected
  supply widths, its grid direction and its numerical payload;
* the output widths of the half-wires of the position.

All of them are fixed by the input widths on the demand darts of the motifs with a site at the
position and by the payloads of these motifs: every dart with an end at the position is such a
demand dart (`Geometry.BundleOrder.exists_localMap_demandDart`), and every half-wire of the
position belongs to a slot of such a motif (`ShrinkVertexStep.exists_roleSite_of_halfArc`). So
two selections that agree there have the same stage data at the position, in the same orders and
with the parameters of their maps numbered through their scalars.

## Main results

* `ShrinkVertexStep.exists_roleSite_of_halfArc`: the motif owning the slot of a half-wire of a
  position has a site at the position.
* `ShrinkVertexStep.shrinkStageData_congr`: two selected grid terms in one bundle order whose
  input widths agree on the demand darts of the motifs with a site at a position, and whose
  payloads agree at these motifs, have equal stage data at the position.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Recipe SixPartyLayout

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B)

/-- The motif owning the slot of a half-wire of a position has a site at the position. -/
theorem exists_roleSite_of_halfArc (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (s : Fin out ⊕ Fin out) {e m i}
    (h : step.outputNumbering.edges.symm (B.halfArc v s) = .inl ⟨e, m, i⟩) :
    ∃ site', step.geometry.roleSite step.layout m site' = step.outputNumbering.nodes.symm v := by
  rcases s with i₀ | i₀
  · have h₁ := step.outputNumbering.source_eq
      (step.outputNumbering.edges.symm (B.halfArc v (.inl i₀)))
    rw [Equiv.apply_symm_apply, h] at h₁
    exact ⟨_, (Equiv.eq_symm_apply _).mpr h₁.symm⟩
  · have h₁ := step.outputNumbering.target_eq
      (step.outputNumbering.edges.symm (B.halfArc v (.inr i₀)))
    rw [Equiv.apply_symm_apply, h] at h₁
    exact ⟨_, (Equiv.eq_symm_apply _).mpr (h₁.symm.trans (by
      rw [Function.comp_apply, Level.site_route_halfArc_inr]))⟩

variable [CommSemiring K] {N N' : A.Network K}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {S : ShrinkGrid K} (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (grid' : S.SelectedGridTerm (step.inputNetwork N') term')
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

local notation "here" => step.outputNumbering.nodes.symm v
local notation "wide" => WidthNetwork.width (step.inputNetwork N)
local notation "wide'" => WidthNetwork.width (step.inputNetwork N')

/-- The numbers read by the stage data of two selected grid terms at one position agree. -/
private structure Agree : Prop where
  bundleOrder : term.order = term'.order
  slot : ∀ u : {u // step.geometry.relocate step.layout u = here},
    step.geometry.slotWidth wide u.val = step.geometry.slotWidth wide' u.val
  demand : ∀ a : step.geometry.LocalSite step.layout here,
    term.order.demandAt wide a.val.1 = term'.order.demandAt wide' a.val.1
  abWidths : ∀ a : step.geometry.LocalSite step.layout here,
    term.order.abWidths wide a.val.1 = term'.order.abWidths wide' a.val.1
  width : ∀ a : step.geometry.LocalSite step.layout here, term.width a.val.1 = term'.width a.val.1
  direction : ∀ a : step.geometry.LocalSite step.layout here,
    grid.direction a.val.1 = grid'.direction a.val.1
  choice : ∀ (a : step.geometry.LocalSite step.layout here) (p : Supply),
    ((grid.choice a.val.1).val p).val = ((grid'.choice a.val.1).val p).val
  recv : levelRecWidth B v (step.outputNumbering.network term.network).width =
    levelRecWidth B v (step.outputNumbering.network term'.network).width

variable {step grid grid' v}

variable {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)
  {count : ℕ} (order : step.Records v ≃ Fin count)

/-- The numbers read by the stage data agree when the input widths agree on the demand darts of
the local motifs and the payloads agree at these motifs. -/
private theorem Agree.of_demand (horder : term.order = term'.order)
    (hdemand : ∀ a : step.geometry.LocalSite step.layout here, ∀ e,
      term.order.DemandDart a.val.1 e → wide e = wide' e)
    (hpayload : ∀ (a : step.geometry.LocalSite step.layout here) (p : Supply),
      ((grid.choice a.val.1).val p).val = ((grid'.choice a.val.1).val p).val) :
    Agree step grid grid' v := by
  have hd (a : step.geometry.LocalSite step.layout here) :
      term.order.demandAt wide a.val.1 = term'.order.demandAt wide' a.val.1 := by
    rw [← horder]
    exact term.order.demandAt_congr a.val.1 (hdemand a)
  have hend (e) (touch : step.geometry.place step.layout e = here ∨
      step.geometry.place step.layout (step.geometry.move e) = here) : wide e = wide' e :=
    (term.order.exists_localMap_demandDart step.layout here e touch).elim fun m => hdemand m.fst e
  refine ⟨horder, fun u => funext fun | .inl i => ?_ | .inr i => ?_, hd,
    fun a => funext fun i => ?_,
    fun a => ShrinkGrid.SelectedGridTerm.width_eq_of_demand S grid' grid (hd a) (hpayload a),
    fun a => ShrinkGrid.SelectedGridTerm.direction_eq_of_demand S grid' grid (hd a), hpayload,
    funext fun i => ?_⟩
  · exact hend _ (.inl u.property)
  · exact hend _ (.inr (by rw [Equiv.apply_symm_apply]; exact u.property))
  · rw [← horder]
    exact hdemand a _ (.inl ⟨i, rfl⟩)
  · refine step.outputWidth_eq_of_choice S grid grid' _ fun s m k hs => ?_
    obtain ⟨site', hsite⟩ := step.exists_roleSite_of_halfArc v _ hs
    exact ⟨hd ⟨(m, site'), hsite⟩, hpayload ⟨(m, site'), hsite⟩⟩

private theorem Agree.halfWidth_eq (h : Agree step grid grid' v) :
    step.halfWidth N v owners = step.halfWidth N' v owners :=
  funext fun o => funext fun i =>
    congrFun (h.slot (step.ownerAt v owners o)) (finSumFinEquiv.symm i)

private theorem Agree.fiberWidth_eq (h : Agree step grid grid' v) :
    step.fiberWidth N v owners = step.fiberWidth N' v owners := by
  unfold fiberWidth ownerWidth
  rw [h.halfWidth_eq owners]

private theorem Agree.halfPiece_eq (h : Agree step grid grid' v) :
    step.halfPiece N v owners = step.halfPiece N' v owners := by
  funext
  unfold halfPiece halfOffset ownerWidth
  rw [h.halfWidth_eq owners]

private theorem Agree.privWidth_eq (h : Agree step grid grid' v) :
    step.privWidth N term v privOrder = step.privWidth N' term' v privOrder :=
  funext fun i => congrFun (h.width (privOrder.symm i).1) (privOrder.symm i).2.val

private theorem Agree.privateWidth_eq (h : Agree step grid grid' v) :
    step.privateWidth N term v privOrder = step.privateWidth N' term' v privOrder := by
  unfold privateWidth
  rw [h.privWidth_eq privOrder]

private theorem Agree.privPiece_eq (h : Agree step grid grid' v) :
    step.privPiece N term v owners privOrder = step.privPiece N' term' v owners privOrder := by
  funext
  unfold privPiece privOffset
  rw [h.fiberWidth_eq owners, h.privWidth_eq privOrder]

private theorem Agree.demandPieces_eq (h : Agree step grid grid' v)
    (m : step.geometry.LocalMap step.layout here) :
    step.demandPieces N term v order m S grid = step.demandPieces N' term' v order m S grid' := by
  have dem : term.order.demandAt wide m.motif = term'.order.demandAt wide' m.motif :=
    h.demand m.fst
  have ab (b : Bool) (hp : m.party = abParty b) :
      step.abSlice N term v order m b hp = step.abSlice N' term' v order m b hp := by
    unfold abSlice
    rw [dem, show term.order.abWidths wide m.motif = term'.order.abWidths wide' m.motif from
      h.abWidths m.fst, h.bundleOrder]
  have cd (b : Bool) (hp : m.party = cdParty b) :
      step.cdSlice N term v order m b hp = step.cdSlice N' term' v order m b hp := by
    unfold cdSlice; rw [dem]
  unfold demandPieces
  rw [dem, show grid.direction m.motif = grid'.direction m.motif from h.direction m.fst]
  obtain ⟨a, party, hp⟩ := m
  cases party <;> first
    | exact congrArg₂ List.cons (ab _ rfl) rfl
    | exact congrArg₂ List.cons (cd _ rfl) rfl
    | rfl

private theorem Agree.supplyPieces_eq (h : Agree step grid grid' v)
    (m : step.geometry.LocalMap step.layout here) (e : Incident m.party) :
    step.supplyPieces N term v owners privOrder order m e =
      step.supplyPieces N' term' v owners privOrder order m e := by
  unfold supplyPieces
  split_ifs
  · rw [h.privPiece_eq owners privOrder]
  · rw [show term.width m.motif = term'.width m.motif from h.width m.fst]

private theorem Agree.shrinkFields_eq (h : Agree step grid grid' v) :
    step.shrinkFields N term v owners privOrder order S grid =
      step.shrinkFields N' term' v owners privOrder order S grid' := by
  suffices same : ∀ key, step.recordPieces N term v owners privOrder order S grid key =
      step.recordPieces N' term' v owners privOrder order S grid' key from
    congrArg List.ofFn (funext fun i => same (order.symm i))
  intro key
  match key with
  | .inl s => exact congrArg (fun w => [Piece.recv (Packing.offset w id (finSumFinEquiv s))
      (w (finSumFinEquiv s))]) h.recv
  | .inr (.inl (u, s)) => exact congrArg (fun f => [f u s]) (h.halfPiece_eq owners)
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => rfl
  | .inr (.inr ⟨⟨p, mo, .inr (.inl ())⟩, owner⟩) =>
    exact h.demandPieces_eq order
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inl e))⟩, owner⟩) =>
    exact h.supplyPieces_eq owners privOrder order
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ e
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inr e))⟩, owner⟩) =>
    exact congrArg (fun f => [f ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩,
      ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩])
      (h.privPiece_eq owners privOrder)

private theorem Agree.shrinkMap_eq (h : Agree step grid grid' v) (label : K → ℕ)
    (address : step.Records v → ℕ) (m : step.geometry.LocalMap step.layout here) {c : ℕ}
    (inc : Fin c ≃ Incident m.party) :
    step.shrinkMap N term v S grid address m inc (label ∘ S.scalar (grid.direction m.motif)) =
      step.shrinkMap N' term' v S grid' address m inc
        (label ∘ S.scalar (grid'.direction m.motif)) :=
  MapSpec.partyMap_congr S inc _ _
    (congrArg (fun old => gridCopies old S.resolution S.power) (h.demand m.fst))
    (h.direction m.fst) (h.choice m.fst) fun z => label ∘ S.scalar z

variable {mc : ℕ}
  (mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃ Fin mc)
  {c : Party → ℕ} (inc : ∀ p, Fin (c p) ≃ Incident p) (label : K → ℕ)

/-- **The stage data of a shrinking stage is local.** Two selected grid terms in the same bundle
order have the same stage data at a position, in the same orders and with each parameter numbered
by `label` of its scalar, when their input widths agree on the demand darts of the motifs with a
site at the position and their numerical payloads agree at these motifs. -/
theorem shrinkStageData_congr (horder : term.order = term'.order)
    (hdemand : ∀ a : step.geometry.LocalSite step.layout here, ∀ e,
      term.order.DemandDart a.val.1 e → wide e = wide' e)
    (hpayload : ∀ (a : step.geometry.LocalSite step.layout here) (p : Supply),
      ((grid.choice a.val.1).val p).val = ((grid'.choice a.val.1).val p).val) :
    step.shrinkStageData N term v owners privOrder order S grid mapOrder inc
        (fun m => label ∘ S.scalar (grid.direction m.motif)) =
      step.shrinkStageData N' term' v owners privOrder order S grid' mapOrder inc
        (fun m => label ∘ S.scalar (grid'.direction m.motif)) := by
  have h := Agree.of_demand horder hdemand hpayload
  unfold shrinkStageData
  rw [h.fiberWidth_eq owners, h.privateWidth_eq privOrder,
    h.shrinkFields_eq owners privOrder order, h.halfPiece_eq owners]
  congr 1
  exact congrArg List.ofFn (funext fun i => h.shrinkMap_eq label _ (mapOrder.symm i) _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
