/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftBundle
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshCongr
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalScalarIndex

/-!
# The stage data of one refresh stage under lane translation

A restored position `v` of a refresh lies at the port `(here).2` of the region `(here).1`, whose
remaining lane is the lane of `v`. Translating the lane of `v` by `t` translates the region by
`t` and keeps the port; the original position owned by `v` is translated by `t` placed above the
port bits (`RefreshNumbering.refreshLaneEmbed`).

The immediate records and all orders of a refresh at `v` depend only on the base of `v`, so the
orders at `v` serve at every translate (`RefreshNumbering.RefreshOrders.laneShift`). Two selected
refresh terms, one read at `v` and one at `shiftNum t v`, have equal stage data when the widths
of the translated region and of the region agree, and so do their expander widths and templates
(`RefreshNumbering.RefreshDataShift`).

## Main definitions

* `RefreshNumbering.refreshLaneEmbed`: a remaining lane above the port bits.
* `RefreshNumbering.RefreshOrders.laneShift`: the orders at a position, at its translate.
* `RefreshNumbering.RefreshDataShift`: the numbers read by the stage data agree under
  translation.

## Main results

* `RefreshNumbering.vertices_symm_shiftNum`: the original position of a translate.
* `RefreshNumbering.RefreshDataShift.refreshData_eq`: translated selections have equal stage data.
* `RefreshNumbering.RefreshDataShift.leafBundle_shiftMatch`: their leaf bundles shift-match.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap BitString

/-! ### Positions -/

/-- A remaining lane above the port bits, with zero port bits. -/
def refreshLaneEmbed (p r : ℕ) (t : BitString r) : BitString (p + r) :=
  Fin.append 0 t

theorem numberedTranslation_zero {p : ℕ} (k : Fin (2 ^ p)) : numberedTranslation 0 k = k := by
  simp [numberedTranslation]

/-- Adding an embedded remaining lane translates the remaining lane of the port split. -/
theorem portSplit_symm_add_embed {p r : ℕ} (k : Fin (2 ^ p)) (g t : BitString r) :
    (portSplit p r).symm (k, g + t) = (portSplit p r).symm (k, g) + refreshLaneEmbed p r t := by
  apply (portSplit p r).injective
  rw [Equiv.apply_symm_apply, portSplit_add, Equiv.apply_symm_apply]
  simp [refreshLaneEmbed, numberedTranslation_zero]

variable {D : Type} {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) (t : BitString r)

/-- **The original position of a translate** is the translate of the original position, by the
lane placed above the port bits. -/
theorem vertices_symm_shiftNum (v : Fin (n * 2 ^ p) × BitString r) :
    (vertices L ports hn nl slots).symm (shiftNum t v) =
      shiftNum (refreshLaneEmbed p r t) ((vertices L ports hn nl slots).symm v) := by
  change ((finProdFinEquiv.symm v.1).1, (portSplit p r).symm ((finProdFinEquiv.symm v.1).2,
    v.2 + t)) = ((finProdFinEquiv.symm v.1).1, (portSplit p r).symm
      ((finProdFinEquiv.symm v.1).2, v.2) + refreshLaneEmbed p r t)
  rw [portSplit_symm_add_embed]

/-- The refresh placement commutes with translation. -/
theorem vertices_shiftNum (u : Fin n × BitString (p + r)) :
    vertices L ports hn nl slots (shiftNum (refreshLaneEmbed p r t) u) =
      shiftNum t (vertices L ports hn nl slots u) := by
  apply (vertices L ports hn nl slots).symm.injective
  rw [Equiv.symm_apply_apply, vertices_symm_shiftNum, Equiv.symm_apply_apply]

/-- The owners of a restored position and of its translate: the original positions. -/
def refreshFiberShift (v : Fin (n * 2 ^ p) × BitString r) :
    {u // vertices L ports hn nl slots u = v} ≃
      {u // vertices L ports hn nl slots u = shiftNum t v} :=
  (ownerOrder L ports hn nl slots v).trans (ownerOrder L ports hn nl slots (shiftNum t v)).symm

theorem refreshFiberShift_val (v : Fin (n * 2 ^ p) × BitString r)
    (u : {u // vertices L ports hn nl slots u = v}) :
    (refreshFiberShift L ports hn nl slots t v u).val =
      (vertices L ports hn nl slots).symm (shiftNum t v) :=
  rfl

/-- The bundle base of a translated region. -/
theorem base_shiftNum (z : (Fin n × BitString r) × Fin (2 ^ p)) :
    base L (shiftNum t z.1, z.2) = (shiftNum t (base L z).1, (base L z).2) := by
  obtain ⟨⟨x, g⟩, k⟩ := z
  change (((L.base (x, k)).1, g + t + sndBits (L.shift (x, k))), (L.base (x, k)).2) =
    (((L.base (x, k)).1, g + sndBits (L.shift (x, k)) + t), (L.base (x, k)).2)
  rw [add_right_comm]

theorem base_symm_shiftNum (z : (Fin n × BitString r) × Fin (2 ^ p)) :
    (base L).symm (shiftNum t z.1, z.2) =
      (shiftNum t ((base L).symm z).1, ((base L).symm z).2) := by
  apply (base L).injective
  rw [Equiv.apply_symm_apply, base_shiftNum, Equiv.apply_symm_apply]

theorem arrival_shiftNum (z : (Fin n × BitString r) × Fin (2 ^ p)) :
    arrival L (shiftNum t z.1, z.2) = arrival L z := by
  obtain ⟨⟨x, g⟩, k⟩ := z
  rfl

/-! ### Orders -/

/-- The number of an element in an order followed by a cast is its number in the order. -/
theorem val_finCongr_trans {X : Type*} {m a : ℕ} (O : X ≃ Fin m) (h : m = a) (x : X) :
    ((O.trans (finCongr h)) x : ℕ) = O x :=
  rfl

variable {ports} in
/-- The orders of a refresh at a position, at its translate: every field depends only on the
base. -/
def RefreshOrders.laneShift {v : Fin (n * 2 ^ p) × BitString r} (O : RefreshOrders ports pad v)
    (t : BitString r) : RefreshOrders ports pad (shiftNum t v) :=
  ⟨O.count, O.order, O.incCount, O.inc, O.tieCount, O.ties, O.dirCount, O.dirs⟩

/-! ### The numbers read under translation -/

variable {K : Type} [Field K] {N N' : L.Network K} (v : Fin (n * 2 ^ p) × BitString r)
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (term' : (plan L N').PortTerm (G := ports) (K := K))

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "here'" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) (shiftNum t v)
local notation "next" => L.refresh ports hn nl slots
local notation "outNum" => output L ports hn nl slots

/-- The numbers read by the stage data of a selected refresh term at `v` and of one at
`shiftNum t v` agree under translation: the pre-refresh widths of the translated region and of
the region, their expander widths and their templates. -/
structure RefreshDataShift : Prop where
  /-- The pre-refresh widths of the translated region and of the region agree. -/
  region : ∀ k j, (plan L N').width (shiftNum t (here).1, k) j = (plan L N).width ((here).1, k) j ∧
    (plan L N').width ((base L).symm (shiftNum t (here).1, k)) j =
      (plan L N).width ((base L).symm ((here).1, k)) j
  /-- The expander widths agree. -/
  width : term'.width (shiftNum t (here).1) = term.width (here).1
  /-- The templates agree. -/
  template : HEq (term'.template (shiftNum t (here).1)) (term.template (here).1)

namespace RefreshDataShift

variable {L ports hn nl slots t v term term'}
  (h : RefreshDataShift L ports hn nl slots t v term term')
include h

theorem outHalfWidth_eq :
    outHalfWidth L N' ports hn nl slots (shiftNum t v) = outHalfWidth L N ports hn nl slots v :=
  funext fun k => (h.region k (here).2).1

omit h [Field K] in
theorem arrival_base_symm (k : Fin (2 ^ p)) :
    (plan L N').arrival ((plan L N').base.symm ((here').1, k)) =
      (plan L N).arrival ((plan L N).base.symm ((here).1, k)) :=
  (congrArg (arrival L) (base_symm_shiftNum L t ((here).1, k) :)).trans
    (arrival_shiftNum L t ((base L).symm ((here).1, k)))

omit h [Field K] in
theorem arrival_base_symm_here :
    (plan L N').arrival ((plan L N').base.symm (here')) =
      (plan L N).arrival ((plan L N).base.symm (here)) :=
  arrival_base_symm (N := N) (N' := N') (ports := ports) (hn := hn) (nl := nl) (slots := slots)
    (here).2

theorem inHalfWidth_eq :
    inHalfWidth L N' ports hn nl slots (shiftNum t v) = inHalfWidth L N ports hn nl slots v := by
  funext k
  unfold inHalfWidth
  rw [arrival_base_symm (N := N) (N' := N')]
  exact (h.region k _).2

theorem hiddenWidth_eq :
    hiddenWidth L N' ports hn nl slots (shiftNum t v) = hiddenWidth L N ports hn nl slots v := by
  unfold hiddenWidth
  rw [h.outHalfWidth_eq, h.inHalfWidth_eq]

theorem halfPiece_eq :
    halfPiece L N' ports hn nl slots (shiftNum t v) = halfPiece L N ports hn nl slots v := by
  funext side k
  unfold halfPiece
  rw [h.outHalfWidth_eq, h.inHalfWidth_eq]

theorem bundleWidth_eq : (plan L N').width (here') = (plan L N).width (here) :=
  funext fun j => (h.region (here).2 j).1

theorem incWidth_eq :
    (plan L N').width ((plan L N').base.symm (here')) =
      (plan L N).width ((plan L N).base.symm (here)) :=
  funext fun j => (h.region (here).2 j).2

theorem blockWidth_eq :
    (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1 := by
  funext e
  obtain ⟨s, j, k⟩ := e
  simp only [BundlePlan.blockWidth]
  split
  · exact (h.region k j).1
  · rw [arrival_base_symm (N := N) (N' := N')]
    exact (h.region k _).2

/-! #### The received bits -/

/-- A restored slot incident to the position has, translated, the same width. -/
theorem slotWidth_shift_of_incident (c : ((Fin n × BitString r) × Fin (2 ^ p)) × Slot D pad)
    (hc : c.1 = here ∨ (PortRefresh.route (base L) ports (finRotate _) pad c).1 = here) :
    (plan L N').slotWidth term'.width ((shiftNum t c.1.1, c.1.2), c.2) =
      (plan L N).slotWidth term.width c := by
  obtain ⟨⟨y, j⟩, s⟩ := c
  rcases s with ⟨⟩ | i | q
  · change ∑ k, (plan L N').width (shiftNum t y, j) k = ∑ k, (plan L N).width (y, j) k
    rcases hc with hc | hc
    · have hy : y = (here).1 := congrArg Prod.fst hc
      have hj : j = (here).2 := congrArg Prod.snd hc
      subst hy hj
      exact Finset.sum_congr rfl fun k _ => (h.region (here).2 k).1
    · change base L (y, j) = here at hc
      have hy : (y, j) = (base L).symm (here) := (base L).eq_symm_apply.mpr hc
      have hy' : (shiftNum t y, j) = (base L).symm (shiftNum t (here).1, (here).2) := by
        rw [base_symm_shiftNum, ← hy]
      rw [hy', hy]
      exact Finset.sum_congr rfl fun k _ => (h.region (here).2 k).2
  · change term'.width (shiftNum t y) (j, i) = term.width y (j, i)
    have hy : y = (here).1 := by
      rcases hc with hc | hc
      · exact congrArg Prod.fst hc
      · change (y, (ports.rot (j, i)).1) = here at hc
        exact congrArg Prod.fst hc
    subst hy
    exact congrFun h.width (j, i)
  · rfl

/-- A restored half-wire of the translate has the width of the half-wire of the position. -/
theorem restoredWidth_halfArc_eq (s : Fin d₀ ⊕ Fin d₀) :
    restoredWidth L N' ports hn nl slots term' (shiftNum t ((next).halfArc v s)) =
      restoredWidth L N ports hn nl slots term ((next).halfArc v s) := by
  exact h.slotWidth_shift_of_incident _ (halfArc_incident_region L ports hn nl slots v s)

theorem levelRecWidth_eq :
    levelRecWidth (next) (shiftNum t v) (restoredWidth L N' ports hn nl slots term') =
      levelRecWidth (next) v (restoredWidth L N ports hn nl slots term) :=
  levelRecWidth_shiftNum _ t v _ _ h.restoredWidth_halfArc_eq

theorem recvPiece_eq :
    recvPiece L N' ports hn nl slots (shiftNum t v) term' =
      recvPiece L N ports hn nl slots v term := by
  funext s
  unfold recvPiece
  rw [h.levelRecWidth_eq]

theorem recvOffset_eq :
    recvOffset L N' ports hn nl slots (shiftNum t v) term' =
      recvOffset L N ports hn nl slots v term := by
  funext s
  unfold recvOffset
  rw [h.levelRecWidth_eq]

omit h in
theorem outSide_eq : outSide L ports hn nl slots (shiftNum t v) = outSide L ports hn nl slots v :=
  rfl

omit h [Field K] in
theorem incSide_eq :
    incSide L N' ports hn nl slots (shiftNum t v) = incSide L N ports hn nl slots v := by
  unfold incSide
  change Sum.inr ((next).route ((outNum).edges ((base L).symm (shiftNum t (here).1, (here).2),
    .inl ()))).1.2 = Sum.inr ((next).route ((outNum).edges ((base L).symm (here), .inl ()))).1.2
  rw [base_symm_shiftNum]
  change Sum.inr ((next).route (shiftNum t ((outNum).edges ((base L).symm (here), .inl ())))).1.2
    = _
  rw [Level.route_shiftNum]
  rfl

omit h in
theorem arcSide_eq :
    arcSide L ports hn nl slots (shiftNum t v) = arcSide L ports hn nl slots v := by
  funext e
  unfold arcSide
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁ h₂
  · exact absurd h₂ h₁
  · change Sum.inr ((next).route (shiftNum t ((outNum).edges
      (BundlePlan.internalArc (pad := pad) (here).1 e.val)))).1.2 = _
    rw [Level.route_shiftNum]
    rfl

/-! #### The fields -/

theorem tiePiece_eq :
    tiePiece L N' ports hn nl slots (shiftNum t v) term' =
      tiePiece L N ports hn nl slots v term := by
  funext q
  obtain ⟨⟨s, j, k⟩, l⟩ := q
  unfold tiePiece
  simp only [h.halfPiece_eq, h.recvOffset_eq, h.bundleWidth_eq, h.incWidth_eq,
    incSide_eq (N := N) (N' := N'), outSide_eq, arrival_base_symm_here (N := N) (N' := N')]

theorem recordPieces_eq (key : Records (ports := ports) (pad := pad) v) :
    recordPieces L N' ports hn nl slots (shiftNum t v) term' key =
      recordPieces L N ports hn nl slots v term key := by
  rcases key with _ | side | ⟨side, k⟩ | ⟨side, slot⟩ | ⟨e, l⟩ | e <;>
    simp only [recordPieces, h.recvPiece_eq, h.halfPiece_eq, h.tiePiece_eq,
      incSide_eq (N := N) (N' := N'), arcSide_eq, outSide_eq]
  rfl

theorem refreshFields_eq (O : RefreshOrders ports pad v) :
    refreshFields L N' ports hn nl slots (shiftNum t v) term' (O.laneShift t) =
      refreshFields L N ports hn nl slots v term O :=
  congrArg List.ofFn (funext fun i => h.recordPieces_eq (O.order.symm i))

/-! #### The map and the stage data -/

variable (O : RefreshOrders ports pad v) {k : ℕ} {scalar : Fin k → K} (idx : K → ℕ)
  (hidx : ∀ i, idx (scalar i) = i.val)
  (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)
  (bank' : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term').ScalarBank
    (shiftNum t v) scalar)

include hidx in
theorem mapSpec_eq :
    mapSpec L N' ports hn nl slots (shiftNum t v) term' (O.laneShift t) bank' =
      mapSpec L N ports hn nl slots v term O bank := by
  rw [mapSpec_eq_refreshMapSpecOf L N' ports hn nl slots (shiftNum t v) term' _ idx hidx bank',
    mapSpec_eq_refreshMapSpecOf L N ports hn nl slots v term O idx hidx bank]
  exact refreshMapSpecOf_congr v O idx h.blockWidth_eq h.width h.template

include hidx in
/-- **Translated selections have equal stage data**, in the shared orders and in any banks whose
scalar list has a left inverse. -/
theorem refreshData_eq_of_index :
    refreshData L N' ports hn nl slots (shiftNum t v) term' (O.laneShift t) bank' =
      refreshData L N ports hn nl slots v term O bank := by
  unfold refreshData
  rw [h.hiddenWidth_eq, h.refreshFields_eq O, h.mapSpec_eq O idx hidx bank bank']

end RefreshDataShift

variable {L ports hn nl slots t v term term'}

/-- **Translated selections have equal stage data**, in the shared orders and in any banks into
the common scalar list. -/
theorem RefreshDataShift.refreshData_eq [ScalarIndex K]
    (h : RefreshDataShift L ports hn nl slots t v term term') (O : RefreshOrders ports pad v)
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v
      (ScalarIndex.scalar (K := K)))
    (bank' : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term').ScalarBank
      (shiftNum t v) (ScalarIndex.scalar (K := K))) :
    refreshData L N' ports hn nl slots (shiftNum t v) term' (O.laneShift t) bank' =
      refreshData L N ports hn nl slots v term O bank :=
  h.refreshData_eq_of_index O (fun x => ScalarIndex.number x) ScalarIndex.label_scalar bank bank'

/-- **The leaf bundles of translated selections shift-match**, in the shared orders, the
identity correspondence of the immediate records and the correspondence of the original
positions. -/
theorem RefreshDataShift.leafBundle_shiftMatch [ScalarIndex K]
    (h : RefreshDataShift L ports hn nl slots t v term term') (O : RefreshOrders ports pad v)
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v
      (ScalarIndex.scalar (K := K)))
    (bank' : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term').ScalarBank
      (shiftNum t v) (ScalarIndex.scalar (K := K))) :
    Bundle.ShiftMatch (leafBundle L N ports hn nl slots v term O bank)
      (leafBundle L N' ports hn nl slots (shiftNum t v) term' (O.laneShift t) bank')
      (Equiv.refl _) (refreshFiberShift L ports hn nl slots t v) :=
  ⟨congrArg LocalData.refresh (h.refreshData_eq O bank bank'),
    fun a => (val_finCongr_trans (O.laneShift t).order _ a).trans
      (val_finCongr_trans O.order _ a).symm,
    fun u => (val_finCongr_trans (ownerOrder L ports hn nl slots (shiftNum t v)) _ _).trans
      (val_finCongr_trans (ownerOrder L ports hn nl slots v) _ u).symm⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
