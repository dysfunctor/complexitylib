/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkShift
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftStageOrders
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshCongr

/-!
# Stage orders invariant under lane translation

A construction chooses the orders of every stage at every position once (`StageOrders`). The
bundles of a selection at a position `v` and at its lane translate `shiftNum t v` can be compared
when these orders agree under translation (`StageOrders.LaneInvariant`): the shrinking orders at
the translate are the transported orders `ShrinkVertexStep.ShrinkOrders.shift`, and the refresh
orders at the translate are those at `v`, which depend only on the base of `v`
(`RefreshNumbering.RefreshOrders.laneShift`).

Every choice of orders gives such orders (`laneOrders`): at each position, take the orders at
lane zero of its base and transport them to its lane along `ShrinkVertexStep.ownerOrderAt`,
`ShrinkVertexStep.privateOrderAt`, `ShrinkVertexStep.mapOrderAt` and
`ShrinkVertexStep.recordOrderAt`. Their composition laws (`ShrinkVertexStep.ownerOrderAt_add`
and its siblings) make the result invariant.

For the refresh stage, the leaf bundles of two selections at `v` and at `shiftNum t v` in these
orders shift-match (`RefreshNumbering.leafBundle_shiftMatch`), the refresh counterpart of
`ShrinkVertexStep.leafBundle_shiftMatch`. Address orders of the older records that agree under
translation are `AddrOrder.ShiftCompatible`.

## Main definitions

* `AddrOrder.ShiftCompatible`: an address order that agrees under a correspondence of the
  addresses at every position and at its translate.
* `RefreshNumbering.RefreshOrders.laneShift`: the refresh orders at a position, at its translate.
* `RefreshNumbering.refreshFiberShift`: the owners of a restored position and of its translate.
* `StageOrders.LaneInvariant`: stage orders that agree under lane translation.
* `laneOrders`: the lane orders of base stage orders.

## Main results

* `AddrOrder.count_shiftNum`: corresponding positions have the same number of addresses.
* `AddrOrder.original_shiftCompatible`: the order of the original records agrees under
  translation.
* `RefreshNumbering.leafBundle_shiftMatch`: translated refresh leaves shift-match.
* `laneOrders_laneInvariant`: lane orders are invariant under lane translation.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe PortRefresh RotationMap

/-! ### Address orders -/

/-- An address order agrees with a correspondence `σ` of the addresses at every position and at
its translate by `e` when corresponding addresses have the same number. -/
@[expose] def AddrOrder.ShiftCompatible {n bits : ℕ} {R : RecordFamily (NumberedPosition n bits)}
    (ord : AddrOrder R) (e : BitString bits) (σ : ∀ u, R.Address u ≃ R.Address (shiftNum e u)) :
    Prop :=
  ∀ u a, (ord.order (shiftNum e u) (σ u a) : ℕ) = ord.order u a

/-- Corresponding positions have the same number of addresses. -/
theorem AddrOrder.count_shiftNum {n bits : ℕ} {R : RecordFamily (NumberedPosition n bits)}
    (ord : AddrOrder R) (e : BitString bits) (σ : ∀ u, R.Address u ≃ R.Address (shiftNum e u))
    (u : NumberedPosition n bits) : ord.count (shiftNum e u) = ord.count u :=
  Fin.equiv_iff_eq.mp ⟨(ord.order _).symm.trans ((σ u).symm.trans (ord.order u))⟩

/-- The single original address agrees with itself at every translate. -/
theorem AddrOrder.original_shiftCompatible {n bits : ℕ} (e : BitString bits) :
    (AddrOrder.original (NumberedPosition n bits)).ShiftCompatible e fun _ => Equiv.refl _ :=
  fun _ _ => rfl

/-! ### Refresh orders and leaves at a translate -/

namespace RefreshNumbering

variable {D : Type} {n p r pad : ℕ}

/-- The orders of a refresh at a position, at its translate: every field depends only on the
base of the position. -/
@[expose] def RefreshOrders.laneShift {ports : RotationMap (Fin (2 ^ p)) D}
    {v : Fin (n * 2 ^ p) × BitString r} (O : RefreshOrders ports pad v) (t : BitString r) :
    RefreshOrders ports pad (shiftNum t v) :=
  ⟨O.count, O.order, O.incCount, O.inc, O.tieCount, O.ties, O.dirCount, O.dirs⟩

/-- The owners of a restored position and of its translate: their original positions. -/
@[expose] def refreshFiberShift (t : BitString r) (v : Fin (n * 2 ^ p) × BitString r) :
    {u // vertices n p r u = v} ≃ {u // vertices n p r u = shiftNum t v} :=
  (ownerOrder v).trans (ownerOrder (shiftNum t v)).symm

variable {K : Type} [CommSemiring K] {d₀ : ℕ} (L : Level n (2 ^ p) (p + r)) {N N' : L.Network K}
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r) (t : BitString r)
  {term : (plan L N).PortTerm (G := ports) (K := K)}
  {term' : (plan L N').PortTerm (G := ports) (K := K)} {k : ℕ} {scalar : Fin k → K}

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "here'" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) (shiftNum t v)

/-- **The leaf bundles of translated refresh selections shift-match.** Under the hypotheses of
`RefreshNumbering.refreshStageData_shift`, the leaf bundle at `v` in orders `O` and the leaf
bundle at `shiftNum t v` in the same orders have equal data, for any banks over one scalar list
with a left inverse `label`, and number the records alike and the original positions alike. -/
theorem leafBundle_shiftMatch (O : RefreshOrders ports pad v) (label : K → ℕ)
    (hlabel : ∀ i, label (scalar i) = i.val)
    (region : ∀ k j,
      (plan L N').width (shiftNum t (here).1, k) j = (plan L N).width ((here).1, k) j ∧
      (plan L N').width ((base L).symm (shiftNum t (here).1, k)) j =
        (plan L N).width ((base L).symm ((here).1, k)) j)
    (internal : term'.width (shiftNum t (here).1) = term.width (here).1)
    (template : HEq (term'.template (here').1) (term.template (here).1))
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)
    (bank' : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term').ScalarBank
      (shiftNum t v) scalar) :
    Bundle.ShiftMatch (leafBundle L N ports hn nl slots v term O bank)
      (leafBundle L N' ports hn nl slots (shiftNum t v) term' (O.laneShift t) bank')
      (Equiv.refl _) (refreshFiberShift t v) := by
  refine ⟨?_, fun a => (leafBundle_order L N' ports hn nl slots (shiftNum t v) term'
    (O.laneShift t) bank' a).trans (leafBundle_order L N ports hn nl slots v term O bank a).symm,
    fun _ => rfl⟩
  change LocalData.refresh (refreshStageData L N' ports hn nl slots (shiftNum t v) term'
      O.order O.inc O.ties O.dirs fun x => (bank'.number () x).val) =
    LocalData.refresh (refreshStageData L N ports hn nl slots v term O.order O.inc O.ties O.dirs
      fun x => (bank.number () x).val)
  exact congrArg LocalData.refresh (refreshStageData_shift L ports hn nl slots v t O.order O.inc
    O.ties O.dirs label (fun x _ => bank.number_val_of_index label hlabel () x)
    (fun x _ => bank'.number_val_of_index label hlabel () x) region internal template)

end RefreshNumbering

/-! ### Lane-invariant stage orders -/

/-- **Stage orders invariant under lane translation**: the shrinking orders at a translate are the
transported orders at the position, and the refresh orders at a translate are those at the
position. -/
structure StageOrders.LaneInvariant (orders : StageOrders) : Prop where
  /-- The shrinking orders at a translate are the transported orders. -/
  shrink : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r),
    orders.shrink step (shiftNum t v) = (orders.shrink step v).shift step t
  /-- The refresh orders at a translate are the orders at the position. -/
  refresh : ∀ {D : Type} [Finite D] {n p r : ℕ} (ports : RotationMap (Fin (2 ^ p)) D) (pad : ℕ)
    (t : BitString r) (v : Fin (n * 2 ^ p) × BitString r),
    orders.refresh ports pad (shiftNum t v) = (orders.refresh ports pad v).laneShift t

/-- **The lane orders of base stage orders.** At every position, the shrinking orders are the
base orders at lane zero of its base, transported to its lane; the refresh orders are the base
orders at lane zero. -/
@[expose] def laneOrders (base : StageOrders) : StageOrders where
  shrink step v :=
    let O := base.shrink step (v.1, 0)
    { count := O.count
      order := step.recordOrderAt v.1 O.order v.2
      ownerCount := O.ownerCount
      owners := step.ownerOrderAt v.1 O.owners v.2
      privCount := O.privCount
      privOrder := step.privateOrderAt v.1 O.privOrder v.2
      mapCount := O.mapCount
      mapOrder := step.mapOrderAt v.1 O.mapOrder v.2
      incCount := O.incCount
      inc := O.inc }
  refresh {_} _ {n p r} ports pad v :=
    let O := base.refresh ports pad ((v.1, 0) : Fin (n * 2 ^ p) × BitString r)
    ⟨O.count, O.order, O.incCount, O.inc, O.tieCount, O.ties, O.dirCount, O.dirs⟩

/-- **Lane orders are invariant under lane translation.** -/
theorem laneOrders_laneInvariant (base : StageOrders) : (laneOrders base).LaneInvariant where
  shrink step t v := by
    obtain ⟨b, a⟩ := v
    change (laneOrders base).shrink step (b, a + t) = _
    simp only [laneOrders, ShrinkVertexStep.ShrinkOrders.shift, step.recordOrderAt_add,
      step.ownerOrderAt_add, step.privateOrderAt_add, step.mapOrderAt_add]
    rfl
  refresh _ _ _ _ := rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
