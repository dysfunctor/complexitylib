/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIteration

/-!
# Lane-invariant stage orders

The lane orders of base stage orders (`laneOrders`) take, at every position, the shrinking orders
of the base at lane zero translated to the lane of the position, and the refresh orders of the
base at lane zero. Orders translated twice are compatible (`ShrinkVertexStep.compatible_moveTo`),
so lane orders are invariant under lane translation, and the recipes extracted in lane orders at a
position and at its translate agree.

## Main definitions

* `ShrinkVertexStep.ShrinkOrders.moveTo`: orders at a position, at an equal position.
* `laneOrders`: lane orders of base stage orders.

## Main results

* `laneOrders_laneInvariant`: lane orders are invariant under lane translation.
* `NativeOwnerSchedule.SelectedBlocks.extract_shift_laneOrders`: equal recipes at translated
  positions.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout RefreshNumbering

theorem append_zero_add {α : Type*} [AddZeroClass α] {m k : ℕ} (a b : Fin k → α) :
    Fin.append (0 : Fin m → α) (a + b) = Fin.append 0 a + Fin.append 0 b := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The embedding of a remaining lane into a shrinking level is additive. -/
theorem shrinkLaneEmbed_add (j r : ℕ) (a b : BitString r) :
    shrinkLaneEmbed j r (a + b) = shrinkLaneEmbed j r a + shrinkLaneEmbed j r b := by
  simp only [shrinkLaneEmbed, append_zero_add]

/-- Numbers through two composite correspondences that agree. -/
theorem val_cocycle {X Y Y' Z Z' : Type*} {c : ℕ} (o : X ≃ Fin c) (sa : X ≃ Y) (ra : Y ≃ Z)
    (sat : X ≃ Y') (rat : Y' ≃ Z') {st : Z ≃ Z'} (h : ∀ x, st (ra (sa x)) = rat (sat x))
    (k : Z) : (o (sat.symm (rat.symm (st k))) : ℕ) = o (sa.symm (ra.symm k)) := by
  obtain ⟨x, rfl⟩ := (sa.trans ra).surjective k
  simp [h]

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {v v' : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r}

/-! ### Equal positions, without casts -/

/-- The fibers of equal positions. -/
def fiberTo (h : v = v') : {u // step.place u = v} ≃ {u // step.place u = v'} :=
  Equiv.subtypeEquivRight fun u => by rw [h]

/-- The local sites of equal positions. -/
def siteTo (h : v = v') : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v) ≃
    step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v') :=
  Equiv.subtypeEquivRight fun a => by rw [h]

/-- The private words of equal positions. -/
def privTo (h : v = v') :
    ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) ≃
    ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v')) ×
      Private step.layout a.val.2) :=
  Equiv.sigmaCongr (step.siteTo h) fun _ => Equiv.refl _

/-- The local maps of equal positions. -/
def mapTo (h : v = v') : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃
    step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v') :=
  Equiv.sigmaCongr (step.siteTo h) fun _ => Equiv.refl _

/-- The immediate records of equal positions. -/
def recordsTo (h : v = v') : step.Records v ≃ step.Records v' :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr ((step.fiberTo h).prodCongr (Equiv.refl _))
    (Equiv.subtypeEquivRight fun a => by rw [h]))

/-- The orders at a position, at an equal position. -/
def ShrinkOrders.moveTo (O : step.ShrinkOrders v) (h : v = v') : step.ShrinkOrders v' where
  count := O.count
  order := (step.recordsTo h).symm.trans O.order
  ownerCount := O.ownerCount
  owners := (step.fiberTo h).symm.trans O.owners
  privCount := O.privCount
  privOrder := (step.privTo h).symm.trans O.privOrder
  mapCount := O.mapCount
  mapOrder := (step.mapTo h).symm.trans O.mapOrder
  incCount := O.incCount
  inc := O.inc

/-! ### Translating twice -/

variable {w : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r} (a t : BitString r)
  (hv : shiftNum a w = v) (hv' : shiftNum (a + t) w = shiftNum t v)

theorem fiber_cocycle (u : {u // step.place u = w}) :
    step.fiberShift t v (step.fiberTo hv (step.fiberShift a w u)) =
      step.fiberTo hv' (step.fiberShift (a + t) w u) :=
  Subtype.ext (by
    change shiftNum (shrinkLaneEmbed j r t) (shiftNum (shrinkLaneEmbed j r a) u.val) =
      shiftNum (shrinkLaneEmbed j r (a + t)) u.val
    simp [shiftNum, shrinkLaneEmbed_add, add_assoc])

theorem site_cocycle
    (x : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm w)) :
    step.localSiteShift t v (step.siteTo hv (step.localSiteShift a w x)) =
      step.siteTo hv' (step.localSiteShift (a + t) w x) :=
  Subtype.ext (Prod.ext (Subtype.ext (shiftDart_shiftDart a t x.val.1.val)) rfl)

theorem priv_cocycle
    (x : (b : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm w)) ×
      Private step.layout b.val.2) :
    step.privShift t v (step.privTo hv (step.privShift a w x)) =
      step.privTo hv' (step.privShift (a + t) w x) :=
  Sigma.ext (step.site_cocycle a t hv hv' x.1) HEq.rfl

theorem map_cocycle
    (x : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm w)) :
    step.localMapShift t v (step.mapTo hv (step.localMapShift a w x)) =
      step.mapTo hv' (step.localMapShift (a + t) w x) :=
  Sigma.ext (step.site_cocycle a t hv hv' x.1) HEq.rfl

theorem records_cocycle (x : step.Records w) :
    step.recordsShift t v (step.recordsTo hv (step.recordsShift a w x)) =
      step.recordsTo hv' (step.recordsShift (a + t) w x) := by
  rcases x with i | ⟨u, s⟩ | ⟨⟨p, m, k⟩, hm⟩
  · rfl
  · exact congrArg (fun y => Sum.inr (Sum.inl (y, s)))
      (step.fiber_cocycle a t hv hv' u)
  · refine congrArg (fun y => Sum.inr (Sum.inr y)) (Subtype.ext ?_)
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (shiftDart_shiftDart a t m.val)) rfl))

/-- **Orders translated twice are compatible.** The orders at `w` translated by `a` and by
`a + t` are compatible under translation by `t`. -/
theorem compatible_moveTo (O : step.ShrinkOrders w) :
    ((O.shift step a).moveTo step hv).Compatible step t
      ((O.shift step (a + t)).moveTo step hv') where
  order k := val_cocycle O.order _ _ _ _ (step.records_cocycle a t hv hv') k
  owners u := val_cocycle O.owners _ _ _ _ (step.fiber_cocycle a t hv hv') u
  priv x := val_cocycle O.privOrder _ _ _ _ (step.priv_cocycle a t hv hv') x
  maps m := val_cocycle O.mapOrder _ _ _ _ (step.map_cocycle a t hv hv') m
  inc _ _ := rfl

end ShrinkVertexStep

/-! ### Lane orders -/

/-- **The lane orders of base stage orders.** At every position, the shrinking orders are the
base orders at lane zero, translated to the lane of the position; the refresh orders are the base
orders at lane zero. -/
def laneOrders (base : StageOrders) : StageOrders where
  shrink step v := ((base.shrink step (v.1, 0)).shift step v.2).moveTo step
    (Prod.ext rfl (zero_add v.2))
  refresh {_} _ {n p r} ports d₀ v :=
    let O := base.refresh ports d₀ ((v.1, 0) : Fin (n * 2 ^ p) × BitString r)
    ⟨O.count, O.order, O.incCount, O.inc, O.tieCount, O.ties, O.dirCount, O.dirs⟩

/-- **Lane orders are invariant under lane translation.** -/
theorem laneOrders_laneInvariant (base : StageOrders) : (laneOrders base).LaneInvariant where
  shrink step t v := step.compatible_moveTo v.2 t _ _ _
  refresh _ _ _ _ := rfl

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ} (s : BitString r) {depth n : ℕ}
  {A : Level n B.degree (B.inputLanes r depth)} {F : Level (B.outputBases depth n) B.degree r}
  {history : VertexIteration B r depth A F} {input input' : A.Network K}
  {output output' : F.Network K} {tape tape' : B.IterationTape r depth n}

open SixPartyLayout.NativeShrinkLookupBatch in
/-- **The recipes of two selections of one iteration agree at translated positions**, in the lane
orders of any base stage orders, when the selections agree under translation at `x` and the
received widths of `x` and of its translate agree. -/
theorem extract_shift_laneOrders [ScalarIndex K] (base : StageOrders)
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape')
    (x : NumberedPosition (B.outputBases depth n) r) (hagree : sel.ShiftAgree s sel' x)
    (hrec : levelRecWidth F (shiftNum s x) output'.width = levelRecWidth F x output.width)
    (bank : (sel.prepared (RecordFamily.original _)).ScalarBank x
      (ScalarIndex.scalar (K := K)))
    (bank' : (sel'.prepared (RecordFamily.original _)).ScalarBank (shiftNum s x)
      (ScalarIndex.scalar (K := K))) :
    (sel'.extract (laneOrders base) (shiftNum s x) bank').recipe =
      (sel.extract (laneOrders base) x bank).recipe :=
  extract_recipe_shift s _ (laneOrders_laneInvariant base) sel sel' x hagree hrec bank bank'

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
