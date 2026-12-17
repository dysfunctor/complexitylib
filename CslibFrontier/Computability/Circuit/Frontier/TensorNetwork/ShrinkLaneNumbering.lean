/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkSlotTranslations

/-!
# Slot numbers transported from remaining lane zero

Every packed vertex of the regularized shrinking layout has exactly `out` incident slot
identifiers at each end. To number them, translate the whole fiber of a vertex to remaining
lane zero, which keeps each identifier's supply edge and slot index, and rank it there in a
fixed identifier order. Translating an identifier then moves its endpoint and keeps its rank.
Matching outgoing and incoming numbers therefore gives a routing of numbered base arcs that
commutes with translation of the remaining lane: one permutation of numbered base arcs and one
additive lane displacement per arc, the same at every remaining lane.

## Main definitions

* `Geometry.laneZero`, `Geometry.laneCoord`: a packed position with its remaining lane set to
  zero, and its remaining lane.
* `Geometry.relativeFiber`, `Geometry.relativeRank`: translation of an endpoint fiber to lane
  zero, and the rank of an identifier there.
* `Geometry.relativeSlots`: all identifiers numbered by an endpoint and a rank.
* `Geometry.relativeRoute`, `Geometry.baseCoordinates`, `Geometry.inBaseCoordinates`: the
  numbered routing, first on positions and then on numbered base arcs and remaining lanes.
* `Geometry.newBase`, `Geometry.newShift`: the base permutation and lane displacement of the
  numbered routing.

## Main results

* `Geometry.relativeSlots_coe`: the number of an identifier is its endpoint and its rank there.
* `Geometry.relativeSlots_shift`: a translated identifier keeps its rank at the translated
  endpoint.
* `Geometry.inBaseCoordinates_baseCoordinates`: the routing takes the outgoing number of each
  identifier to its incoming number.
* `Geometry.inBaseCoordinates_eq`: the numbered routing is the shear of `Geometry.newBase` by
  the displacements `Geometry.newShift`. It is the only result that needs a commutative lane
  group.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

variable {X T L : Type*} {d : ℕ} [AddGroup T] [AddGroup L] (G : Geometry X T L d)
    (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
    (first outgoing : Bool) {out : ℕ} (next : Equiv.Perm T)

/-- The base and tag of a vertex with the remaining lane set to zero. -/
def laneZero : Position X T L → Position X T L
  | (x, j, _) => (x, j, 0)

/-- The remaining lane of a packed vertex. -/
def laneCoord : Position X T L → L
  | (_, _, g) => g

/-- Translate a whole endpoint fiber to remaining lane zero by `shiftSlot (-laneCoord v)`.
Each identifier keeps its supply edge and slot index. -/
def relativeFiber (v : Position X T L) :
    {a : G.PaddedSlot first out // G.paddedEnd next first outgoing a = v} ≃
      {a : G.PaddedSlot first out // G.paddedEnd next first outgoing a = laneZero v} where
  toFun := fun ⟨a, h⟩ => ⟨G.shiftSlot (-laneCoord v) a, by
    rw [G.paddedEnd_laneShift commutes, h]
    obtain ⟨x, j, g⟩ := v
    simp [shiftPosition, laneCoord, laneZero]⟩
  invFun := fun ⟨a, h⟩ => ⟨G.shiftSlot (laneCoord v) a, by
    rw [G.paddedEnd_laneShift commutes, h]
    obtain ⟨x, j, g⟩ := v
    simp [shiftPosition, laneCoord, laneZero]⟩
  left_inv a := Subtype.ext (by simp [G.shiftSlot_add, G.shiftSlot_zero])
  right_inv a := Subtype.ext (by simp [G.shiftSlot_add, G.shiftSlot_zero])

/-- Reading a lane-displaced routing at lane zero, its inverse undoes its base part. -/
private theorem symm_fst_lane {B : Type*} (route : Equiv.Perm (B × L))
    (shift : ∀ b g, route (b, g) = ((route (b, 0)).1, (route (b, 0)).2 + g)) :
    Function.LeftInverse (fun b => (route.symm (b, 0)).1) (fun b => (route (b, 0)).1) := by
  intro b
  have h := shift b (-(route (b, 0)).2)
  rw [add_neg_cancel] at h
  exact congrArg Prod.fst (route.symm_apply_eq.mpr h.symm)

/-- Reading a lane-displaced routing at lane zero, its base part undoes its inverse. -/
private theorem fst_lane_symm {B : Type*} (route : Equiv.Perm (B × L))
    (shift : ∀ b g, route (b, g) = ((route (b, 0)).1, (route (b, 0)).2 + g)) :
    Function.RightInverse (fun b => (route.symm (b, 0)).1) (fun b => (route (b, 0)).1) := by
  intro b
  let p := route.symm (b, 0)
  exact (congrArg Prod.fst (shift p.1 p.2)).symm.trans
    (congrArg Prod.fst (route.apply_symm_apply (b, 0)))

variable [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    [LinearOrder (G.PaddedSlot first out)]

/-- Number a vertex's incident arcs by the order of their identifiers at lane zero. -/
def relativeRank (v : Position X T L) :
    {a : G.PaddedSlot first out // G.paddedEnd next first outgoing a = v} ≃ Fin out :=
  (G.relativeFiber commutes first outgoing next v).trans
    (Fintype.orderIsoFinOfCardEq _ (by
      rw [← Nat.card_eq_fintype_card]
      exact G.card_paddedEnd next first outgoing out (laneZero v))).symm.toEquiv

/-- End-specific numbering of all physical arcs by an actual position and a relative slot. -/
def relativeSlots : G.PaddedSlot first out ≃ Position X T L × Fin out :=
  (Equiv.sigmaFiberEquiv (G.paddedEnd next first outgoing)).symm.trans
    ((Equiv.sigmaCongrRight (G.relativeRank commutes first outgoing next)).trans
      (Equiv.sigmaEquivProd _ _))

/-- The numbering of an identifier in the fiber of `v` is `v` with its rank there. -/
theorem relativeSlots_coe (v : Position X T L)
    (a : {a : G.PaddedSlot first out // G.paddedEnd next first outgoing a = v}) :
    G.relativeSlots commutes first outgoing next a.val =
      (v, G.relativeRank commutes first outgoing next v a) := by
  obtain ⟨a, rfl⟩ := a
  rfl

/-- Translating a physical identifier moves its position and preserves its exact rank. -/
theorem relativeSlots_shift (t : L) (a : G.PaddedSlot first out) :
    G.relativeSlots commutes first outgoing next (G.shiftSlot t a) =
      Prod.map (shiftPosition t) id (G.relativeSlots commutes first outgoing next a) := by
  let endp := G.paddedEnd next first outgoing (out := out)
  rcases hv : endp a with ⟨x, j, g⟩
  have ht : endp (G.shiftSlot t a) = (x, j, g + t) := (G.paddedEnd_laneShift commutes first outgoing
    next t a).trans (congrArg (shiftPosition t) hv)
  rw [G.relativeSlots_coe commutes first outgoing next _ ⟨a, hv⟩,
    G.relativeSlots_coe commutes first outgoing next _ ⟨G.shiftSlot t a, ht⟩]
  apply Prod.ext
  · rfl
  change (G.relativeRank commutes first outgoing next (x, j, g + t)) _ =
    (G.relativeRank commutes first outgoing next (x, j, g)) _
  have card : Fintype.card
      {a : G.PaddedSlot first out // G.paddedEnd next first outgoing a = (x, j, 0)} = out := by
    rw [← Nat.card_eq_fintype_card]
    exact G.card_paddedEnd next first outgoing out _
  refine congrArg (Fintype.orderIsoFinOfCardEq _ card).symm (Subtype.ext ?_)
  change G.shiftSlot (-(g + t)) (G.shiftSlot t a) = G.shiftSlot (-g) a
  rw [G.shiftSlot_add, neg_add_rev, add_neg_cancel_left]

/-- Match the independent source and target ranks of each actual identifier. -/
def relativeRoute : Equiv.Perm (Position X T L × Fin out) :=
  (G.relativeSlots commutes first true next).symm.trans
    (G.relativeSlots commutes first false next)

private theorem relativeRoute_shift (t : L) (p : Position X T L × Fin out) :
    G.relativeRoute commutes first next (Prod.map (shiftPosition t) id p) =
      Prod.map (shiftPosition t) id (G.relativeRoute commutes first next p) := by
  obtain ⟨a, rfl⟩ := (G.relativeSlots commutes first true next).surjective p
  rw [← G.relativeSlots_shift]
  simp only [relativeRoute, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact G.relativeSlots_shift commutes first false next t a

/-- Display a numbered packed position as a numbered base arc and a remaining lane. -/
def baseCoordinates : Position X T L × Fin out ≃ ((X × T) × Fin out) × L where
  toFun
    | ((x, j, g), i) => (((x, j), i), g)
  invFun
    | (((x, j), i), g) => ((x, j, g), i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Physical routing in the base/lane coordinate order of the next shrinking level. -/
def inBaseCoordinates : Equiv.Perm (((X × T) × Fin out) × L) :=
  baseCoordinates.symm.trans ((G.relativeRoute commutes first next).trans baseCoordinates)

/-- The routing takes the outgoing number of each identifier to its incoming number. -/
theorem inBaseCoordinates_baseCoordinates (a : G.PaddedSlot first out) :
    G.inBaseCoordinates commutes first next
        (baseCoordinates (G.relativeSlots commutes first true next a)) =
      baseCoordinates (G.relativeSlots commutes first false next a) := by
  simp [inBaseCoordinates, relativeRoute]

/-- The arrival at an arbitrary lane follows from the arrival at lane zero. -/
private theorem at_lane (b : (X × T) × Fin out) (g : L) :
    G.inBaseCoordinates commutes first next (b, g) =
      ((G.inBaseCoordinates commutes first next (b, 0)).1,
        (G.inBaseCoordinates commutes first next (b, 0)).2 + g) := by
  obtain ⟨⟨x, j⟩, i⟩ := b
  have h := G.relativeRoute_shift commutes first next g ((x, j, 0), i)
  rw [Prod.map_apply, id, shiftPosition, zero_add] at h
  change baseCoordinates (G.relativeRoute commutes first next ((x, j, g), i)) =
    ((baseCoordinates (G.relativeRoute commutes first next ((x, j, 0), i))).1,
      (baseCoordinates (G.relativeRoute commutes first next ((x, j, 0), i))).2 + g)
  rw [h]
  obtain ⟨⟨x', j', g'⟩, i'⟩ := G.relativeRoute commutes first next ((x, j, 0), i)
  rfl

/-- The new permutation of base slots. Its forward and inverse look up the relevant
physical slot at remaining lane zero. -/
def newBase : Equiv.Perm ((X × T) × Fin out) where
  toFun b := (G.inBaseCoordinates commutes first next (b, 0)).1
  invFun b := ((G.inBaseCoordinates commutes first next).symm (b, 0)).1
  -- The inverse laws are private lemmas, which an exposed body may name only in a tactic block.
  left_inv := by
    exact symm_fst_lane _ (G.at_lane (out := out) commutes first next)
  right_inv := by
    exact fst_lane_symm _ (G.at_lane (out := out) commutes first next)

/-- The displacement of the numbered outgoing base arc. -/
def newShift (b : (X × T) × Fin out) : L :=
  (G.inBaseCoordinates commutes first next (b, 0)).2

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

variable {X T L : Type*} {d : ℕ} [AddGroup T] [AddCommGroup L] (G : Geometry X T L d)
    (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t) (first : Bool) {out : ℕ}
    (next : Equiv.Perm T) [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T]
    [DecidableEq L] [LinearOrder (G.PaddedSlot first out)]

/-- The next physical graph is exactly a base-slot permutation with one fixed
additive displacement per base arc, for every remaining lane. -/
theorem inBaseCoordinates_eq :
    G.inBaseCoordinates (out := out) commutes first next =
      Equiv.prodShear (G.newBase commutes first next)
        (fun b => Equiv.addRight (G.newShift commutes first next b)) := by
  ext1 ⟨b, g⟩
  rw [G.at_lane commutes first next b g, add_comm]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
