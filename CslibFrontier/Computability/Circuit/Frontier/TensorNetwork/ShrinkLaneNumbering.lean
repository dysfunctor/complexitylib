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

At each end, subtract the lane of the vertex from the physical identifier before
sorting. The rank is the rank in the lane-zero fiber. Incoming and outgoing ranks
therefore agree with their own translated copies and the routing has a fixed lane
displacement for every numbered outgoing base arc.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

variable {X T L : Type} {d : ℕ} [AddGroup T] [AddCommGroup L] (G : Geometry X T L d)
    (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
    (first outgoing : Bool) {out : ℕ} (next : Equiv.Perm T)

/-- The base and tag of a vertex with the remaining lane set to zero. -/
def laneZero : Position X T L → Position X T L
  | (x, j, _) => (x, j, 0)

/-- The remaining lane of a packed vertex. -/
def laneCoord : Position X T L → L
  | (_, _, g) => g

/-- Change the lane of a whole endpoint fiber, preserving the actual arc identifier
under the common translation. -/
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

variable [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    [LinearOrder (G.PaddedSlot first out)]

/-- Rank an identifier at the actual reference vertex, in the given identifier order. -/
def referenceRank (v : Position X T L) :
    {a : G.PaddedSlot first out // G.paddedEnd next first outgoing a = v} ≃ Fin out :=
  (Fintype.orderIsoFinOfCardEq _ (by
    rw [← Nat.card_eq_fintype_card]
    exact G.card_paddedEnd next first outgoing out v)).symm.toEquiv

/-- Number a vertex's incident arcs by the order of their identifiers at lane zero. -/
def relativeRank (v : Position X T L) :
    {a : G.PaddedSlot first out // G.paddedEnd next first outgoing a = v} ≃ Fin out :=
  (G.relativeFiber commutes first outgoing next v).trans
    (G.referenceRank first outgoing next (laneZero v))

/-- End-specific numbering of all physical arcs by an actual position and a relative slot. -/
def relativeSlots : G.PaddedSlot first out ≃ Position X T L × Fin out :=
  (Equiv.sigmaFiberEquiv (G.paddedEnd next first outgoing)).symm.trans
    ((Equiv.sigmaCongrRight (G.relativeRank commutes first outgoing next)).trans
      (Equiv.sigmaEquivProd _ _))

private theorem slots_at (v : Position X T L)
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
  rw [G.slots_at commutes first outgoing next _ ⟨a, hv⟩,
    G.slots_at commutes first outgoing next _ ⟨G.shiftSlot t a, ht⟩]
  apply Prod.ext
  · rfl
  change (G.relativeRank commutes first outgoing next (x, j, g + t)) _ =
    (G.relativeRank commutes first outgoing next (x, j, g)) _
  apply congrArg (G.referenceRank first outgoing next (x, j, 0))
  apply Subtype.ext
  change G.shiftSlot (-(g + t)) (G.shiftSlot t a) = G.shiftSlot (-g) a
  rw [G.shiftSlot_add, neg_add, add_comm (-g), ← add_assoc, add_neg_cancel, zero_add]

/-- Match the independent source and target ranks of each actual identifier. -/
def relativeRoute : Equiv.Perm (Position X T L × Fin out) :=
  (G.relativeSlots commutes first true next).symm.trans
    (G.relativeSlots commutes first false next)

/-- The regularized vertex/slot permutation commutes with translation of the remaining lane. -/
theorem relativeRoute_shift (t : L) (p : Position X T L × Fin out) :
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

/-- The arrival at an arbitrary lane follows from the arrival at lane zero. -/
theorem at_lane (b : (X × T) × Fin out) (g : L) :
    let route := G.inBaseCoordinates commutes first next
    route (b, g) = ((route (b, 0)).1, (route (b, 0)).2 + g) := by
  obtain ⟨⟨x, j⟩, i⟩ := b
  let r := G.relativeRoute (out := out) commutes first next
  have eq : r ((x, j, g), i) = Prod.map (shiftPosition g) id (r ((x, j, 0), i)) := by
    have h := G.relativeRoute_shift commutes first next g ((x, j, 0), i)
    simpa only [Prod.map_apply, shiftPosition, zero_add, id_eq] using h
  change baseCoordinates (r ((x, j, g), i)) = _
  rw [eq]
  generalize h : r ((x, j, 0), i) = z
  obtain ⟨⟨x', j', g'⟩, i'⟩ := z
  change (((x', j'), i'), g' + g) = _
  change _ = ((baseCoordinates (r ((x, j, 0), i))).1, (baseCoordinates (r ((x, j, 0), i))).2 + g)
  rw [h]
  rfl

/-- The base permutation of a routing with an additive lane displacement. -/
def extractBase {B : Type} (route : Equiv.Perm (B × L))
    (shift : ∀ b g, route (b, g) = ((route (b, 0)).1, (route (b, 0)).2 + g)) : Equiv.Perm B where
  toFun a := (route (a, 0)).1
  invFun b := (route.symm (b, 0)).1
  left_inv a := by
    have h := shift a (-(route (a, 0)).2)
    rw [add_neg_cancel] at h
    exact (congrArg (fun z => (route.symm z).1) h.symm).trans
      (congrArg Prod.fst (route.symm_apply_apply _))
  right_inv b := by
    let p := route.symm (b, 0)
    exact (congrArg Prod.fst (shift p.1 p.2)).symm.trans
      (congrArg Prod.fst (route.apply_symm_apply (b, 0)))

/-- The new permutation of base slots. Its forward and inverse look up the relevant
physical slot at remaining lane zero. -/
def newBase : Equiv.Perm ((X × T) × Fin out) :=
  extractBase (G.inBaseCoordinates commutes first next) (G.at_lane commutes first next)

/-- The displacement of the numbered outgoing base arc. -/
def newShift (b : (X × T) × Fin out) : L :=
  (G.inBaseCoordinates commutes first next (b, 0)).2

/-- The next physical graph is exactly a base-slot permutation with one fixed
additive displacement per base arc, for every remaining lane. -/
theorem inBaseCoordinates_eq :
    G.inBaseCoordinates (out := out) commutes first next =
      Equiv.prodShear (G.newBase commutes first next)
        (fun b => Equiv.addRight (G.newShift commutes first next b)) := by
  apply Equiv.ext
  rintro ⟨b, g⟩
  let r := G.inBaseCoordinates (out := out) commutes first next
  change r (b, g) = ((r (b, 0)).1, g + (r (b, 0)).2)
  rw [add_comm g]
  exact G.at_lane commutes first next b g

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
