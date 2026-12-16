/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalSlots
public import Mathlib.Data.Finset.Sort

/-!
# Regularizing and numbering physical shrinking slots

Padding follows a permutation of the tags and keeps the base and remaining lane.
At either end the padded fiber has exactly the requested degree. Sorting a fiber by
its identifier assigns its slot numbers. Matching the two numbers of the same arc
then gives the routing permutation.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d) [AddGroup T]

/-- Common incident count before padding. -/
def physicalDegree (d out : ℕ) (first : Bool) : ℕ :=
  d * (3 * (2 ^ (2 * d + 1) * d / 4)) * ∑ e, keptCount d out first e

/-- A retained slot or a zero-width padding slot labeled at its source. -/
abbrev PaddedSlot (first : Bool) (out : ℕ) :=
  G.PhysicalSlot first out ⊕ Position X T L × Fin (out - physicalDegree d out first)

/-- Padding fixes the base and the remaining lane, and permutes only the tag. -/
def padPosition (next : Equiv.Perm T) (outgoing : Bool) : Equiv.Perm (Position X T L) :=
  if outgoing then Equiv.refl _ else (Equiv.refl X).prodCongr (next.prodCongr (Equiv.refl L))

/-- Endpoint of a real or padding slot in the regularized layout. -/
def paddedEnd (next : Equiv.Perm T) (first outgoing : Bool) {out : ℕ} :
    G.PaddedSlot first out → Position X T L
  | .inl a => G.slotEnd first outgoing a
  | .inr (v, _) => padPosition next outgoing v

/-- Zero-width arcs produced by a fixed-point-free tag shift have distinct ends. -/
theorem padding_ne (next : Equiv.Perm T) (hn : ∀ t, next t ≠ t) (first : Bool) {out : ℕ}
    (v : Position X T L) (j : Fin (out - physicalDegree d out first)) :
    G.paddedEnd next first false (.inr (v, j)) ≠ G.paddedEnd next first true (.inr (v, j)) :=
  fun h => hn v.2.1 (congrArg (fun w : Position X T L => w.2.1) h)

variable [Finite X] [Finite T] [Finite L]

/-- Every vertex has precisely the output degree, for both outgoing and incoming labels. -/
theorem card_paddedEnd (next : Equiv.Perm T) (first outgoing : Bool)
    (out : ℕ) (v : Position X T L) :
    Nat.card {a : G.PaddedSlot first out // G.paddedEnd next first outgoing a = v} = out := by
  let p := padPosition (X := X) (L := L) next outgoing
  let eqv : {a : Position X T L × Fin (out - physicalDegree d out first) // p a.1 = v} ≃
      Fin (out - physicalDegree d out first) :=
    { toFun := fun a => a.val.2
      invFun := fun j => ⟨(p.symm v, j), p.apply_symm_apply v⟩
      left_inv := by rintro ⟨⟨v', j⟩, h⟩; apply Subtype.ext; simp [← h]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  change Nat.card {a : G.PhysicalSlot first out // G.slotEnd first outgoing a = v} +
    Nat.card {a : Position X T L × _ // p a.1 = v} = out
  rw [Nat.card_congr eqv, Nat.card_fin, G.card_slotEnd]
  exact Nat.add_sub_of_le (slotDegree_le (d := d) first out)

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking

variable {A P : Type} [Fintype A] [LinearOrder A] [DecidableEq P] {d : ℕ}

/-- Sort actual arc identifiers at each endpoint and attach the resulting slot number. -/
def sortedSlots (endpoint : A → P) (hc : ∀ v, Fintype.card {a // endpoint a = v} = d) :
    A ≃ P × Fin d :=
  (Equiv.sigmaFiberEquiv endpoint).symm.trans
    ((Equiv.sigmaCongrRight fun v =>
      (Fintype.orderIsoFinOfCardEq {a // endpoint a = v} (hc v)).symm.toEquiv).trans
      (Equiv.sigmaEquivProd P (Fin d)))

/-- Sorting preserves the position attached to every physical identifier. -/
theorem sortedSlots_fst (endpoint : A → P) (hc : ∀ v, Fintype.card {a // endpoint a = v} = d)
    (a : A) : (sortedSlots endpoint hc a).1 = endpoint a := rfl

/-- Independent source and destination sort orders route each individual occurrence
to its own destination number. Parallel occurrences remain distinguishable. -/
def sortedRoute (src tgt : A → P) (hs : ∀ v, Fintype.card {a // src a = v} = d)
    (ht : ∀ v, Fintype.card {a // tgt a = v} = d) : Equiv.Perm (P × Fin d) :=
  (sortedSlots src hs).symm.trans (sortedSlots tgt ht)

/-- Looking up a numbered source recovers the destination of the same arc. -/
theorem sortedRoute_apply (src tgt : A → P) (hs : ∀ v, Fintype.card {a // src a = v} = d)
    (ht : ∀ v, Fintype.card {a // tgt a = v} = d) (a : A) :
    sortedRoute src tgt hs ht (sortedSlots src hs a) = sortedSlots tgt ht a := by
  simp [sortedRoute]

end Cslib.Circuits.Frontier.ShrinkPacking
