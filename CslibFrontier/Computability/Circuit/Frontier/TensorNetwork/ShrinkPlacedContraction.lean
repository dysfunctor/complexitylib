/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPaddedRouting

/-!
# Contracting the converted motifs on the regularized shrinking graph

Split retained strings into balanced physical slots. A zero-width padding slot has
one possible value. Each absorbed string is summed at its own packed position.
The equality holds for any common layout and any list of motif widths.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout Finset

variable {X T L : Type} {d : ℕ} (G : Geometry X T L d) {first : Bool} {out : ℕ}

/-- Width of an individual retained slot. Padding has width zero. -/
def paddedWidth (w : G.Motif → Supply → ℕ) : G.PaddedSlot first out → ℕ
  | .inl ⟨e, m, j⟩ => Fin.balancedBlockSize (w m e) (keptCount d out first e) j
  | .inr _ => 0

/-- An allocated subdivision index witnesses that its supply edge survives absorption. -/
theorem retained {e : Supply} (j : Fin (keptCount d out first e)) : firstGroup e ≠ first :=
  fun he => by have h := j.isLt; simp [keptCount, he] at h

variable (w : G.Motif → Supply → ℕ) (positive : ∀ e : Shared first, 0 < keptCount d out first e)

/-- Split each shared field into the physical parallel slots of its own motif.
The inverse reads those slots in subdivision order. -/
def sharedSlotEquiv :
    ((m : G.Motif) → (e : Shared first) → BitString (w m e)) ≃
      ((a : G.PaddedSlot first out) → BitString (G.paddedWidth w a)) :=
  let pieces (m : G.Motif) (e : Shared first) :=
    sliceAtWidth _ (Fin.sum_balancedBlockSize (w m e.val) (positive e))
  { toFun := fun z a => match a with
      | .inl ⟨e, m, j⟩ => pieces m ⟨e, retained j⟩ (z m ⟨e, retained j⟩) j
      | .inr _ => fun j => j.elim0
    invFun := fun bits m e => (pieces m e).symm (fun j => bits (.inl ⟨e.val, m, j⟩))
    left_inv := fun z => by
      funext m e
      obtain ⟨e, he⟩ := e
      exact (pieces m ⟨e, he⟩).symm_apply_apply (z m ⟨e, he⟩)
    right_inv := fun bits => by
      funext a
      obtain ⟨e, m, j⟩ | a := a
      · exact congrFun ((pieces m ⟨e, retained j⟩).apply_symm_apply _) j
      · funext j
        exact j.elim0 }

variable {R : Type*} [CommSemiring R]

/-- One site of one motif after summing its private wire fields. -/
def siteFactor (first : Bool) (width : Supply → ℕ) (F : (p : Party) → SourceFields width p → R)
    (shared : (e : Shared first) → BitString (width e)) (s : Site) : R :=
  ∑ y : (e : Private first s) → BitString (width e.val),
    ∏ p : {p : Party // site first p = s},
      F p.val (readFields first width p.val p.property shared y)

section Counts

variable [AddGroup T]

/-- Exact number of local map entries in the nested products of a placed factor.
Each of the six parties contributes once per motif at its assigned site. -/
theorem card_placedMaps (v : Position X T L) :
    Nat.card ((a : {a : G.Motif × Site // G.roleSite first a.1 a.2 = v}) ×
      {p : Party // site first p = a.val.2}) = d * (3 * (2 ^ (2 * d + 1) * d / 4)) * 6 := by
  classical
  let eqv : ((a : {a : G.Motif × Site // G.roleSite first a.1 a.2 = v}) ×
      {p : Party // site first p = a.val.2}) ≃
      {a : (p : Party) × G.Motif × Unit // G.recordSite first (site first) a = v} :=
    { toFun := fun ⟨⟨⟨m, s⟩, hv⟩, ⟨p, hs⟩⟩ =>
        ⟨⟨p, m, ()⟩, show G.roleSite first m (site first p) = v from hs.symm ▸ hv⟩
      invFun := fun ⟨⟨p, m, _⟩, hv⟩ => ⟨⟨(m, site first p), hv⟩, ⟨p, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨⟨m, s⟩, hv⟩, ⟨p, hp⟩⟩
        change site first p = s at hp
        subst s
        rfl
      right_inv := by rintro ⟨⟨p, m, ⟨⟩⟩, hv⟩; rfl }
  rw [Nat.card_congr eqv, G.card_roleRecords (fun _ : Party => Unit) first (site first) v]
  have h : Fintype.card Party = 6 := by decide
  simp [h]

/-- A descriptor item for each occurrence of an argument of a local party map.
The incident edge records are counted before assigning any field values. -/
theorem card_placedMapArguments (v : Position X T L) :
    Nat.card {a : (p : Party) × G.Motif × Incident p //
      G.recordSite first (site first) a = v} =
      d * (3 * (2 ^ (2 * d + 1) * d / 4)) * ∑ p : Party, Nat.card (Incident p) :=
  G.card_roleRecords Incident first (site first) v

end Counts

variable [AddGroup T] [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T]
    [DecidableEq L]

/-- Product of the factors assigned to one packed position in a single joint term. -/
def placedFactor (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R)
    (bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth w a))
    (v : Position X T L) : R :=
  let fields := (G.sharedSlotEquiv w positive).symm bits
  ∏ a : {a : G.Motif × Site // G.roleSite first a.1 a.2 = v},
    let (m, s) := a.val
    siteFactor first (w m) (F m) (fields m) s

open scoped Classical in
/-- Contracting on physical padded slots agrees exactly with contracting the six-party
maps on every motif. The private sums and the products are grouped by actual position. -/
theorem contract_placed (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R) :
    (∏ m, contract (w m) (F m)) =
      ∑ bits, ∏ v, G.placedFactor w positive F bits v := by
  classical
  simp_rw [contract_eq_absorb first, absorb]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (G.sharedSlotEquiv w positive) _ _ fun z => ?_
  simp only [placedFactor, Equiv.symm_apply_apply]
  rw [Fintype.prod_fiberwise (fun a : G.Motif × Site => G.roleSite first a.1 a.2)
    (fun a => siteFactor first (w a.1) (F a.1) (z a.1) a.2), Fintype.prod_prod_type]
  rfl

/-- A packed vertex factor only reads slot strings incident to that vertex. -/
theorem placedFactor_congr (next : Equiv.Perm T)
    (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R)
    (x y : (a : G.PaddedSlot first out) → BitString (G.paddedWidth w a)) (v : Position X T L)
    (agree : ∀ a, G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v →
      x a = y a) : G.placedFactor w positive F x v = G.placedFactor w positive F y v := by
  classical
  apply prod_congr rfl
  rintro ⟨⟨m, s⟩, hv⟩ _
  apply sum_congr rfl
  intro privateFields _
  apply prod_congr rfl
  rintro ⟨p, hp⟩ _
  congr 1
  funext e
  unfold readFields
  split
  · rfl
  next he =>
    let edge : Shared first := ⟨e.val, he⟩
    let pieces := sliceAtWidth _ (Fin.sum_balancedBlockSize (w m e.val) (positive edge))
    apply congrArg pieces.symm
    funext j
    apply agree
    have atSite : G.roleSite first m (site first p) = v := hp ▸ hv
    rcases e.property with hs | ht
    · exact Or.inl (by simpa only [paddedEnd, slotEnd, ite_true, hs] using atSite)
    · apply Or.inr
      simpa only [paddedEnd, slotEnd, Bool.false_eq_true, ite_false, ht] using atSite

/-- Fields available to a physical vertex, including its zero-width padding. -/
abbrev IncidentSlots (next : Equiv.Perm T) (v : Position X T L) :=
  {a : G.PaddedSlot first out //
    G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v}

/-- Local packed table in the actual incident-string interface. -/
def localTable (next : Equiv.Perm T)
    (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R) (v : Position X T L)
    (localBits : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth w a.val)) : R :=
  G.placedFactor w positive F (fun a =>
    if h : G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v then
      localBits ⟨a, h⟩ else fun _ => false) v

open scoped Classical in
/-- The product of six-party contractions is the network on the regularized physical
graph, with one local table per vertex and one shared string per actual slot. -/
theorem contract_localTable (next : Equiv.Perm T)
    (F : (m : G.Motif) → (p : Party) → SourceFields (w m) p → R) :
    (∏ m, contract (w m) (F m)) =
      ∑ bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth w a),
        ∏ v, G.localTable w positive next F v (fun a => bits a.val) := by
  classical
  rw [G.contract_placed w positive F]
  exact sum_congr rfl fun bits _ => prod_congr rfl fun v _ =>
    G.placedFactor_congr w positive next F _ _ v fun a h => by simp [h]

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
