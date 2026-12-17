/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexTensors

/-!
# The packed vertex tensor for a joint shrinking term

A new vertex sums the half-wires of its relocated old tensors, multiplies their
entries, and contracts the local motif maps. Its only shared arguments are the
incident strings of the actual padded graph. Old external arguments may be fixed
arbitrarily throughout the identity.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout Finset

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)
    [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    {R : Type*} [CommSemiring R]

private theorem table_congr {first : Bool} {out : ℕ} (width : G.Motif → Supply → ℕ)
    (pos : ∀ e : Shared first, 0 < keptCount d out first e) (next : Equiv.Perm T)
    (F F' : (m : G.Motif) → (p : Party) → SourceFields (width m) p → R)
    (v : Position X T L) (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width a.val))
    (agree : ∀ m p, G.roleSite first m (site first p) = v → F m p = F' m p) :
    G.localTable width pos next F v z = G.localTable width pos next F' v z := by
  apply prod_congr rfl
  rintro ⟨⟨m, s⟩, hs⟩ _
  apply sum_congr rfl
  intro _ _
  apply prod_congr rfl
  rintro ⟨p, hp⟩ _
  exact congrFun (agree m p (hp ▸ hs)) _

variable (w : Dart X T L d → ℕ) {first : Bool} {out : ℕ}
    (width : G.Motif → Supply → ℕ) (pos : ∀ e : Shared first, 0 < keptCount d out first e)
    (next : Equiv.Perm T)
    (original : (u : OldPosition X T L d) → G.OldArgs w u → R)
    (F : (m : G.Motif) → (p : Party) → BitString (targetWidth (O.demandAt w m) p) →
      SourceFields (width m) p → R)

/-- Evaluate the party maps on the old exterior fields belonging to their own party. -/
def partyMaps (x : (u : OldPosition X T L d) → G.OldArgs w u)
    (m : G.Motif) (p : Party) : SourceFields (width m) p → R :=
  F m p (O.fieldsAt w (srcField x) (dstField x) m p)

/-- Packed vertex tensor on its own actual incident slot fields. -/
def packedTensor (v : Position X T L)
    (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width a.val)) : R :=
  letI := fiberEnumeration (G := G) (w := w) first v
  ∑ a : G.FiberArgs w first v,
    (∏ u : {u // G.relocate first u = v}, original u.val (a u)) *
      G.localTable width pos next (partyMaps O w width F (extendArgs a)) v z

open scoped Classical in
/-- For fixed physical slots, the sum of all original half-wires factors over their new owners. -/
theorem sum_packedTensor (bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth width a)) :
    (∑ x : (u : OldPosition X T L d) → G.OldArgs w u,
      (∏ u, original u (x u)) * ∏ v, G.localTable width pos next
        (partyMaps O w width F x) v (fun a => bits a.val)) =
      ∏ v, packedTensor O w width pos next original F v (fun a => bits a.val) := by
  classical
  let loc (v : Position X T L) (a : G.FiberArgs w first v) :=
    G.localTable width pos next (partyMaps O w width F (extendArgs a)) v (fun k => bits k.val)
  refine Eq.trans ?_ (sum_relocate first original loc)
  refine sum_congr rfl fun x _ => congrArg (_ * ·) (prod_congr rfl fun v _ => ?_)
  apply table_congr
  intro m p h
  subst v
  exact congrArg (F m p) (fieldsAt_extend O first m p x)

/-- The old tensor network with a separate half-wire at each incident slot and the
original directed equality tensor between the outgoing and incoming ends. -/
def oldNetwork : R :=
  ∑ x : (u : OldPosition X T L d) → G.OldArgs w u,
    (∏ u, original u (x u)) *
      ∏ e, PortRefresh.tie (srcField x e) (G.move.symm_apply_apply e ▸ dstField x (G.move e))

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
