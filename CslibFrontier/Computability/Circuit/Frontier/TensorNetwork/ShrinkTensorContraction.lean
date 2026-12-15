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

variable (w : Dart X T L d → ℕ) (hd : 0 < d) {first : Bool} {out : ℕ}
    (width : G.Motif → Supply → ℕ) (pos : ∀ e : Shared first, 0 < keptCount d out first e)
    (next : Equiv.Perm T)
    (original : (u : OldPosition X T L d) → G.OldArgs w u → R)
    (F : (m : G.Motif) → (p : Party) → BitString (targetWidth (O.demandAt w m) p) →
      SourceFields (width m) p → R)

/-- Evaluate the party maps on the old exterior fields belonging to their own party. -/
def partyMaps (x : (u : OldPosition X T L d) → G.OldArgs w u)
    (m : G.Motif) (p : Party) : SourceFields (width m) p → R :=
  F m p (O.fieldsAt w hd (srcField x) (dstField x) m p)

/-- Packed vertex tensor on its own actual incident slot fields. -/
def packedTensor (v : Position X T L)
    (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width a.val)) : R :=
  letI := fiberEnumeration (G := G) (w := w) first v
  ∑ a : G.FiberArgs w first v,
    (∏ u : {u // G.relocate first u = v}, original u.val (a u)) *
      G.localTable width pos next (partyMaps O w hd width F (extendArgs a)) v z

open scoped Classical in
/-- For fixed physical slots, the sum of all original half-wires factors over their new owners. -/
theorem sum_packedTensor (bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth width a)) :
    (∑ x : (u : OldPosition X T L d) → G.OldArgs w u,
      (∏ u, original u (x u)) * ∏ v, G.localTable width pos next
        (partyMaps O w hd width F x) v (fun a => bits a.val)) =
      ∏ v, packedTensor O w hd width pos next original F v (fun a => bits a.val) := by
  classical
  let loc (v : Position X T L) (a : G.FiberArgs w first v) :=
    G.localTable width pos next (partyMaps O w hd width F (extendArgs a)) v (fun k => bits k.val)
  refine Eq.trans ?_ (sum_relocate first original loc)
  refine sum_congr rfl fun x _ => congrArg (_ * ·) (prod_congr rfl fun v _ => ?_)
  apply table_congr
  intro m p h
  subst v
  exact congrArg (F m p) (fieldsAt_extend O hd first m p x)

open scoped Classical in
/-- Move the original vertex tensors into the actual packed graph for one joint
term. Every old half-wire is summed within the unique vertex that now owns it. -/
theorem contract_packedTensor :
    (∑ x : (u : OldPosition X T L d) → G.OldArgs w u,
      (∏ u, original u (x u)) * ∏ m, contract (width m) (partyMaps O w hd width F x m)) =
    ∑ bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth width a),
      ∏ v, packedTensor O w hd width pos next original F v (fun a => bits a.val) := by
  classical
  simp_rw [G.contract_localTable width pos next, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro bits _
  exact sum_packedTensor O w hd width pos next original F bits

/-- The old tensor network with a separate half-wire at each incident slot and the
original directed equality tensor between the outgoing and incoming ends. -/
def oldNetwork : R :=
  ∑ x : (u : OldPosition X T L d) → G.OldArgs w u,
    (∏ u, original u (x u)) *
      ∏ e, PortRefresh.tie (srcField x e) (G.move.symm_apply_apply e ▸ dstField x (G.move e))

open scoped Classical in
/-- A sum of single-motif conversions gives an exact sum of regularized tensor networks
with original tensors inside the packed vertices and a term-dependent cheaper layout. -/
theorem expand_oldNetwork (out : ℕ)
    (positive : ∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d out e)
    (I : G.Motif → Type) [∀ m, Fintype (I m)] (widths : (m : G.Motif) → I m → Supply → ℕ)
    (maps : (m : G.Motif) → (k : I m) → (p : Party) →
      BitString (targetWidth (O.demandAt w m) p) → SourceFields (widths m k) p → R)
    (one : ∀ m (x : TargetFields (O.demandAt w m)), demandKernel (O.demandAt w m) x =
      ∑ k, contract (widths m k) (fun p => maps m k p (x p))) :
    oldNetwork w original = ∑ k : (m : G.Motif) → I m,
      let width m := widths m (k m)
      let first := cheaperLayout width
      let h : ∀ e : Shared first, 0 < keptCount d out first e := fun e => by
        simpa [keptCount, e.property] using positive e.val
      ∑ bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth width a),
        ∏ v, packedTensor O w hd width h next original (fun m => maps m (k m)) v
          (fun a => bits a.val) := by
  classical
  unfold oldNetwork
  have expand (x : (u : OldPosition X T L d) → G.OldArgs w u) :
      (∏ e, PortRefresh.tie (R := R) (srcField x e)
          (G.move.symm_apply_apply e ▸ dstField x (G.move e))) =
      ∑ k : (m : G.Motif) → I m, ∏ m,
        contract (widths m (k m)) (fun p => maps m (k m) p
          (O.fieldsAt w hd (srcField x) (dstField x) m p)) := by
    rw [← O.demand_kernel_at w hd (srcField x) (dstField x)]
    simp_rw [one]
    exact Fintype.prod_sum _
  simp_rw [expand, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => contract_packedTensor O w hd _ _ next original _

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
