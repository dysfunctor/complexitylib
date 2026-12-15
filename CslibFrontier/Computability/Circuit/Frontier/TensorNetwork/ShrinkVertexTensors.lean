/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkExteriorPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalExpansion

/-!
# Contracting the old vertex tensors inside their new positions

Each old vertex contributes all its incoming and outgoing half-wires to one new
position. Regroup a sum over these independent half-wires into one sum per new
vertex. The six-party exterior arguments of a party are local to its assigned site.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout Finset

variable {X T L : Type} {d : ℕ} (G : Geometry X T L d) [AddGroup T]

/-- The chosen incidence of an old vertex in its own incoming or outgoing numbering. -/
def incidentDart : OldPosition X T L d → Fin d → Dart X T L d
  | (x, lane), i => ((x, i), lane)

/-- Independent outgoing and incoming half-wire fields of one original tensor. -/
abbrev OldArgs (w : Dart X T L d → ℕ) (u : OldPosition X T L d) :=
  ((i : Fin d) → BitString (w (incidentDart u i))) ×
    ((i : Fin d) → BitString (w (G.move.symm (incidentDart u i))))

variable {G} {w : Dart X T L d → ℕ}

/-- Source string read from the old tensor that owns the outgoing dart. -/
def srcField (x : (u : OldPosition X T L d) → G.OldArgs w u) :
    (e : Dart X T L d) → BitString (w e)
  | ((v, i), lane) => (x (v, lane)).1 i

/-- Destination string read at the original incoming slot. -/
def dstField (x : (u : OldPosition X T L d) → G.OldArgs w u) :
    (z : Dart X T L d) → BitString (w (G.move.symm z))
  | ((v, i), lane) => (x (v, lane)).2 i

/-- The local assignments of all old tensors packed into one vertex. -/
abbrev FiberArgs (G : Geometry X T L d) (w : Dart X T L d → ℕ)
    (first : Bool) (v : Position X T L) :=
  (a : {u // G.relocate first u = v}) → G.OldArgs w a.val

variable [DecidableEq X] [DecidableEq T] [DecidableEq L]

/-- Extend a local assignment by zero fields away from its own vertex. -/
def extendArgs {first : Bool} {v : Position X T L} (a : G.FiberArgs w first v)
    (u : OldPosition X T L d) : G.OldArgs w u :=
  if h : G.relocate first u = v then a ⟨u, h⟩ else (fun _ _ => false, fun _ _ => false)

private theorem local_agree (first : Bool) (v : Position X T L)
    (x : (u : OldPosition X T L d) → G.OldArgs w u) :
    let y := extendArgs (fun a : {u // G.relocate first u = v} => x a.val)
    AgreeAt (G := G) first v w (srcField x) (srcField y) (dstField x) (dstField y) := by
  constructor <;> rintro ⟨⟨z, i⟩, lane⟩ h <;>
    change G.relocate first (z, lane) = v at h <;> simp [srcField, dstField, extendArgs, h] <;> rfl

variable [Fintype X] [Fintype T] [Fintype L] {R : Type*} [CommSemiring R]

/-- Enumerate all old half-wire assignments at a specific packed vertex. -/
@[instance_reducible] def fiberEnumeration (first : Bool) (v : Position X T L) :
    Fintype (G.FiberArgs w first v) :=
  letI : DecidableEq {u // G.relocate first u = v} := fun a b =>
    decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm
  inferInstanceAs (Fintype ((a : {u // G.relocate first u = v}) → G.OldArgs w a.val))

open scoped Classical in
/-- Sum every old vertex factor inside its new position. The supplied local weight
can depend on its site's old half-wires as well as fixed external arguments. -/
theorem sum_relocate (first : Bool) (original : (u : OldPosition X T L d) → G.OldArgs w u → R)
    (localWeight : (v : Position X T L) → G.FiberArgs w first v → R) :
    letI (v : Position X T L) := fiberEnumeration (G := G) (w := w) first v
    (∑ x : (u : OldPosition X T L d) → G.OldArgs w u,
      (∏ u, original u (x u)) * ∏ v, localWeight v (fun a => x a.val)) =
    ∏ v, ∑ a : G.FiberArgs w first v,
      (∏ u : {u // G.relocate first u = v}, original u.val (a u)) * localWeight v a := by
  classical
  let (v : Position X T L) := fiberEnumeration (G := G) (w := w) first v
  rw [Fintype.prod_sum]
  let eqv : ((u : OldPosition X T L d) → G.OldArgs w u) ≃ ((v : Position X T L) →
      G.FiberArgs w first v) := Equiv.piCongrFiberwise (f := G.relocate first) fun _ => Equiv.refl _
  apply Fintype.sum_equiv eqv
  intro x
  rw [prod_mul_distrib]
  simp only [eqv, Equiv.piCongrFiberwise_apply, Equiv.refl_apply]
  rw [Fintype.prod_fiberwise (G.relocate first) (fun u => original u (x u))]

variable (O : G.BundleOrder) (hd : 0 < d)

omit [Fintype X] [Fintype T] [Fintype L] in
/-- Replacing off-site old half-wires by zero preserves the exterior field read by
a packed six-party map, in the actual CD numbering. -/
theorem fieldsAt_extend (first : Bool) (m : G.Motif) (p : Party)
    (x : (u : OldPosition X T L d) → G.OldArgs w u) :
    let v := G.roleSite first m (site first p)
    let y := extendArgs (fun a : {u // G.relocate first u = v} => x a.val)
    O.fieldsAt w hd (srcField x) (dstField x) m p =
      O.fieldsAt w hd (srcField y) (dstField y) m p := by
  let bi := O.motifOrder.symm m
  have hm : (O.motif bi.1 bi.2).val = m := O.motifOrder.apply_symm_apply m
  apply exterior_congr_at O hd first w _ _ _ _ bi.1 bi.2 p
  rw [hm]
  exact local_agree first _ x

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
