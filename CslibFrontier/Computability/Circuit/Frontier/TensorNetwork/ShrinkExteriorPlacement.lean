/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkOldWireKernel
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalSlots

/-!
# Locality of the exterior half-wires at the packed positions

Both ends of every thick arc of a bundle sit at that bundle's end slots, where parties A and B
are placed. The C and D parties read each motif's old arc at its own physical image, even when
the arc's old direction is reversed. Thus each party's exterior field depends only on the old
half-wires of the darts at its packed position: other widths and half-wires may vary.

## Main results

* `Geometry.BundleOrder.place_abArc_eq_roleSite` places either end of every thick arc of a
  bundle at the site of party A or B.
* `Geometry.BundleOrder.exterior_heq_at` shows that each party's exterior field depends only on
  the old half-wires at that party's packed position.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

/-- Bit strings of two widths are heterogeneously equal only when the widths agree. -/
private theorem width_eq_of_heq {m n : ℕ} {x : BitString m} {y : BitString n} (h : HEq x y) :
    m = n := by
  have hc := Fintype.card_congr (Equiv.cast (type_eq_of_heq h))
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hc
  exact Nat.pow_right_injective le_rfl hc

/-- The balanced pieces of two bundles agree when their strings agree. -/
private theorem bundlePieces_heq {h q : ℕ} {thick thick' : Fin h → ℕ} (hq hq' : 0 < q)
    {x : (j : Fin h) → BitString (thick j)} {x' : (j : Fin h) → BitString (thick' j)}
    (hx : ∀ j, HEq (x j) (x' j)) (i : Fin q) :
    HEq (bundlePieces thick hq x i) (bundlePieces thick' hq' x' i) := by
  obtain rfl : thick = thick' := funext fun j => width_eq_of_heq (hx j)
  obtain rfl : x = x' := funext fun j => eq_of_heq (hx j)
  rfl

namespace Geometry.BundleOrder

variable {X T L : Type*} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)

private theorem place_abArc (first side : Bool) (b : Bundle X T L d) (j : Fin (quarter d)) :
    G.place first (if side then O.abArc b j else G.move (O.abArc b j)) =
      (G.endSlots side b).1 := by
  let arc := O.heavy b j
  have ht := arc.val.property
  have hb := arc.property
  change G.heavyBundle arc.val = b at hb
  cases side
  · change G.place first (G.move arc.val.val) = _
    rw [place, ite_eq_left ht.2]
    exact congrArg (fun k => (G.endSlots false k).1) hb
  · change G.place first arc.val.val = _
    rw [place, ite_eq_left ht.1]
    exact congrArg (fun k => (G.endSlots true k).1) hb

private theorem roleSite_motif (first side : Bool) (b : Bundle X T L d)
    (i : Fin (3 * quarter d)) :
    G.roleSite first (O.motif b i).val (site first (if side then .a else .b)) =
      (G.endSlots side b).1 := by
  have h := (O.motif b i).property
  cases first <;> cases side <;> simp [site, roleSite, h]

/-- The outgoing end of every thick arc of a bundle is at the site of party A, and the incoming
end at the site of party B, in every motif assigned to that bundle. -/
theorem place_abArc_eq_roleSite (first side : Bool) (b : Bundle X T L d)
    (i : Fin (3 * quarter d)) (j : Fin (quarter d)) :
    G.place first (if side then O.abArc b j else G.move (O.abArc b j)) =
      G.roleSite first (O.motif b i).val (site first (if side then .a else .b)) :=
  (O.place_abArc first side b j).trans (O.roleSite_motif first side b i).symm

/-- **Width-local exterior fields.** The exterior field of a party depends only on the old
half-wires of the darts at that party's packed position `v`. The widths may differ elsewhere;
at `v` they agree because the half-wires there do. This includes AB slices crossing the
boundaries between consecutive thick wires. -/
theorem exterior_heq_at (first : Bool) {w w' : Dart X T L d → ℕ}
    (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z)))
    (src' : (e : Dart X T L d) → BitString (w' e))
    (dst' : (z : Dart X T L d) → BitString (w' (G.move.symm z)))
    (b : Bundle X T L d) (i : Fin (3 * quarter d)) (p : Party) {v : Position X T L}
    (hv : G.roleSite first (O.motif b i).val (site first p) = v)
    (hs : ∀ e, G.place first e = v → HEq (src e) (src' e))
    (ht : ∀ z, G.place first z = v → HEq (dst z) (dst' z)) :
    HEq (O.exterior w src dst b i p) (O.exterior w' src' dst' b i p) := by
  let m := (O.motif b i).val
  have hin (e) (h : G.place first (G.move e) = v) :
      HEq (G.move.symm_apply_apply e ▸ dst (G.move e) : BitString (w e))
        (G.move.symm_apply_apply e ▸ dst' (G.move e) : BitString (w' e)) :=
    (eqRec_heq (φ := fun x => BitString (w x)) _ _).trans
      ((ht _ h).trans (eqRec_heq (φ := fun x => BitString (w' x)) _ _).symm)
  have heavy (side : Bool) (hp : p = if side then .a else .b) (j : Fin (quarter d)) :
      G.place first (if side then O.abArc b j else G.move (O.abArc b j)) = v :=
    (O.place_abArc_eq_roleSite first side b i j).trans (hp ▸ hv)
  cases p with
  | a => exact bundlePieces_heq _ _ (fun j => hs _ (heavy true rfl j)) i
  | b => exact bundlePieces_heq _ _ (fun j => hin _ (heavy false rfl j)) i
  | c =>
    change HEq (if G.thick m.val then (G.move.symm_apply_apply m.val ▸ dst (G.move m.val) :
        BitString (w m.val)) else src m.val)
      (if G.thick m.val then (G.move.symm_apply_apply m.val ▸ dst' (G.move m.val) :
        BitString (w' m.val)) else src' m.val)
    have hc : G.place first (G.thinEnd m) = v := (G.place_thinEnd first m).trans hv
    cases h : G.thick m.val
    · exact hs _ (by simpa [thinEnd, h] using hc)
    · exact hin _ (by simpa [thinEnd, h] using hc)
  | d =>
    change HEq (if G.thick m.val then src m.val else
        (G.move.symm_apply_apply m.val ▸ dst (G.move m.val) : BitString (w m.val)))
      (if G.thick m.val then src' m.val else
        (G.move.symm_apply_apply m.val ▸ dst' (G.move m.val) : BitString (w' m.val)))
    have hd : G.place first (G.otherEnd m) = v := hv
    cases h : G.thick m.val
    · exact hin _ (by simpa [otherEnd, h] using hd)
    · exact hs _ (by simpa [otherEnd, h] using hd)
  | m | n => exact HEq.rfl

end Geometry.BundleOrder

end Cslib.Circuits.Frontier.ShrinkPacking
