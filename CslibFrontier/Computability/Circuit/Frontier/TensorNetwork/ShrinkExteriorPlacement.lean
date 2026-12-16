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
the arc's old direction is reversed. Thus each party's exterior field depends only on the widths
and old half-wires of the darts at its packed position: other widths and half-wires may vary.

## Main definitions

* `WidthsAgreeAt` says that two width assignments agree at every dart that starts or ends at a
  given packed position.

## Main results

* `place_abArc_eq_roleSite` places either end of every thick arc of a bundle at the site of
  party A or B.
* `exterior_heq_at` shows that each party's exterior field depends only on the widths and old
  half-wires at that party's packed position.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

/-- The balanced pieces of two equal bundles agree when their strings agree. -/
private theorem bundlePieces_heq {h q : ℕ} {thick thick' : Fin h → ℕ} (ht : thick = thick')
    (hq hq' : 0 < q) {x : (j : Fin h) → BitString (thick j)}
    {x' : (j : Fin h) → BitString (thick' j)} (hx : ∀ j, HEq (x j) (x' j)) (i : Fin q) :
    HEq (bundlePieces thick hq x i) (bundlePieces thick' hq' x' i) := by
  subst ht
  obtain rfl : x = x' := funext fun j => eq_of_heq (hx j)
  rfl

namespace Geometry

variable {X T L : Type*} {d : ℕ} [AddGroup T] {G : Geometry X T L d}

/-- Two width assignments agree at every dart that starts or ends at the packed position `v`. -/
@[expose] def WidthsAgreeAt (first : Bool) (v : Position X T L) (w w' : Dart X T L d → ℕ) :
    Prop :=
  ∀ e, G.place first e = v ∨ G.place first (G.move e) = v → w e = w' e

variable (O : G.BundleOrder)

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
  (place_abArc O first side b j).trans (roleSite_motif O first side b i).symm

/-- **Width-local exterior fields.** The exterior field of a party depends only on the widths
and old half-wires of the darts at that party's packed position `v`. This includes AB slices
crossing the boundaries between consecutive thick wires. -/
theorem exterior_heq_at (first : Bool) {w w' : Dart X T L d → ℕ}
    (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z)))
    (src' : (e : Dart X T L d) → BitString (w' e))
    (dst' : (z : Dart X T L d) → BitString (w' (G.move.symm z)))
    (b : Bundle X T L d) (i : Fin (3 * quarter d)) (p : Party) {v : Position X T L}
    (hv : G.roleSite first (O.motif b i).val (site first p) = v)
    (hw : G.WidthsAgreeAt first v w w')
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
    (place_abArc_eq_roleSite O first side b i j).trans (hp ▸ hv)
  cases p with
  | a =>
    have hab : w ∘ O.abArc b = w' ∘ O.abArc b :=
      funext fun j => hw _ (Or.inl (heavy true rfl j))
    exact bundlePieces_heq hab _ _ (fun j => hs _ (heavy true rfl j)) i
  | b =>
    have hab : w ∘ O.abArc b = w' ∘ O.abArc b :=
      funext fun j => hw _ (Or.inr (heavy false rfl j))
    exact bundlePieces_heq hab _ _ (fun j => hin _ (heavy false rfl j)) i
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

end Geometry

end Cslib.Circuits.Frontier.ShrinkPacking
