/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkOldWireKernel
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexPlacement

/-!
# Locality of the exterior half-wires at the packed positions

Both ends of every thick arc in a bundle are placed with the corresponding AB maps.
The C and D maps read the old tensors at their own physical images even when the
old direction is reversed. Thus each party's whole exterior argument is unchanged
when only old half-wires outside its packed vertex vary.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)

/-- The selected end of every thick dart is at the same packed bundle position. -/
theorem place_heavyEnd (first side : Bool) (b : Bundle X T L d) (j : Fin (quarter d)) :
    let e := O.abArc b j
    G.place first (if side then e else G.move e) = (G.endSlots side b).1 := by
  let arc := O.heavy b j
  have ht := arc.val.property
  have hb := arc.property
  change G.heavyBundle arc.val = b at hb
  dsimp only
  cases side
  · change G.place first (G.move arc.val.val) = _
    rw [place, ite_eq_left ht.2]
    exact congrArg (fun k => (G.endSlots false k).1) hb
  · change G.place first arc.val.val = _
    rw [place, ite_eq_left ht.1]
    exact congrArg (fun k => (G.endSlots true k).1) hb

/-- Parties A and B occupy the packed positions of the thick ends of this bundle. -/
theorem roleSite_AB (first side : Bool) (b : Bundle X T L d) (i : Fin (3 * quarter d)) :
    G.roleSite first (O.motif b i).val (site first (if side then .a else .b)) =
      (G.endSlots side b).1 := by
  have h := (O.motif b i).property
  cases first <;> cases side <;> simp [site, roleSite, h]

/-- Agreement of outgoing and incoming old half-wires at a packed position. -/
def AgreeAt (first : Bool) (v : Position X T L) (w : Dart X T L d → ℕ)
    (s s' : (e : Dart X T L d) → BitString (w e))
    (t t' : (z : Dart X T L d) → BitString (w (G.move.symm z))) : Prop :=
  (∀ e, G.relocate first (oldPosition e) = v → s e = s' e) ∧
    ∀ z, G.relocate first (oldPosition z) = v → t z = t' z

/-- Each party's actual exterior field uses only old half-wires placed at that site.
This includes AB slices crossing the boundaries between consecutive thick wires. -/
theorem exterior_congr_at (hd : 0 < d) (first : Bool) (w : Dart X T L d → ℕ)
    (s s' : (e : Dart X T L d) → BitString (w e))
    (t t' : (z : Dart X T L d) → BitString (w (G.move.symm z)))
    (b : Bundle X T L d) (i : Fin (3 * quarter d)) (p : Party)
    (agree : AgreeAt (G := G) first (G.roleSite first (O.motif b i).val (site first p)) w
      s s' t t') :
    O.exterior w hd s t b i p = O.exterior w hd s' t' b i p := by
  let m := (O.motif b i).val
  let v := G.roleSite first m (site first p)
  let incoming (tt : (z : Dart X T L d) → BitString (w (G.move.symm z))) (e : Dart X T L d) :
      BitString (w e) := G.move.symm_apply_apply e ▸ tt (G.move e)
  have hs (e) (h : G.place first e = v) : s e = s' e := agree.1 e h
  have ht (e) (h : G.place first (G.move e) = v) : incoming t e = incoming t' e := by
    simp only [incoming, agree.2 (G.move e) h]
  have ha (hp : p = .a) : (fun j => s (O.abArc b j)) = fun j => s' (O.abArc b j) := by
    funext j
    exact hs _ ((place_heavyEnd O first true b j).trans (by simpa [v, m, hp] using
      (roleSite_AB O first true b i).symm))
  have hb (hp : p = .b) :
      (fun j => incoming t (O.abArc b j)) = fun j => incoming t' (O.abArc b j) := by
    funext j
    exact ht _ ((place_heavyEnd O first false b j).trans (by simpa [v, m, hp] using
      (roleSite_AB O first false b i).symm))
  have hc : G.place first (G.thinEnd m) = G.roleSite first m (site first .c) :=
    G.place_thinEnd first m
  have hd' : G.place first (G.otherEnd m) = G.roleSite first m (site first .d) := rfl
  cases p with
  | a => exact congrArg (fun z => bundlePieces (w ∘ O.abArc b) _ z i) (ha rfl)
  | b => exact congrArg (fun z => bundlePieces (w ∘ O.abArc b) _ z i) (hb rfl)
  | c =>
    change (if G.thick m.val then incoming t m.val else s m.val) =
      (if G.thick m.val then incoming t' m.val else s' m.val)
    cases h : G.thick m.val
    · exact hs _ (by simpa [thinEnd, h] using hc)
    · exact ht _ (by simpa [thinEnd, h] using hc)
  | d =>
    change (if G.thick m.val then s m.val else incoming t m.val) =
      (if G.thick m.val then s' m.val else incoming t' m.val)
    cases h : G.thick m.val
    · exact ht _ (by simpa [otherEnd, h] using hd')
    · exact hs _ (by simpa [otherEnd, h] using hd')
  | m | n => rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
