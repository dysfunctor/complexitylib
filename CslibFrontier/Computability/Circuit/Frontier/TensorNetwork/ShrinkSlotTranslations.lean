/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPaddedRouting

/-!
# Translation of physical slot identifiers along the remaining lane

The last coordinate of every old dart of a shrinking geometry, its remaining lane, moves along
each old arc by a lane transport. When every lane transport commutes with translation,
translating the remaining lane of every old dart commutes with the old routing, with the
placement of an old position and with the role sites of a motif. Translating the remaining lane
of a physical slot identifier, which keeps its supply edge and slot index, therefore translates
both of its ends in the regularized layout. Padding identifiers obey the same law. The
translation acts on slot identifiers only; slot widths play no part.

## Main definitions

* `Geometry.shiftDart`, `Geometry.shiftPosition`, `Geometry.shiftMotif`: translation of the
  remaining lane of an old dart, of a packed position and of a motif.
* `Geometry.shiftSlot`: translation of a physical or padding slot identifier, an action of the
  lane group by `Geometry.shiftSlot_zero` and `Geometry.shiftSlot_add`.

## Main results

* `Geometry.shiftDart_shiftDart`, `Geometry.shiftDart_neg`, `Geometry.shiftDart_injective`,
  `Geometry.shiftPosition_injective`: composition, inverse and injectivity of the translations of
  darts and positions.
* `Geometry.move_laneShift`, `Geometry.thinEnd_laneShift`, `Geometry.place_laneShift`,
  `Geometry.roleSite_laneShift`: the old routing, the designated thin end, the placement and the
  role sites commute with translation.
* `Geometry.paddedEnd_laneShift`: both ends of a translated identifier are the translated ends.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d)

section Translation

variable [Add L]

/-- Shift only the remaining lane of an old dart. -/
def shiftDart (t : L) : Dart X T L d → Dart X T L d
  | (a, mask, h, j, g) => (a, mask, h, j, g + t)

/-- Shift only the remaining lane of a packed position. -/
def shiftPosition (t : L) : Position X T L → Position X T L
  | (x, j, g) => (x, j, g + t)

/-- Shift only the remaining lane of a motif. The shifted dart and its routed image keep their
thickness, so it is again a motif. -/
def shiftMotif (t : L) (m : G.Motif) : G.Motif := ⟨shiftDart t m.val, m.property⟩

/-- Translate the remaining lane of a slot identifier: the motif of a physical slot, or the source
position of a padding slot. -/
def shiftSlot (t : L) {first : Bool} {out : ℕ} : G.PaddedSlot first out → G.PaddedSlot first out
  | .inl ⟨e, m, j⟩ => .inl ⟨e, G.shiftMotif t m, j⟩
  | .inr (v, j) => .inr (shiftPosition t v, j)

end Translation

/-- Consecutive translations of an old dart add their displacements. -/
theorem shiftDart_shiftDart [AddSemigroup L] (s t : L) (e : Dart X T L d) :
    shiftDart t (shiftDart s e) = shiftDart (s + t) e := by
  obtain ⟨a, mask, h, k, g⟩ := e
  simp [shiftDart, add_assoc]

/-- Translating an old dart back undoes the translation. -/
theorem shiftDart_neg [AddGroup L] (t : L) (e : Dart X T L d) :
    shiftDart (-t) (shiftDart t e) = e := by
  obtain ⟨a, mask, h, k, g⟩ := e
  simp [shiftDart]

/-- Translation of the remaining lane is injective on old darts. -/
theorem shiftDart_injective [Add L] [IsRightCancelAdd L] (t : L) :
    Function.Injective (shiftDart (X := X) (T := T) (d := d) t) := by
  rintro ⟨a, m, h, k, g⟩ ⟨a', m', h', k', g'⟩ hh
  simp only [shiftDart, Prod.mk.injEq, add_left_inj] at hh
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hh
  rfl

/-- Translation of the remaining lane is injective on packed positions. -/
theorem shiftPosition_injective [Add L] [IsRightCancelAdd L] (t : L) :
    Function.Injective (shiftPosition (X := X) (T := T) t) := by
  rintro ⟨x, k, g⟩ ⟨x', k', g'⟩ h
  simp only [shiftPosition, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- A zero remaining-lane translation fixes each identifier. -/
theorem shiftSlot_zero [AddZeroClass L] {first : Bool} {out : ℕ} (a : G.PaddedSlot first out) :
    G.shiftSlot 0 a = a := by
  obtain ⟨e, ⟨⟨p, mask, h, j, g⟩, hm⟩, i⟩ | ⟨⟨v, t, g⟩, i⟩ := a <;>
    simp [shiftSlot, shiftMotif, shiftDart, shiftPosition]

/-- Consecutive translations of the same identifier add their displacements. -/
theorem shiftSlot_add [AddSemigroup L] (s t : L) {first : Bool} {out : ℕ}
    (a : G.PaddedSlot first out) :
    G.shiftSlot t (G.shiftSlot s a) = G.shiftSlot (s + t) a := by
  obtain ⟨e, ⟨⟨p, mask, h, j, g⟩, hm⟩, i⟩ | ⟨⟨v, l, g⟩, i⟩ := a <;>
    simp [shiftSlot, shiftMotif, shiftDart, shiftPosition, add_assoc]

variable [Add L] [AddGroup T] (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
include commutes

omit [AddGroup T] in
/-- The old routing commutes with translation of the remaining lane. -/
theorem move_laneShift (t : L) (e : Dart X T L d) :
    G.move (shiftDart t e) = shiftDart t (G.move e) := by
  obtain ⟨a, u, h, j, g⟩ := e
  change (_, _, _, _, G.rest a (g + t)) = (_, _, _, _, G.rest a g + t)
  rw [commutes]
  rfl

omit [AddGroup T] in
/-- The designated thin end of a translated motif is the translated thin end. -/
theorem thinEnd_laneShift (t : L) (m : G.Motif) :
    G.thinEnd (G.shiftMotif t m) = shiftDart t (G.thinEnd m) := by
  unfold thinEnd
  change (if G.thick m.val then _ else _) = _
  split
  · exact G.move_laneShift commutes t m.val
  · rfl

omit [AddGroup T] in
private theorem otherEnd_laneShift (t : L) (m : G.Motif) :
    G.otherEnd (G.shiftMotif t m) = shiftDart t (G.otherEnd m) := by
  unfold otherEnd
  change (if G.thick m.val then _ else _) = _
  split
  · rfl
  · exact G.move_laneShift commutes t m.val

private theorem thinSite_laneShift (first : Bool) (t : L) (e : Dart X T L d) :
    G.thinSite first (shiftDart t e) = shiftPosition t (G.thinSite first e) := by
  obtain ⟨⟨x, i⟩, u, h, j, g⟩ := e
  cases first
  · change (_, _, G.rest (x, h) (g + t)) = (_, _, G.rest (x, h) g + t)
    rw [commutes]
    rfl
  · rfl

/-- The placement of an old position commutes with translation of the remaining lane. -/
theorem place_laneShift (first : Bool) (t : L) (e : Dart X T L d) :
    G.place first (shiftDart t e) = shiftPosition t (G.place first e) := by
  unfold place
  change (if G.thick e then _ else _) = _
  split
  · rfl
  · exact G.thinSite_laneShift commutes first t e

/-- The role sites of a motif translate with the motif. -/
theorem roleSite_laneShift (first : Bool) (t : L) (m : G.Motif) (s : Site) :
    G.roleSite first (G.shiftMotif t m) s = shiftPosition t (G.roleSite first m s) := by
  cases s with
  | merged | opposite =>
    change G.thinSite _ (G.thinEnd (G.shiftMotif t m)) = shiftPosition _ (G.thinSite _ _)
    rw [G.thinEnd_laneShift commutes, G.thinSite_laneShift commutes]
  | remote =>
    change G.place _ (G.otherEnd (G.shiftMotif t m)) = shiftPosition _ (G.place _ _)
    rw [G.otherEnd_laneShift commutes, G.place_laneShift commutes]

/-- Both actual endpoints translate with the physical slot, in both layouts. -/
theorem paddedEnd_laneShift (first outgoing : Bool) (next : Equiv.Perm T) {out : ℕ} (t : L)
    (a : G.PaddedSlot first out) :
    G.paddedEnd next first outgoing (G.shiftSlot t a) =
      shiftPosition t (G.paddedEnd next first outgoing a) := by
  obtain ⟨e, m, j⟩ | ⟨v, j⟩ := a
  · exact G.roleSite_laneShift commutes first t m _
  · cases outgoing <;> rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
