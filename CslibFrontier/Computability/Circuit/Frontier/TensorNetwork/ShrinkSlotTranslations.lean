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

Translating the old CD arc, without changing its supply type or subdivision index,
translates the new positions of both its ends. Padding obeys the same law. The
translation acts on the unweighted slot identifiers independently of field widths.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type} {d : ℕ} [AddGroup T] [AddCommGroup L] (G : Geometry X T L d)

/-- Shift only the last lane of an old dart. -/
def shiftDart (t : L) : Dart X T L d → Dart X T L d
  | (a, mask, h, j, g) => (a, mask, h, j, g + t)

/-- Shift only the last lane of a packed position. -/
def shiftPosition (t : L) : Position X T L → Position X T L
  | (x, j, g) => (x, j, g + t)

/-- A translated CD dart still has at least one thin end. -/
def shiftMotif (t : L) (m : G.Motif) : G.Motif := ⟨shiftDart t m.val, m.property⟩

/-- Translate every physical slot, including the source of a padding identifier. -/
def shiftSlot (t : L) {first : Bool} {out : ℕ} : G.PaddedSlot first out → G.PaddedSlot first out
  | .inl ⟨e, m, j⟩ => .inl ⟨e, G.shiftMotif t m, j⟩
  | .inr (v, j) => .inr (shiftPosition t v, j)

omit [AddGroup T] in
/-- A zero remaining-lane translation fixes each identifier. -/
theorem shiftSlot_zero {first : Bool} {out : ℕ} (a : G.PaddedSlot first out) :
    G.shiftSlot 0 a = a := by
  obtain ⟨e, ⟨⟨p, mask, h, j, g⟩, hm⟩, i⟩ | ⟨⟨v, t, g⟩, i⟩ := a <;>
    simp [shiftSlot, shiftMotif, shiftDart, shiftPosition]

omit [AddGroup T] in
/-- Consecutive translations of the same identifier add their displacements. -/
theorem shiftSlot_add (s t : L) {first : Bool} {out : ℕ} (a : G.PaddedSlot first out) :
    G.shiftSlot t (G.shiftSlot s a) = G.shiftSlot (s + t) a := by
  obtain ⟨e, ⟨⟨p, mask, h, j, g⟩, hm⟩, i⟩ | ⟨⟨v, l, g⟩, i⟩ := a <;>
    simp [shiftSlot, shiftMotif, shiftDart, shiftPosition, add_assoc]

variable (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
include commutes

omit [AddGroup T] in
private theorem move_shift (t : L) (e : Dart X T L d) :
    G.move (shiftDart t e) = shiftDart t (G.move e) := by
  obtain ⟨a, u, h, j, g⟩ := e
  change (_, _, _, _, G.rest a (g + t)) = (_, _, _, _, G.rest a g + t)
  rw [commutes]
  rfl

private theorem thinSite_shift (first : Bool) (t : L) (e : Dart X T L d) :
    G.thinSite first (shiftDart t e) = shiftPosition t (G.thinSite first e) := by
  obtain ⟨⟨x, i⟩, u, h, j, g⟩ := e
  cases first
  · change (_, _, G.rest (x, h) (g + t)) = (_, _, G.rest (x, h) g + t)
    rw [commutes]
    rfl
  · rfl

private theorem place_shift (first : Bool) (t : L) (e : Dart X T L d) :
    G.place first (shiftDart t e) = shiftPosition t (G.place first e) := by
  unfold place
  change (if G.thick e then _ else _) = _
  split
  · rfl
  · exact G.thinSite_shift commutes first t e

private theorem role_shift (first : Bool) (t : L) (m : G.Motif) (s : Site) :
    G.roleSite first (G.shiftMotif t m) s = shiftPosition t (G.roleSite first m s) := by
  have hc : G.thinEnd (G.shiftMotif t m) = shiftDart t (G.thinEnd m) := by
    unfold thinEnd
    change (if G.thick m.val then _ else _) = _
    split
    · exact G.move_shift commutes t m.val
    · rfl
  have hz : G.otherEnd (G.shiftMotif t m) = shiftDart t (G.otherEnd m) := by
    unfold otherEnd
    change (if G.thick m.val then _ else _) = _
    split
    · rfl
    · exact G.move_shift commutes t m.val
  cases s with
  | merged | opposite =>
    change G.thinSite _ (G.thinEnd (G.shiftMotif t m)) = shiftPosition _ (G.thinSite _ _)
    rw [hc, G.thinSite_shift commutes]
  | remote =>
    change G.place _ (G.otherEnd (G.shiftMotif t m)) = shiftPosition _ (G.place _ _)
    rw [hz, G.place_shift commutes]

/-- Both actual endpoints translate with the physical slot, in both layouts. -/
theorem paddedEnd_shift (first outgoing : Bool) (next : Equiv.Perm T) {out : ℕ} (t : L)
    (a : G.PaddedSlot first out) :
    G.paddedEnd next first outgoing (G.shiftSlot t a) =
      shiftPosition t (G.paddedEnd next first outgoing a) := by
  obtain ⟨e, m, j⟩ | ⟨v, j⟩ := a
  · exact G.role_shift commutes first t m _
  · cases outgoing <;> rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
