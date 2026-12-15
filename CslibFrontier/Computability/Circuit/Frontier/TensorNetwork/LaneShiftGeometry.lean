/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkSlotTranslations
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkOldWireKernel
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource

/-!
# Translating the remaining lane of a shrinking geometry

Translating the remaining lane of every old dart commutes with the routing of a shrinking
geometry whose lane transports commute with translation. It therefore translates the bundles,
the old positions, the placements, the role sites of the motifs and the old CD endpoints, and it
permutes the thick wires and the motifs of the bundles.

## Main definitions

* `Geometry.shiftBundle`, `Geometry.shiftOld`: translation of a bundle and of an old position.
* `Geometry.shiftHeavy`: translation of a thick–thick wire.
* `Geometry.dartShift`, `Geometry.motifShift`, `Geometry.heavyShift`: the translations as
  permutations.

## Main results

* `Geometry.move_laneShift`, `Geometry.place_laneShift`, `Geometry.roleSite_laneShift`: the
  routing, the placement and the role sites commute with translation.
* `Geometry.assignedBundle_laneShift`, `Geometry.heavyBundle_laneShift`: translation of the bundle
  of a motif and of a thick wire.
* `Geometry.relocate_laneShift`, `Geometry.cdDart_laneShift`: translation of the relocation of an
  old position and of the old CD endpoint of a motif.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type} {d : ℕ} [AddGroup T] [AddCommGroup L] (G : Geometry X T L d)

/-- Shift only the last lane of a bundle. -/
def shiftBundle (t : L) : Bundle X T L d → Bundle X T L d
  | (a, k, g) => (a, k, g + t)

/-- Shift only the last lane of an old position. -/
def shiftOld (t : L) : OldPosition X T L d → OldPosition X T L d
  | (x, mask, h, k, g) => (x, mask, h, k, g + t)

omit [AddGroup T] in
theorem shiftDart_shiftDart (s t : L) (e : Dart X T L d) :
    shiftDart t (shiftDart s e) = shiftDart (s + t) e := by
  obtain ⟨a, mask, h, k, g⟩ := e
  simp [shiftDart, add_assoc]

omit [AddGroup T] in
theorem shiftDart_neg (t : L) (e : Dart X T L d) : shiftDart (-t) (shiftDart t e) = e := by
  obtain ⟨a, mask, h, k, g⟩ := e
  simp [shiftDart]

omit [AddGroup T] in
theorem shiftDart_injective (t : L) : Function.Injective (shiftDart (X := X) (T := T) (d := d) t) :=
  fun a b h => by simpa only [shiftDart_neg] using congrArg (shiftDart (-t)) h

omit [AddGroup T] in
theorem shiftPosition_injective (t : L) :
    Function.Injective (shiftPosition (X := X) (T := T) t) := by
  rintro ⟨x, k, g⟩ ⟨x', k', g'⟩ h
  simp only [shiftPosition, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

omit [AddGroup T] in
theorem shiftBundle_neg (t : L) (b : Bundle X T L d) : shiftBundle (-t) (shiftBundle t b) = b := by
  obtain ⟨a, k, g⟩ := b
  simp [shiftBundle]

omit [AddGroup T] in
theorem shiftBundle_neg' (t : L) (b : Bundle X T L d) : shiftBundle t (shiftBundle (-t) b) = b := by
  obtain ⟨a, k, g⟩ := b
  simp [shiftBundle]

theorem key_laneShift (t : L) (e : Dart X T L d) :
    G.key (shiftDart t e) = shiftBundle t (G.key e) := by
  obtain ⟨⟨x, i⟩, mask, h, k, g⟩ := e
  rfl

omit [AddGroup T] in
theorem thick_laneShift (t : L) (e : Dart X T L d) :
    G.thick (shiftDart t e) = G.thick e := by
  obtain ⟨⟨x, i⟩, mask, h, k, g⟩ := e
  rfl

omit [AddGroup T] in
theorem representative_laneShift (t : L) (u : OldPosition X T L d) :
    representative (shiftOld t u) = shiftDart t (representative u) := by
  obtain ⟨x, mask, h, k, g⟩ := u
  rfl

omit [AddGroup T] in
theorem oldPosition_laneShift (t : L) (e : Dart X T L d) :
    oldPosition (shiftDart t e) = shiftOld t (oldPosition e) := by
  obtain ⟨⟨x, i⟩, mask, h, k, g⟩ := e
  rfl

omit [AddGroup T] in
theorem incidentDart_laneShift (t : L) (u : OldPosition X T L d) (i : Fin d) :
    incidentDart (shiftOld t u) i = shiftDart t (incidentDart u i) := by
  obtain ⟨x, mask, h, k, g⟩ := u
  rfl

omit [AddGroup T] in
/-- Translation of the remaining lane as a permutation of the old darts. -/
def dartShift (t : L) : Equiv.Perm (Dart X T L d) where
  toFun := shiftDart t
  invFun := shiftDart (-t)
  left_inv := shiftDart_neg t
  right_inv e := by simpa using shiftDart_neg (-t) e

omit [AddGroup T] in
theorem cdIncoming_laneShift (t : L) (m : G.Motif) (atC : Bool) :
    G.cdIncoming (G.shiftMotif t m) atC = G.cdIncoming m atC := by
  unfold cdIncoming
  change (if atC then G.thick (shiftDart t m.val) else !G.thick (shiftDart t m.val)) = _
  rw [G.thick_laneShift]

variable (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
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
theorem move_symm_laneShift (t : L) (e : Dart X T L d) :
    G.move.symm (shiftDart t e) = shiftDart t (G.move.symm e) := by
  apply G.move.injective
  rw [Equiv.apply_symm_apply, G.move_laneShift commutes, Equiv.apply_symm_apply]

omit [AddGroup T] in
/-- Both numberings of the bundles commute with translation. -/
theorem endSlots_laneShift (first : Bool) (t : L) (b : Bundle X T L d) :
    G.endSlots first (shiftBundle t b) = Prod.map (shiftPosition t) id (G.endSlots first b) := by
  obtain ⟨⟨x, i⟩, k, g⟩ := b
  cases first
  · change ((_, _, G.rest (x, i) (g + t)), _) = ((_, _, G.rest (x, i) g + t), _)
    rw [commutes]
    rfl
  · rfl

theorem thinSite_laneShift (first : Bool) (t : L) (e : Dart X T L d) :
    G.thinSite first (shiftDart t e) = shiftPosition t (G.thinSite first e) := by
  unfold thinSite
  rw [key_laneShift, G.endSlots_laneShift commutes]
  rfl

theorem place_laneShift (first : Bool) (t : L) (e : Dart X T L d) :
    G.place first (shiftDart t e) = shiftPosition t (G.place first e) := by
  unfold place
  rw [G.thick_laneShift]
  split
  · obtain ⟨⟨x, i⟩, mask, h, k, g⟩ := e
    rfl
  · exact G.thinSite_laneShift commutes first t e

omit [AddGroup T] in
theorem thinEnd_laneShift (t : L) (m : G.Motif) :
    G.thinEnd (G.shiftMotif t m) = shiftDart t (G.thinEnd m) := by
  unfold thinEnd
  change (if G.thick (shiftDart t m.val) then _ else _) = _
  rw [G.thick_laneShift]
  split
  · exact G.move_laneShift commutes t m.val
  · rfl

omit [AddGroup T] in
theorem otherEnd_laneShift (t : L) (m : G.Motif) :
    G.otherEnd (G.shiftMotif t m) = shiftDart t (G.otherEnd m) := by
  unfold otherEnd
  change (if G.thick (shiftDart t m.val) then _ else _) = _
  rw [G.thick_laneShift]
  split
  · rfl
  · exact G.move_laneShift commutes t m.val

theorem assignedBundle_laneShift (t : L) (m : G.Motif) :
    G.assignedBundle (G.shiftMotif t m) = shiftBundle t (G.assignedBundle m) := by
  unfold assignedBundle
  rw [G.thinEnd_laneShift commutes, key_laneShift]

/-- The role sites of a motif translate with the motif. -/
theorem roleSite_laneShift (first : Bool) (t : L) (m : G.Motif) (s : Site) :
    G.roleSite first (G.shiftMotif t m) s = shiftPosition t (G.roleSite first m s) := by
  cases s with
  | merged | opposite =>
    change (G.endSlots _ (G.assignedBundle (G.shiftMotif t m))).1 = _
    rw [G.assignedBundle_laneShift commutes, G.endSlots_laneShift commutes]
    rfl
  | remote =>
    change G.place _ (G.otherEnd (G.shiftMotif t m)) = shiftPosition _ (G.place _ _)
    rw [G.otherEnd_laneShift commutes, G.place_laneShift commutes]

theorem recordSite_laneShift {I : Type} {R : I → Type} (first : Bool) (label : I → Site)
    (t : L) (i : I) (m : G.Motif) (k : R i) :
    G.recordSite first label ⟨i, G.shiftMotif t m, k⟩ =
      shiftPosition t (G.recordSite first label ⟨i, m, k⟩) :=
  G.roleSite_laneShift commutes first t m (label i)

theorem relocate_laneShift (first : Bool) (t : L) (u : OldPosition X T L d) :
    G.relocate first (shiftOld t u) = shiftPosition t (G.relocate first u) := by
  unfold relocate
  rw [representative_laneShift, G.place_laneShift commutes]

omit [AddGroup T] in
/-- The old CD endpoint of a translated motif is the translated endpoint. -/
theorem cdDart_laneShift (t : L) (m : G.Motif) (atC : Bool) :
    G.cdDart (G.shiftMotif t m) atC = shiftDart t (G.cdDart m atC) := by
  unfold cdDart
  rw [cdIncoming_laneShift]
  split
  · exact G.move_laneShift commutes t m.val
  · rfl

omit [AddGroup T] in
/-- Translate a thick–thick wire. -/
def shiftHeavy (t : L) (a : G.Heavy) : G.Heavy :=
  ⟨shiftDart t a.val, by
    rw [G.thick_laneShift, G.move_laneShift commutes, G.thick_laneShift]
    exact a.property⟩

omit [AddGroup T] in
theorem heavyBundle_laneShift (t : L) (a : G.Heavy) :
    G.heavyBundle (G.shiftHeavy commutes t a) = shiftBundle t (G.heavyBundle a) := by
  obtain ⟨⟨⟨x, i⟩, mask, h, k, g⟩, _⟩ := a
  rfl

omit [AddGroup T] in
/-- Translation of the remaining lane as a permutation of the motifs. -/
def motifShift (t : L) : Equiv.Perm G.Motif where
  toFun := G.shiftMotif t
  invFun := G.shiftMotif (-t)
  left_inv m := Subtype.ext (shiftDart_neg t m.val)
  right_inv m := Subtype.ext (by
    change shiftDart t (shiftDart (-t) m.val) = m.val
    simpa using shiftDart_neg (-t) m.val)

omit [AddGroup T] in
/-- Translation of the remaining lane as a permutation of the thick–thick wires. -/
def heavyShift (t : L) : Equiv.Perm G.Heavy where
  toFun := G.shiftHeavy commutes t
  invFun := G.shiftHeavy commutes (-t)
  left_inv a := Subtype.ext (shiftDart_neg t a.val)
  right_inv a := Subtype.ext (by
    change shiftDart t (shiftDart (-t) a.val) = a.val
    simpa using shiftDart_neg (-t) a.val)

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
