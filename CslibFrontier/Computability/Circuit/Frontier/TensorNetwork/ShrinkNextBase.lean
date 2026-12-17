/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLaneNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkSeparateSites
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Encodable.Pi

/-!
# The loop-free base of the next shrinking level

Number identifiers using only the supply code, old dart, subdivision, and padding
coordinates. The packed-base separation extends from actual slots to the numbered
base permutation. A cyclic increment on the tag provides a loop-free padding shift.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type} {d : ℕ} (G : Geometry X T L d)

variable [AddGroup T] [AddCommGroup L] [Fintype X] [Fintype T] [Fintype L]
    [DecidableEq X] [DecidableEq T] [DecidableEq L]
    (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
    (first : Bool) {out : ℕ} [LinearOrder (G.PaddedSlot first out)] (next : Equiv.Perm T)

/-- Physical separation in the packed base and a fixed-point-free padding shift give
a loop-free numbered base, even if the physical lane displacement is nonzero. -/
theorem newBase_loopless (hn : ∀ j, next j ≠ j)
    (realSlots : ∀ a : G.PhysicalSlot first out,
      packedBase (G.slotEnd first true a) ≠ packedBase (G.slotEnd first false a))
    (b : (X × T) × Fin out) : (G.newBase commutes first next b).1 ≠ b.1 := by
  let src := G.relativeSlots (out := out) commutes first true next
  let s := baseCoordinates.symm (b, (0 : L))
  let a := src.symm s
  have hs : packedBase (G.paddedEnd next first true a) = b.1 :=
    congrArg (fun p : Position X T L × Fin out => packedBase p.1) (src.apply_symm_apply s)
  have ht : (G.newBase commutes first next b).1 =
      packedBase (G.paddedEnd next first false a) := rfl
  have sep : ∀ k : G.PaddedSlot first out, packedBase (G.paddedEnd next first true k) ≠
      packedBase (G.paddedEnd next first false k) := by
    rintro (k | ⟨⟨x, j, g⟩, i⟩)
    · exact realSlots k
    · exact fun h => hn j (congrArg Prod.snd h.symm)
  exact fun h => sep a (hs.trans (h.symm.trans ht))

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- Numbered cyclic tag shift. The numbering can use the actual binary word order. -/
def cyclicTag {T : Type} {n : ℕ} (tags : T ≃ Fin n) : Equiv.Perm T :=
  tags.trans ((finRotate n).trans tags.symm)

/-- At least two tags suffice for the cyclic padding to have no fixed point. -/
theorem cyclicTag_ne {T : Type} {n : ℕ} (hn : 2 ≤ n) (tags : T ≃ Fin n) (j : T) :
    cyclicTag tags j ≠ j := by
  intro h
  have : NeZero n := ⟨by omega⟩
  have he : finRotate n (tags j) = tags j := by simpa [cyclicTag] using congrArg tags h
  rw [finRotate_apply, add_eq_left] at he
  have hv := congrArg Fin.val he
  rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at hv
  contradiction

/-- Number the binary tag vector by its public bit string. -/
def tagNumbers (k : ℕ) : (Fin k → ZMod 2) ≃ Fin (2 ^ k) :=
  (Equiv.piCongrRight (fun _ => (show ZMod 2 ≃ Bool from finTwoEquiv))).trans
    (BitString.equivFin k)

end Cslib.Circuits.Frontier.ShrinkPacking
