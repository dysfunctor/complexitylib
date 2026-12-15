/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyNumbering

/-!
# Initial width and route words of the padded physical butterfly

An ordinal determines its old slot, cursor and lane by Euclidean division. These formulas
cover the two physical ports and all zero-width padding in the initial shrinking graph.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open Geometry ShrinkVertexStep BitString

/-- Initial width as a function of an outgoing numbered arc. -/
def widthWord (lanes d width i : ℕ) := if i / lanes % d < 2 then width else 0

/-- Target of a numbered arc. Slot one flips bit number `cursor`. All slots rotate to the
next cursor and preserve their slot number. -/
def routeWord (h d i : ℕ) :=
  let lanes := 2 ^ h
  let base := i / lanes
  let cursor := base / d
  let slot := base % d
  let suffix := i % lanes
  let lane := if slot = 1 then suffix ^^^ 2 ^ cursor else suffix
  lane + lanes * (slot + d * ((cursor + 1) % h))

private theorem parts {h d : ℕ} (a : Arc h d h) :
    let i := (arcNumber _ _ _ a).val
    i / 2 ^ h % d = a.1.2.val ∧ i / 2 ^ h / d = a.1.1.val ∧
      i % 2 ^ h = (equivFin h a.2).val := by
  obtain ⟨⟨c, slot⟩, g⟩ := a
  let lane := equivFin h g
  change (lane.val + 2 ^ h * (slot.val + d * c.val)) / 2 ^ h % d = _ ∧ _ ∧ _
  have base : (lane.val + 2 ^ h * (slot.val + d * c.val)) / 2 ^ h = slot.val + d * c.val := by
    simp [Nat.add_mul_div_left, Nat.div_eq_of_lt lane.isLt]
  simp only [base]
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.add_mul_mod_self_left .. |>.trans (Nat.mod_eq_of_lt slot.isLt)
  · change (lane.val + 2 ^ h * (slot.val + d * c.val)) / 2 ^ h / d = c.val
    rw [base]
    simp [Nat.add_mul_div_left, Nat.div_eq_of_lt slot.isLt, Nat.zero_lt_of_lt slot.isLt]
  · exact Nat.add_mul_mod_self_left .. |>.trans (Nat.mod_eq_of_lt lane.isLt)

/-- The initial width writer emits the declared root port width exactly on physical slots. -/
theorem widthWord_eq {h d : ℕ} (w : ℕ) (a : Arc h d h) :
    widthWord (2 ^ h) d w (arcNumber _ _ _ a).val = paddedButterflyWidth w a := by
  obtain ⟨slot, _, _⟩ := parts a
  simp only [widthWord, slot, paddedButterflyWidth]

/-- The root route array uses the same ordinals as the native shrinking program. -/
theorem routeWord_eq {h d : ℕ} (hh : 2 ≤ h) (a : Arc h d h) :
    routeWord h d (arcNumber _ _ _ a).val =
      (arcNumber _ _ _ ((paddedButterflyLevel hh d).route a)).val := by
  obtain ⟨⟨c, slot⟩, g⟩ := a
  obtain ⟨hs, hc, hl⟩ := parts ((c, slot), g)
  let _ : NeZero h := ⟨by omega⟩
  have rotate : (finRotate h c).val = (c.val + 1) % h := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < h)]
  simp only [routeWord, hs, hc, hl]
  change (if slot.val = 1 then (equivFin h g).val ^^^ 2 ^ c.val else (equivFin h g).val) +
      2 ^ h * (slot.val + d * ((c.val + 1) % h)) =
    (equivFin h (g + (paddedButterflyLevel hh d).shift (c, slot))).val +
      2 ^ h * (slot.val + d * (finRotate h c).val)
  rw [rotate]
  by_cases active : slot.val = 1
  · simp only [paddedButterflyLevel, active, ↓reduceIte, val_equivFin_add, Equiv.apply_symm_apply]
  · simp only [paddedButterflyLevel, active, ↓reduceIte, add_zero]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
