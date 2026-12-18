/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoleAddress

/-!
# Endpoint roles and padding positions from physical slot records

Surviving supply columns have the same pattern of source and target roles in both layouts.
Padding preserves the source position and increments only the packed tag at its target.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open BitString (zmodEquivFin)
open Geometry SixPartyLayout

/-- The roles of a surviving supply column repeat with period four in the physical table. -/
def retainedRole (outgoing : Bool) (col : ℕ) : Site :=
  let k := col % 4
  if outgoing then
    if k < 2 then .opposite else if k = 2 then .merged else .remote
  else if k = 0 ∨ k = 3 then .merged else .remote

private theorem roles :
    ∀ (first outgoing : Bool) (c : Fin 8),
      firstGroup (supplyOrder c) ≠ first →
        retainedRole outgoing c.val = SixPartyLayout.site first
          ((if outgoing then supplySrc else supplyTgt) (supplyOrder c)) := by decide

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The endpoint of each retained physical subdivision is exactly the role obtained by
reading its supply column, with a common rule for both layouts. -/
theorem retainedEndpoint (outgoing : Bool) (c : Fin 8) (m : step.geometry.Motif)
    (s : Fin (cutCounts (2 ^ j) out step.layout c)) :
    let e := supplyOrder c
    step.geometry.paddedEnd (cyclicTag (zmodEquivFin (tagBits (2 ^ j)))) step.layout outgoing
      (Sum.inl ⟨e, m, s⟩) = step.geometry.roleSite step.layout m (retainedRole outgoing c.val) := by
  have h := roles step.layout outgoing c (retained s)
  cases outgoing <;> exact congrArg (step.geometry.roleSite step.layout m) h.symm

/-- Advance the tag and keep the original base and suffix in a flat padding position. -/
def paddingTarget (tags lanes word : ℕ) : ℕ :=
  let packed := word / lanes
  (packed / tags * tags + (packed + 1) % tags) * lanes + word % lanes

/-- The padding target formula computes the actual cyclic-tag position at the other end. -/
theorem paddingEndpoint (outgoing : Bool) (v : Position (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r)) (s : Fin (out - physicalDegree (2 ^ j) out step.layout)) :
    let tags := 2 ^ tagBits (2 ^ j)
    let lanes := 2 ^ r
    let word := (step.slotPositionNumber v).val
    (step.slotPositionNumber (step.geometry.paddedEnd (cyclicTag (zmodEquivFin (tagBits (2 ^ j))))
        step.layout outgoing (Sum.inr (v, s)))).val =
      if outgoing then word else paddingTarget tags lanes word := by
  cases outgoing with
  | true => rfl
  | false =>
    obtain ⟨x, t, g⟩ := v
    let k := tagBits (2 ^ j)
    let tags := 2 ^ k
    let lanes := 2 ^ r
    let tag := (zmodEquivFin k t).val
    let lane := (BitString.equivFin r g).val
    let packed := tag + tags * x.val
    have gLt : lane < lanes := (BitString.equivFin r g).isLt
    have tLt : tag < tags := (zmodEquivFin k t).isLt
    have gdiv : (lane + lanes * packed) / lanes = packed := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt gLt, Nat.zero_add]
    have gmod : (lane + lanes * packed) % lanes = lane := by simp [Nat.mod_eq_of_lt gLt]
    have tdiv : packed / tags = x.val := by
      dsimp [packed]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt tLt, Nat.zero_add]
    have tmod : (packed + 1) % tags = (tag + 1) % tags := by
      rw [show packed + 1 = tag + 1 + tags * x.val by dsimp [packed]; omega,
        Nat.add_mul_mod_self_left]
    have rotated : (zmodEquivFin k (cyclicTag (zmodEquivFin k) t)).val = (tag + 1) % tags := by
      change (zmodEquivFin k ((zmodEquivFin k).symm (finRotate tags (zmodEquivFin k t)))).val = _
      rw [Equiv.apply_symm_apply, finRotate_apply]
      change (tag + 1 % tags) % tags = _
      exact Nat.add_mod_mod ..
    change lane + lanes * ((zmodEquivFin k (cyclicTag (zmodEquivFin k) t)).val + tags * x.val) =
      paddingTarget tags lanes (lane + lanes * packed)
    dsimp only [paddingTarget]
    rw [gdiv, gmod, tdiv, tmod, rotated]
    ac_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
