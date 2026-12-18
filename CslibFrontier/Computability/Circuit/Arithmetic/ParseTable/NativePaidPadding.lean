/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic

/-! # Unique padding for a fixed paid history reservation -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativePaidPadding

/-- Zero extension identifies a charged guess with the unique tape that starts with it
and has only zeros beyond the charged length. -/
@[expose] def paddedEquiv {used capacity : ℕ} (fits : used ≤ capacity) :
    BitString used ≃ {candidate : BitString capacity //
      ∀ i : Fin capacity, used ≤ i.val → candidate i = false} where
  toFun tape := ⟨BitString.zeroExtend tape, fun _ hi => dite_eq_right (Nat.not_lt_of_ge hi)⟩
  invFun tape i := tape.val (Fin.castLE fits i)
  left_inv tape := funext fun i => dite_eq_left i.isLt
  right_inv tape := by
    apply Subtype.ext
    funext i
    by_cases hi : i.val < used
    · exact dite_eq_left hi
    · exact (dite_eq_right hi).trans (tape.property i (Nat.le_of_not_gt hi)).symm

end Cslib.Circuits.Arithmetic.ParseTable.NativePaidPadding
