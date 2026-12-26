/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Set.Card

/-!
# The number of words of a given length

Over an alphabet with `r` letters there are `rᵐ` words of length `m`
(`Cslib.ForMathlib.List.ncard_setOf_length_eq`). This is the general-alphabet version of
`Cslib.BitString.encard_setOf_length_eq`.
-/

public section

namespace Cslib.ForMathlib.List

/-- There are `rᵐ` words of length `m` over an alphabet with `r` letters. -/
theorem ncard_setOf_length_eq (α : Type*) [Fintype α] (m : ℕ) :
    {w : List α | w.length = m}.ncard = Fintype.card α ^ m := by
  rw [Set.ncard_def]
  change Nat.card (List.Vector α m) = _
  rw [Nat.card_eq_fintype_card, card_vector]

end Cslib.ForMathlib.List
