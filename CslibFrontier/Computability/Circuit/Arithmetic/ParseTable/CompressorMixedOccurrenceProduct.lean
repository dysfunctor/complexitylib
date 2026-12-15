/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorOccurrenceSchedule

/-!
# The product read by a mixed-shape occurrence schedule

Every admitted row contributes its own list of global scalar numbers. The
common dense claim gives the monomial of their product, with multiplicity
when several coordinates or rows select the same scalar number.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.OccurrenceSchedule

open Finset

variable {K : Type*} [CommSemiring K] {k : ℕ}

/-- Evaluate one row using the scalar values of its actual selected numbers. -/
def MixedOccurrence.value (scalar : Fin k → K) (o : MixedOccurrence k) : K :=
  o.selected.elim 0 (fun labels => ∏ i, scalar (labels i))

/-- The product of all scalar entries at the scheduled rows. -/
def mixedValue (scalar : Fin k → K) (xs : List (MixedOccurrence k)) : K :=
  (xs.map fun o => o.value scalar).prod

/-- The selected scalar values multiply to the monomial of their dense counts. -/
theorem numberedMonomial {u : ℕ} (scalar : Fin k → K) (labels : Fin u → Fin k) :
    (∏ i, scalar (labels i)) = ∏ j, scalar j ^ exponent labels j :=
  evalEntry_eq_monomial scalar labels

/-- The exact map product is the common claim monomial when all rows admit.
A failed admission makes its row value and hence this product zero. -/
theorem mixedValue_eq (scalar : Fin k → K) (xs : List (MixedOccurrence k)) :
    mixedValue scalar xs =
      open scoped Classical in
      if ∀ o ∈ xs, o.selected.isSome then ∏ j, scalar j ^ mixedCount xs j else 0 := by
  classical
  induction xs with
  | nil => simp [mixedValue, mixedCount]
  | cons o xs ih =>
    rw [mixedValue, List.map_cons, List.prod_cons, ← mixedValue, ih]
    cases h : o.selected with
    | none =>
      have hn : ¬∀ a ∈ o :: xs, a.selected.isSome := by
        intro hall
        simpa only [h, Option.isSome_none, Bool.false_eq_true] using hall o List.mem_cons_self
      rw [ite_eq_right hn]
      simp only [MixedOccurrence.value, h, Option.elim_none, zero_mul]
    | some labels =>
      have hv : (∀ a ∈ o :: xs, a.selected.isSome) ↔ (∀ a ∈ xs, a.selected.isSome) := by
        simp [h]
      by_cases hall : ∀ a ∈ xs, a.selected.isSome
      · rw [ite_eq_left hall, ite_eq_left (hv.mpr hall)]
        simp only [MixedOccurrence.value, h, Option.elim_some, numberedMonomial,
          ← prod_mul_distrib]
        apply prod_congr rfl
        intro j _
        simp only [mixedCount, List.map_cons, List.sum_cons, MixedOccurrence.count, h,
          Option.elim_some, pow_add]
      · rw [ite_eq_right hall, ite_eq_right (mt hv.mp hall), mul_zero]

/-- A successful claim comparison gives the evaluated product of the same
scheduled occurrences, for any assignment of the global scalars. -/
theorem mixedValue_eq_claim (scalar : Fin k → K) (xs : List (MixedOccurrence k))
    (claim : Fin k → ℕ) (admit : ∀ o ∈ xs, o.selected.isSome)
    (counts : ∀ j, claim j = mixedCount xs j) :
    mixedValue scalar xs = ∏ j, scalar j ^ claim j := by
  classical
  rw [mixedValue_eq, ite_eq_left admit]
  exact prod_congr rfl fun j _ => by rw [counts]

end Cslib.Circuits.Frontier.SixPartyLayout.OccurrenceSchedule
