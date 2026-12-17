/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors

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

/-- The selected scalar values multiply to the monomial of their dense counts. -/
theorem numberedMonomial {u : ℕ} (scalar : Fin k → K) (labels : Fin u → Fin k) :
    (∏ i, scalar (labels i)) = ∏ j, scalar j ^ exponent labels j :=
  evalEntry_eq_monomial scalar labels

end Cslib.Circuits.Frontier.SixPartyLayout.OccurrenceSchedule
