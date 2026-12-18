/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (addition to `CslibFrontier/Probability/StatisticalDistance/CloseTo.lean`)

public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Zero-error statistical closeness

Two probability mass functions at `CloseTo` distance `0` assign equal probabilities to every
point and are therefore equal (`eq_of_closeTo_zero`, `closeTo_zero_iff`).

## Main results

* `Cslib.Probability.eq_of_closeTo_zero`: `CloseTo μ ν 0` implies `μ = ν`.
* `Cslib.Probability.closeTo_zero_iff`: `CloseTo μ ν 0 ↔ μ = ν`.
-/

public section

namespace Cslib.Probability

/-- Two distributions within `CloseTo` distance `0` are equal. -/
theorem eq_of_closeTo_zero {α : Type*} {μ ν : PMF α} (h : CloseTo μ ν 0) : μ = ν :=
  PMF.ext fun a => le_antisymm
    (by simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using h {a})
    (by simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using h.symm {a})

/-- Zero statistical distance holds if and only if two distributions are equal. -/
@[simp] theorem closeTo_zero_iff {α : Type*} {μ ν : PMF α} : CloseTo μ ν 0 ↔ μ = ν :=
  ⟨eq_of_closeTo_zero, fun h => h ▸ CloseTo.refl ν⟩

end Cslib.Probability
