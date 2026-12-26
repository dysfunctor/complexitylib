/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.List.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List -- shake: keep
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-space course-of-values tables

Polynomial-space certificates for `Cslib.ForMathlib.List.courseOfValues step n` on raw Boolean
stage tables (`Turing.MultiTapeTM.encBits`), mirroring
`Turing.MultiTapeTM.ComputableInPolyTime.bitsCourseOfValues`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolySpace.bitsCourseOfValues`: unary-input Boolean-table
  certificate on `encBits`, without an explicit element bound because every stage appends one bit.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolySpace

open Cslib.ForMathlib.List (courseOfValues courseOfValues_eq_iterate length_courseOfValues)

/-- **Course-of-values certificate for raw Boolean tables (`encBits`) from unary stage `n`.**
No explicit element bound is needed because every stage appends one bit. -/
theorem bitsCourseOfValues {step : List Bool → Bool}
    (hstep : ComputableInPolySpace step encBits encBool) :
    ComputableInPolySpace (courseOfValues step) encUnary encBits := by
  let f : List Bool → List Bool := fun T => T ++ [step T]
  have hf : ComputableInPolySpace f encBits encBits := by
    have happ : ComputableInPolyTime (fun q : List Bool × Bool => q.1 ++ [q.2])
        (encProd encBits encBool) encBits := by fun_prop
    exact (of_polyTime happ).comp (id'.prod hstep)
  have hB : PolyBounded (fun n : ℕ => (encUnary n).length) (fun n => n) :=
    ⟨id, by fun_prop, fun n => by simp [encUnary_apply]⟩
  have hloop := iterate (n := id) (by polytime)
    (of_polyTime (ComputableInPolyTime.const ([] : List Bool))) hf hB fun n k hk => by
      rw [← courseOfValues_eq_iterate step k, encBits_apply, length_courseOfValues]
      exact hk
  exact hloop.congr fun k => (courseOfValues_eq_iterate step k).symm

end Turing.MultiTapeTM.ComputableInPolySpace
