/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.TestPoleBound
import CslibFrontier.Foundations.RingTheory.MvPolynomial.CurveHilbert

/-!
# Hilbert bounds of a nonsingular Laurent branch

Let a Laurent branch satisfy `h` polynomial equations in its `h + 1` coordinates, with
nonzero Jacobian determinant along the branch. Then its Hilbert function grows at most
linearly, with a slope that depends only on `h` and the degrees of the equations. This is
the Hilbert bound that `poleBound_tests_le` takes as input.

## Main results

* `hilbertFunction_le_of_jacobian`: a nonsingular system of `h` equations of degree at
  most `d` bounds the Hilbert function of the branch by `D * N + D * (h + 1)`, where
  `D = (d + 1) ^ (h + 1)`, in the form `poleBound_tests_le` takes.
-/

public section

namespace Cslib.CartierRow.BranchEvaluation

open scoped LaurentSeries
open MvPolynomial
variable {k κ ι : Type*} [Field k] [Field κ] [Fintype ι] [DecidableEq ι]
  (e : BranchEvaluation k κ⸨X⸩ ι)

/-- If the branch satisfies equations `g i` of total degree at most `d` and their ordinary
Jacobian determinant is nonzero along the branch, then the degree-`N` Hilbert function is
at most `D * N + D * (h + 1)`, where `h = Fintype.card ι` and `D = (d + 1) ^ (h + 1)`. -/
theorem hilbertFunction_le_of_jacobian (g : ι → MvPolynomial (Option ι) k) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d) (hg : ∀ i, eval₂Hom e.constants e.values (g i) = 0)
    (hJ : eval₂Hom e.constants e.values (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0)
    (N : ℕ) :
    e.hilbertFunction N ≤ (d + 1) ^ (Fintype.card ι + 1) * N +
      (d + 1) ^ (Fintype.card ι + 1) * (Fintype.card ι + 1) := by
  let := e.constants.toAlgebra
  rw [← Nat.mul_add, ← Nat.add_assoc]
  refine curve_filtration_le_linear e.values g hd hg ?_ N
  rw [RingHom.map_det] at hJ
  exact isUnit_iff_ne_zero.mpr hJ

end Cslib.CartierRow.BranchEvaluation
