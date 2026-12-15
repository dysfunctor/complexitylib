/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.TestPoleBound
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.CurveHilbert

/-!
# Pole bounds from the branch equations

A nonzero Jacobian minor bounds the degree filtration of a branch directly in terms
of the number and degrees of its defining equations. For a normalized Laurent branch
this controls the whole Cartier test box.
-/

public section

namespace Cslib.CartierRow.BranchEvaluation

open scoped LaurentSeries
open Finset MvPolynomial
variable {k κ ι : Type*} [Field k] [Field κ] [Fintype ι] [DecidableEq ι]
  (e : BranchEvaluation k κ⸨X⸩ ι)

/-- A nonsingular system of equations gives a linear Hilbert bound for each branch. -/
theorem hilbertFunction_le_of_jacobian (g : ι → MvPolynomial (Option ι) k) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d) (hg : ∀ i, e.evaluate (polynomialAmbient (g i)) = 0)
    (hJ : e.jacobian (polynomialAmbient ∘ g) ≠ 0) (N : ℕ) :
    e.hilbertFunction N ≤ (d + 1) ^ (Fintype.card ι + 1) * (N + Fintype.card ι + 1) := by
  let := e.constants.toAlgebra
  unfold hilbertFunction
  rw [LaurentSeries.coordinateFiltration]
  apply curve_filtration_le_linear e.values g hd
  · intro i
    exact (e.evaluate_polynomialAmbient _).symm.trans (hg i)
  · change e.jacobian (fun i => polynomialAmbient (g i)) ≠ 0 at hJ
    rw [e.jacobian_polynomialAmbient, RingHom.map_det] at hJ
    exact isUnit_iff_ne_zero.mpr hJ

/-- A uniform bound for all test poles of a normalized nonsingular branch in terms of
its equations and the test box height. -/
theorem poleBound_tests_le_of_jacobian [Finite k] {β : Type*} [Fintype β]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] (B : Module.Basis β (ZMod p) k)
    (g : ι → MvPolynomial (Option ι) k) {d : ℕ} (hd : ∀ i, (g i).totalDegree ≤ d)
    (hg : ∀ i, e.evaluate (polynomialAmbient (g i)) = 0)
    (hJ : e.jacobian (polynomialAmbient ∘ g) ≠ 0) (ht : 0 < (e.parameter : κ⸨X⸩).order)
    (hs : ∃ s ∈ e.functionField, s.order = 1) (H : ℕ) :
    poleBound (fun i : Index ι β H => e.evaluate (testMonomial B i) *
      (LaurentSeries.derivative κ e.parameter / e.jacobian (polynomialAmbient ∘ g))) ≤
        max 1 ((d + 1) ^ (Fintype.card ι + 1) *
          ((Fintype.card ι + 2) * H + ∑ j, (g j).totalDegree)) := by
  apply e.poleBound_tests_le B g hJ ht hs (C := (d + 1) ^ (Fintype.card ι + 1) *
    (Fintype.card ι + 1)) _ H
  intro N
  simpa only [← Nat.mul_add, Nat.add_assoc] using e.hilbertFunction_le_of_jacobian g hd hg hJ N

end Cslib.CartierRow.BranchEvaluation
