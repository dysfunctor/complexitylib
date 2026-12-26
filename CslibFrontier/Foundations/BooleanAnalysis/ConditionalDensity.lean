/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fibers
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import Mathlib.Tactic.Positivity

/-!
# Marginal and conditional densities on the cube

The marginal density on a coordinate pattern is the average over its completions.
Conditioning on the pattern divides the restricted density by this average.
We verify both formulas by testing against arbitrary real functions. With a
nonnegative density of mean one, these give the usual marginal expectation and,
for a pattern of positive mass, the conditional expectation.
The identities also apply to unnormalized weights.

## Main results

* `Cslib.BitString.expect_coordinateMarginal_mul` gives the pushforward identity.
* `Cslib.BitString.expect_conditionalDensity_mul` computes the conditional expectation.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.29.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Marginal density** [O'Donnell, Exercise 3.29(a)][ODonnell2014]. Averaging against
the marginal is equivalent to testing the selected coordinates of the original point. -/
theorem expect_coordinateMarginal_mul (φ : (ι → Bool) → ℝ) (s : ι → Bool)
    (g : ({i // s i = true} → Bool) → ℝ) :
    𝔼 z, coordinateMarginal φ s z * g z = 𝔼 x, φ x * g (fun i => x i) := by
  rw [← expect_coordinateMarginal (fun x => φ x * g (fun i => x i)) s]
  refine expect_congr rfl fun z _ => ?_
  rw [coordinateMarginal_eq_expect_completePattern, coordinateMarginal_eq_expect_completePattern,
    expect_mul]
  refine expect_congr rfl fun x _ => ?_
  have h : (fun i : {i // s i = true} => completePattern s x z i) = z := by
    funext i
    simp [completePattern, i.property]
  rw [h]

/-- A pattern's weighted mass is its marginal weight divided by the number of patterns.
For nonnegative weights of mean one, this is the probability of the pattern. -/
theorem expect_ite_pattern_eq (φ : (ι → Bool) → ℝ) (s : ι → Bool)
    (z : {i // s i = true} → Bool) :
    (𝔼 x, if (fun i => x i) = z then φ x else 0) =
      coordinateMarginal φ s z / 2 ^ Fintype.card {i // s i = true} := by
  have h := expect_coordinateMarginal_mul φ s (fun y => if y = z then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [← h, Fintype.expect_ite_eq']
  simp [NNRat.smul_def, div_eq_inv_mul]

/-- Nonnegative weights give nonnegative marginal densities. -/
theorem coordinateMarginal_nonneg {φ : (ι → Bool) → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (s : ι → Bool) (z : {i // s i = true} → Bool) :
    0 ≤ coordinateMarginal φ s z :=
  expect_nonneg fun _ _ => hφ _

/-- Conditioning on a pattern of positive probability gives a nonnegative density
of mean one on the cube of unselected coordinates. -/
theorem conditionalDensity_nonneg_and_expect_eq_one {φ : (ι → Bool) → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (s : ι → Bool) (z : {i // s i = true} → Bool) (hz : 0 < coordinateMarginal φ s z) :
    let e := Equiv.piEquivPiSubtypeProd (fun i => s i = true) (fun _ => Bool)
    let d := fun r => φ (e.symm (z, r)) / coordinateMarginal φ s z
    (∀ r, 0 ≤ d r) ∧ (𝔼 r, d r) = 1 := by
  intro e d
  refine ⟨fun _ => div_nonneg (hφ _) hz.le, ?_⟩
  simp only [d, ← expect_div]
  exact div_self hz.ne'

/-- **Conditional density** [O'Donnell, Exercise 3.29(b)][ODonnell2014]. On the free
coordinates the density is the restricted density divided by the marginal density.
The right side tests the conditional law by dividing the weighted sum on the event
by its weighted mass. For nonnegative weights and a positive marginal density, the
ratio gives expectation under the conditional probability law. -/
theorem expect_conditionalDensity_mul (φ : (ι → Bool) → ℝ) (s : ι → Bool)
    (z : {i // s i = true} → Bool)
    (g : (ι → Bool) → ℝ) :
    let e := Equiv.piEquivPiSubtypeProd (fun i => s i = true) (fun _ => Bool)
    (𝔼 r, φ (e.symm (z, r)) / coordinateMarginal φ s z * g (e.symm (z, r))) =
      (𝔼 x, if (fun i => x i) = z then φ x * g x else 0) /
      (𝔼 x, if (fun i => x i) = z then φ x else 0) := by
  intro e
  rw [expect_ite_pattern_eq (fun x => φ x * g x), expect_ite_pattern_eq,
    div_div_div_cancel_right₀ (by positivity)]
  simp only [div_mul_eq_mul_div, ← expect_div]
  rfl

/-- The marginal retains precisely the Fourier terms supported on selected coordinates. -/
theorem coordinateMarginal_eq_sum (φ : (ι → Bool) → ℝ) (s x : ι → Bool) :
    coordinateMarginal φ s (fun i => x i) =
      ∑ S with S ⊆ univ.filter (fun i => s i = true), fourierCoeff φ S * chi ℝ S x := by
  rw [← projectionAverage_eq_coordinateMarginal, projectionAverage_eq_expect_piecewise,
    expect_piecewise_eq_sum]

/-- Fourier coefficients of the conditional density with fixed coordinates retained as
dummy variables. The denominator is the marginal at the fixed pattern. -/
theorem fourierCoeff_div_projectionAverage (φ : (ι → Bool) → ℝ) (s z : ι → Bool)
    (S : Finset ι) :
    let J := univ.filter (fun i => s i = true)
    fourierCoeff (fun x => φ (J.piecewise z x) / projectionAverage φ s z) S =
      (∑ U with U ∩ Jᶜ = S, fourierCoeff φ U * chi ℝ (U \ Jᶜ) z) /
        projectionAverage φ s z := by
  intro J
  rw [← fourierCoeff_piecewise]
  simp only [piecewise_compl, div_eq_inv_mul, fourierCoeff_const_mul]

end Cslib.BitString
