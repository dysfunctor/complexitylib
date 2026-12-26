/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign.Rounding
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.Data.Finset.Expect.Threshold
import CslibFrontier.Foundations.Data.Hamming

/-!
# Rounding by a uniform random threshold

The fraction of disagreements at threshold `t` is a finite average of indicators.
Integrating over `(-1,1]` gives at most the mean absolute error. Division by two
normalizes Lebesgue measure to the uniform law on the interval.

## Main results

* `Cslib.BitString.integral_hammingDist_signRound_div_le` bounds the expected distance.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.34.
-/

public section

namespace Cslib.BitString

open MeasureTheory
open scoped BigOperators

/-- **Randomized rounding** [O'Donnell, Exercise 3.34][ODonnell2014]. Choosing one
uniform threshold for all inputs gives expected relative distance at most half
the mean absolute error, even for an unbounded real approximation. -/
theorem integral_hammingDist_signRound_div_le {α : Type*} [Fintype α]
    (f : α → Bool) (g : α → ℝ) :
    IntegrableOn (fun t => (hammingDist f (signRound fun x => g x - t) : ℝ) /
      Fintype.card α) (Set.Ioc (-1 : ℝ) 1) ∧
    (∫ t in Set.Ioc (-1 : ℝ) 1,
      (hammingDist f (signRound fun x => g x - t) : ℝ) / Fintype.card α) / 2 ≤
      (𝔼 x, |signVal (f x) - g x|) / 2 := by
  obtain ⟨hi, hb⟩ := ForMathlib.Fintype.setIntegral_expect_decide_ne_le
    (fun x => signVal (f x)) g (Set.Ioc (-1) 1)
  suffices h : Set.EqOn
      (fun t => (hammingDist f (signRound fun x => g x - t) : ℝ) / Fintype.card α)
      (fun t => 𝔼 x, if decide (signVal (f x) < t) ≠ decide (g x < t) then (1 : ℝ) else 0)
      (Set.Ioc (-1 : ℝ) 1) by
    refine ⟨hi.congr_fun h.symm measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc h]
    exact div_le_div_of_nonneg_right hb (by norm_num)
  intro t ht
  dsimp only
  rw [hammingDist_div_eq_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  simp only [signRound_apply, sub_neg]
  cases f x <;> simp [ht.1, not_lt.mpr ht.2]

end Cslib.BitString
