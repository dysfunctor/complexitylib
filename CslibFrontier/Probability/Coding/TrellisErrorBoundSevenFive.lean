/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Trellis.SevenFive
public import CslibFrontier.Probability.Coding.TrellisErrorBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error probability of the (7, 5) convolutional code

The binary code with generators `1 + x + x ^ 2` and `1 + x ^ 2` has a four-state encoder. On a
binary symmetric channel with crossover probability `p`, put `γ = 2 √(p (1 - p))`. If `γ < 1 / 2`,
a maximum-likelihood decoder is off the sent path at any given time with probability at most
`3 γ ^ 5 (1 - γ) / (1 - 2 γ) ^ 2`.

## Main results

* `Cslib.Code.LinearStateMachine.sevenFive_off_path_le`: the bound above.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Example 14.18, pp. 494–495][Roth2006]
-/

public section

namespace Cslib.Code.LinearStateMachine

open Matrix Finset Cslib.Probability
open scoped ENNReal

/-- Total weight of the paths from a state to zero. -/
private noncomputable def v (g : ℝ) (s : Fin 2 → ZMod 2) : ℝ :=
  if s 1 = 1 then g ^ 3 / (1 - 2 * g) else if s 0 = 1 then g ^ 2 * (1 - g) / (1 - 2 * g) else 1

/-- The same total with each path counted once for every edge. -/
private noncomputable def l (g : ℝ) (s : Fin 2 → ZMod 2) : ℝ :=
  if s 1 = 1 then g ^ 3 * (2 - g) / (1 - 2 * g) ^ 2
  else if s 0 = 1 then g ^ 2 * (1 - g) / (1 - 2 * g) + g ^ 3 * (2 - g) / (1 - 2 * g) ^ 2 else 0

private theorem v_nonneg {g : ℝ} (h₀ : 0 ≤ g) (h₁ : g < 1 / 2) (s : Fin 2 → ZMod 2) :
    0 ≤ v g s := by
  have : 0 < 1 - 2 * g := by linarith
  have : 0 ≤ 1 - g := by linarith
  unfold v
  split_ifs <;> positivity

private theorem l_nonneg {g : ℝ} (h₀ : 0 ≤ g) (h₁ : g < 1 / 2) (s : Fin 2 → ZMod 2) :
    0 ≤ l g s := by
  have : 0 < 1 - 2 * g := by linarith
  have : 0 ≤ 1 - g := by linarith
  have : 0 ≤ 2 - g := by linarith
  unfold l
  split_ifs <;> positivity

private theorem sum_tags {M : Type*} [AddCommMonoid M] (f : (Fin 1 → ZMod 2) → M) :
    ∑ a, f a = f ![0] + f ![1] := by
  have : (univ : Finset (Fin 1 → ZMod 2)) = {![0], ![1]} := by decide
  rw [this, sum_pair (by decide)]

private theorem states (s : Fin 2 → ZMod 2) (hs : s ≠ 0) :
    s = ![0, 1] ∨ s = ![1, 0] ∨ s = ![1, 1] := by
  revert s; decide

private theorem next₀₁ : sevenFive.nextState ![0, 1] ![0] = ![1, 1] ∧
    sevenFive.nextState ![0, 1] ![1] = ![1, 0] := by decide

private theorem norm₀₁ : hammingNorm (sevenFive.label ![0, 1] ![0]) = 1 ∧
    hammingNorm (sevenFive.label ![0, 1] ![1]) = 1 := by decide

private theorem next₁₀ : sevenFive.nextState ![1, 0] ![0] = ![0, 1] ∧
    sevenFive.nextState ![1, 0] ![1] = ![0, 0] := by decide

private theorem norm₁₀ : hammingNorm (sevenFive.label ![1, 0] ![0]) = 0 ∧
    hammingNorm (sevenFive.label ![1, 0] ![1]) = 2 := by decide

private theorem next₁₁ : sevenFive.nextState ![1, 1] ![0] = ![1, 0] ∧
    sevenFive.nextState ![1, 1] ![1] = ![1, 1] := by decide

private theorem norm₁₁ : hammingNorm (sevenFive.label ![1, 1] ![0]) = 1 ∧
    hammingNorm (sevenFive.label ![1, 1] ![1]) = 1 := by decide

/-- The enumerator sum of the (7, 5) code is at most `3 g ^ 5 (1 - g) / (1 - 2 g) ^ 2`. -/
private theorem tsum_cycleSum_sevenFive_le {g : ℝ} (h₀ : 0 ≤ g) (h₁ : g < 1 / 2) :
    ∑' h, h * sevenFive.cycleSum (ENNReal.ofReal g) h ≤
      ENNReal.ofReal (3 * g ^ 5 * (1 - g) / (1 - 2 * g) ^ 2) := by
  have hd : 1 - 2 * g ≠ 0 := by linarith
  have hr : (1 - 2 * g)⁻¹ * (1 - 2 * g) = 1 := inv_mul_cancel₀ hd
  have hv := v_nonneg h₀ h₁
  have hl := l_nonneg h₀ h₁
  have w (s a) : sevenFive.edgeWeight (ENNReal.ofReal g) s a =
      ENNReal.ofReal (g ^ hammingNorm (sevenFive.label s a)) := by
    rw [edgeWeight, ENNReal.ofReal_pow h₀]
  have pair (i j : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      ENNReal.ofReal (g ^ i) * .ofReal x + ENNReal.ofReal (g ^ j) * .ofReal y =
        .ofReal (g ^ i * x + g ^ j * y) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
  have vA : v g ![0, 1] = g ^ 3 / (1 - 2 * g) := by simp [v]
  have vB : v g ![1, 0] = g ^ 2 * (1 - g) / (1 - 2 * g) := by simp [v]
  have vC : v g ![1, 1] = g ^ 3 / (1 - 2 * g) := by simp [v]
  have vO : v g ![0, 0] = 1 := by simp [v]
  have lA : l g ![0, 1] = g ^ 3 * (2 - g) / (1 - 2 * g) ^ 2 := by simp [l]
  have lB : l g ![1, 0] = g ^ 2 * (1 - g) / (1 - 2 * g) + g ^ 3 * (2 - g) / (1 - 2 * g) ^ 2 := by
    simp [l]
  have lC : l g ![1, 1] = g ^ 3 * (2 - g) / (1 - 2 * g) ^ 2 := by simp [l]
  have lO : l g ![0, 0] = 0 := by simp [l]
  refine (sevenFive.tsum_cycleSum_le _ (fun s => .ofReal (v g s)) (fun s => .ofReal (l g s))
    (by simp [v]) (fun s hs => ?_) fun s hs => ?_).trans ?_
  · rw [sum_tags, w, w, pair _ _ (hv _) (hv _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rcases states s hs with rfl | rfl | rfl
    · rw [next₀₁.1, next₀₁.2, norm₀₁.1, norm₀₁.2, vA, vB, vC]
      field_simp
      ring
    · rw [next₁₀.1, next₁₀.2, norm₁₀.1, norm₁₀.2, vA, vB, vO]
      simp only [div_eq_mul_inv]
      linear_combination -g ^ 2 * hr
    · rw [next₁₁.1, next₁₁.2, norm₁₁.1, norm₁₁.2, vB, vC]
      field_simp
      ring
  · simp only [← ENNReal.ofReal_add (hv _) (hl _)]
    rw [sum_tags, w, w, pair _ _ (add_nonneg (hv _) (hl _)) (add_nonneg (hv _) (hl _))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rcases states s hs with rfl | rfl | rfl
    · rw [next₀₁.1, next₀₁.2, norm₀₁.1, norm₀₁.2, vB, vC, lA, lB, lC]
      field_simp
      ring
    · rw [next₁₀.1, next₁₀.2, norm₁₀.1, norm₁₀.2, vA, vO, lA, lB, lO]
      simp only [div_eq_mul_inv, ← inv_pow]
      linear_combination -g ^ 2 * hr
    · rw [next₁₁.1, next₁₁.2, norm₁₁.1, norm₁₁.2, vB, vC, lB, lC]
      field_simp
      ring
  · have ht : (univ.filter fun a : Fin 1 → ZMod 2 => a ≠ 0) = {![1]} := by decide
    rw [ht, sum_singleton, w, show sevenFive.nextState 0 ![1] = ![0, 1] by decide,
      show hammingNorm (sevenFive.label 0 ![1]) = 2 by decide,
      ← ENNReal.ofReal_add (hv _) (hl _), ← ENNReal.ofReal_mul (by positivity), vA, lA]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
    ring

/-- **Off-path probability of the (7, 5) code**, [Roth2006], Example 14.18, p. 495. The
decoder `d` returns a likeliest path with the same ends as the sent path `u`. The probability that
its state or tag at time `i` is wrong is bounded uniformly in the length `N`. -/
theorem sevenFive_off_path_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hg : 2 * √(p * (1 - p)) < 1 / 2)
    {N : ℕ} (s : Fin 2 → ZMod 2) (u : ℕ → Fin 1 → ZMod 2)
    (d : (Fin N × Fin 2 → ZMod 2) → ℕ → Fin 1 → ZMod 2)
    (hend : ∀ y, sevenFive.state s (d y) N = sevenFive.state s u N)
    (hd : ∀ y v, sevenFive.state s v N = sevenFive.state s u N →
      PMF.pi (qarySymmetric hp ∘ concat id fun t : Fin N => sevenFive.output s v t) y ≤
        PMF.pi (qarySymmetric hp ∘ concat id fun t : Fin N => sevenFive.output s (d y) t) y)
    {i : ℕ} (hi : i < N) :
    ((PMF.pi (qarySymmetric hp ∘ concat id fun t : Fin N => sevenFive.output s u t)).toOuterMeasure
        {y | (sevenFive.state s (d y) i, d y i) ≠ (sevenFive.state s u i, u i)}).toReal ≤
      3 * (2 * √(p * (1 - p))) ^ 5 * (1 - 2 * √(p * (1 - p))) /
        (1 - 2 * (2 * √(p * (1 - p)))) ^ 2 := by
  have h₀ : 0 ≤ 2 * √(p * (1 - p)) := by positivity
  have h₂ : 0 ≤ 1 - 2 * √(p * (1 - p)) := by linarith
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((sevenFive.off_path_le (qarySymmetric hp) s u (fun x x' hx => ?_) d hend hd hi).trans
      (tsum_cycleSum_sevenFive_le h₀ hg))
  rw [bhattacharyya_qarySymmetric hp hx, ZMod.card]
  norm_num

end Cslib.Code.LinearStateMachine
