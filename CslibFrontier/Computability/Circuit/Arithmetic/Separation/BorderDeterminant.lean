/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Border determinantal lower bounds

Remark N.6 of [AnthropicVPVNP2026, p. 64] deduces a lower bound for affine determinants
approximating the permanent from the approximate circuit bound. We use arbitrary affine forms
over Laurent series. One extra variable homogenizes all entries at once, so the same determinant
circuit used for rank-method minors applies. We also deduce the bound for Hamiltonian cycle
in every characteristic. No orbit-closure equivalence is assumed or claimed.
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Filter

universe u

private theorem det_cost_le {m r : ℕ} {x : ℝ} (hm : 4 ≤ (m : ℝ))
    (hx : (m : ℝ) ≤ x) (hr : (r : ℝ) ≤ x) :
    (↑(5 * (3 * r ^ 4 + 3 * r ^ 2 * (m * m + 1) + (m * m + 1) + 5) : ℕ) : ℝ) ≤ x ^ 8 := by
  push_cast
  have h4 := hm.trans hx
  have h1 : 1 ≤ x := by linarith
  have h2 : 1 ≤ x ^ 2 := one_le_pow₀ h1
  have hsq : x ^ 2 ≤ x ^ 4 := pow_le_pow_right₀ h1 (by decide)
  have hbig : (4 : ℝ) ^ 4 ≤ x ^ 4 := by gcongr
  calc
    _ ≤ 5 * (3 * x ^ 4 + 3 * x ^ 2 * (x * x + 1) + (x * x + 1) + 5) := by gcongr
    _ ≤ 80 * x ^ 4 := by linarith
    _ ≤ x ^ 4 * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- The border determinantal rate for Hamiltonian cycle and the permanent (Remark N.6 of
[AnthropicVPVNP2026], p. 64). At each characteristic one threshold works over all fields.
The paper states the permanent clause away from characteristic two. The Hamiltonian cycle
clause, including characteristic two, follows by the same argument from Theorem N.5. -/
theorem borderDeterminant_size_gt_of_charP (p : ℕ) (hp : p = 0 ∨ p.Prime) : ∃ m₀ : ℕ,
    ∀ (K : Type u) [Field K] [CharP K p], ∀ m ≥ m₀, ∀ r : ℕ,
      (HasBorderDeterminantalRepresentation ((hcFamily K).poly m) r →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / (8 * 1600 ^ 2)) < r) ∧
      (p ≠ 2 → HasBorderDeterminantalRepresentation ((permFamily K).poly m) r →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / (8 * 1600 ^ 2)) < r) := by
  obtain ⟨m₀, h⟩ := approx_size_gt_of_charP.{u} p hp
  obtain ⟨m₁, hg⟩ := eventually_atTop.1 ((((tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 3)).comp
      ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)).atTop_div_const
        (by norm_num : (0 : ℝ) < 8 * 1600 ^ 2)).eventually_ge_atTop 1)
  refine ⟨m₀ + m₁ + 4, fun K _ _ m hm r => ?_⟩
  let d := Real.logb 2 m ^ (1 / 3 : ℝ) / (8 * 1600 ^ 2)
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (by lia : 4 ≤ m)
  have hx : (m : ℝ) ≤ (m : ℝ) ^ d :=
    Real.self_le_rpow_of_one_le (by linarith) (hg m (by lia))
  have circuit {P : MvPolynomial (Fin (m * m)) K} (hP : HasBorderDeterminantalRepresentation P r) :
      ApproximatedWithin P (5 * (3 * r ^ 4 + 3 * r ^ 2 * (m * m + 1) + (m * m + 1) + 5)) := by
    simpa only [Fintype.card_fin] using hP.approximatedWithin
  have lt {s : ℕ} (hs : (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) <
      (↑(5 * (3 * s ^ 4 + 3 * s ^ 2 * (m * m + 1) + (m * m + 1) + 5) : ℕ) : ℝ)) :
      (m : ℝ) ^ d < s := by
    by_contra! hle
    apply hs.not_ge
    refine (det_cost_le hm4 hx hle).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    unfold d
    push_cast
    ring
  exact ⟨fun hR => lt (h K m (by lia) _ |>.1 (circuit hR)),
    fun hp2 hR => lt (h K m (by lia) _ |>.2 hp2 (circuit hR))⟩

end Cslib.Circuits.Arithmetic
