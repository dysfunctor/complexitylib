/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkStepEnergy
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkSlotBudget

/-!
# A degree-independent strict shrinking rate

Fix a six-party admission rate below two. Every old degree admits all sufficiently
large power-of-two output degrees. For each such degree, the actual balanced slots of
every admitted term have cost at most a strict fraction of the old energy plus a
constant times the square of the number of positions.

## Main results

* `exists_strict_shrinking_rate` chooses the contraction factor from the rate alone.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset SixPartyLayout

/-- The same strict contraction factor works before the table budget and the input and
output degrees are chosen. Bundle count is at most position count times input degree. The
additive constant can depend on the degrees, packing ratio, multiplicity and table budget. -/
theorem exists_strict_shrinking_rate (rate : ℚ) (hR : rate < 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (A K d h q : ℕ), 0 < K → 0 < d → 0 < q → q = 3 * h →
      ∃ k : ℕ, ∀ j ≥ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : ℕ) (_ : 0 < P) (J : Type) [Fintype J],
        Fintype.card J ≤ P * d →
        ∀ (thick : J → Fin h → ℕ) (thin : J → Fin q → ℕ) (w : J × Fin q → Supply → ℕ),
        (∀ z, admitsWidths rate A (pairWidth (thick z.1) (thin z.1) z.2) (w z)) →
        let p : ℝ := 1 / ((P : ℝ) * d)
        let slot := p * K * d / (2 ^ j : ℕ)
        survivingCost w p slot ≤ ρ * (oldSquares thick thin / p) + C * (P : ℝ) ^ 2 := by
  -- Raising the rate to at least one keeps every admitted term admitted.
  obtain ⟨r, hr0, hr1, hr2, hrate⟩ : ∃ r : ℚ, 0 ≤ r ∧ (1 : ℝ) ≤ r ∧ (r : ℝ) < 2 ∧ rate ≤ r :=
    ⟨max rate 1, by positivity, by exact_mod_cast le_max_right _ _,
      by exact_mod_cast max_lt hR one_lt_two, le_max_left _ _⟩
  obtain ⟨δ, hδ, hδ', hρ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (r : ℝ) < 2 * (1 - δ) :=
    ⟨(2 - r) / 4, by linarith, by linarith, by linarith⟩
  have hden : 0 < 2 * (1 - δ) := by linarith
  refine ⟨r / (2 * (1 - δ)), div_pos (by linarith) hden, (div_lt_one hden).mpr hρ,
    fun A K d h q hK hd hq heq => ?_⟩
  obtain ⟨k, hk⟩ := exists_output_exponent hK hd hδ
  refine ⟨k, fun j hj => ?_⟩
  let S := ∑ e, (slotCount K d (2 ^ j) e : ℝ) / (4 * (K * d / (2 ^ j : ℕ)))
  let B := (r * (3 * (q : ℝ) / 4) + q * (A : ℝ)) / (2 * (1 - δ)) + q * S
  have hS : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := add_nonneg (div_nonneg (add_nonneg (mul_nonneg (by exact_mod_cast hr0)
    (by positivity)) (by positivity)) hden.le) (mul_nonneg q.cast_nonneg hS)
  refine ⟨B * (d : ℝ) ^ 2, mul_nonneg hB (by positivity), fun P hP J _ hJ thick thin w hw => ?_⟩
  dsimp only
  have hp : 0 < 1 / ((P : ℝ) * d) := by positivity
  have hw' z : admitsWidths r A (pairWidth (thick z.1) (thin z.1) z.2) (w z) := by
    have h := hw z
    simp only [admitsWidths, decide_eq_true_eq] at h ⊢
    exact h.trans (by gcongr)
  have hcost := survivingCost_le thick thin heq.symm.le w r hr0 A hw' hp (by positivity) hδ'
    (fun e => (hk j hj _ hp e).1)
  simp only [← slotCount_eq hK hd (Nat.two_pow_pos j) hp, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul] at hcost
  have hsum : ∑ e, (slotCount K d (2 ^ j) e : ℝ) / (4 * (1 / ((P : ℝ) * d) * K * d / (2 ^ j : ℕ)))
      = (P * d) * S := by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    field_simp
  apply hcost.trans
  calc
    _ = r / (2 * (1 - δ)) * (oldSquares thick thin / (1 / ((P : ℝ) * d))) +
        B * (Fintype.card J * (P * d)) := by
      rw [hsum]
      dsimp only [B]
      field_simp [(sub_pos.mpr hδ').ne']
      ring
    _ ≤ r / (2 * (1 - δ)) * (oldSquares thick thin / (1 / ((P : ℝ) * d))) +
        B * ((P * d) * (P * d)) := by
      gcongr
      exact_mod_cast hJ
    _ = _ := by ring

end Cslib.Circuits.Frontier.ShrinkPacking
