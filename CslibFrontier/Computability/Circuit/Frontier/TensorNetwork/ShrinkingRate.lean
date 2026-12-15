/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkSlotBudget
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkStepEnergy

/-!
# A degree-independent strict shrinking rate

Fix a six-party admission rate below two. Every old degree admits all sufficiently
large power-of-two output degrees. For each such degree, the actual balanced slots of
every admitted term have cost at most a strict fraction of the old energy plus a
constant times the square of the number of positions.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset SixPartyLayout

/-- The same strict contraction factor works before the input and output degrees are
chosen. Bundle count is at most position count times input degree. The additive constant
can depend on the degrees, packing ratio, multiplicity and fixed table budget. -/
theorem exists_strict_shrinking_rate (rate : ℚ) (hR : 0 < rate) (hR' : rate < 2) (A : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (K d h q : ℕ), 0 < K → 0 < d → 0 < q → q = 3 * h →
      ∃ k : ℕ, ∀ j ≥ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : ℕ) (_ : 0 < P) (J : Type) [Fintype J],
        Fintype.card J ≤ P * d →
        ∀ (thick : J → Fin h → ℕ) (thin : J → Fin q → ℕ) (w : J × Fin q → Supply → ℕ),
        (∀ z, admitsWidths rate A (pairWidth (thick z.1) (thin z.1) z.2) (w z)) →
        let p : ℝ := 1 / ((P : ℝ) * d)
        let slot := p * K * d / (2 ^ j : ℕ)
        survivingCost w p slot ≤ ρ * (oldSquares thick thin / p) + C * (P : ℝ) ^ 2 := by
  let r : ℝ := rate
  have hr : 0 < r := by dsimp [r]; exact_mod_cast hR
  have hr' : r < 2 := by dsimp [r]; exact_mod_cast hR'
  let δ := (2 - r) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hr']
  have hδ' : δ < 1 := by dsimp [δ]; linarith only [hr]
  let ρ := r / (2 * (1 - δ))
  have hden : 0 < 2 * (1 - δ) := by positivity [sub_pos.mpr hδ']
  have hρ : ρ < 1 := by
    apply (div_lt_iff₀ hden).mpr
    dsimp [δ]
    linarith only [hr']
  refine ⟨ρ, div_pos hr hden, hρ, fun K d h q hK hd hq heq => ?_⟩
  obtain ⟨k, hk⟩ := exists_output_exponent hK hd hδ
  refine ⟨k, fun j hj => ?_⟩
  let out := 2 ^ j
  let t : ℝ := K * (d : ℝ) / out
  have ho : 0 < out := by dsimp [out]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  let slots (e : Supply) : ℝ := slotCount K d out e
  let B := (r * (3 * (q : ℝ) / 4) + q * (A : ℝ)) / (2 * (1 - δ)) +
    q * ∑ e, slots e / (4 * t)
  have hB : 0 ≤ B := by
    have : ∀ e, 0 ≤ slots e := fun e => Nat.cast_nonneg _
    dsimp only [B]
    exact add_nonneg (div_nonneg (by positivity) hden.le)
      (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun e _ => div_nonneg (this e) (by positivity)))
  refine ⟨B * (d : ℝ) ^ 2, by positivity, fun P hP J _ hJ thick thin w hw => ?_⟩
  let p : ℝ := 1 / ((P : ℝ) * d)
  have hp : 0 < p := by dsimp [p]; positivity
  let slot := p * K * d / out
  have hs : 0 < slot := by dsimp [slot]; positivity
  have hcost := survivingCost_le thick thin heq.symm.le w rate hR.le A hw hp hs hδ'
    (fun e => (hk j hj p hp e).1)
  have hm (e : Supply) : ⌊p * (supplyMass e : ℝ) / slot⌋₊ = slotCount K d out e :=
    (slotCount_eq hK hd ho hp e).symm
  simp only [hm, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hcost
  have htp : slot = p * t := by dsimp [slot,t]; ring
  have hslotTerm (e : Supply) : slots e / (4 * slot) = (slots e / (4 * t)) / p := by
    rw [htp]
    field_simp
  have hsum : (∑ e, (slotCount K d out e : ℝ) / (4 * slot)) = (∑ e, slots e / (4 * t)) / p := by
    rw [sum_div]
    exact sum_congr rfl fun e _ => hslotTerm e
  change survivingCost w p slot ≤ _
  apply hcost.trans
  calc
    _ = ρ * (oldSquares thick thin / p) + B * ((Fintype.card J : ℝ) / p) := by
      rw [hsum]
      dsimp only [ρ, B, r]
      field_simp [hp.ne', (sub_pos.mpr hδ').ne']
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      have he : (Fintype.card J : ℝ) ≤ (P : ℝ) * d := by exact_mod_cast hJ
      have hcount : (Fintype.card J : ℝ) / p ≤ (d : ℝ) ^ 2 * (P : ℝ) ^ 2 := by
        dsimp [p]
        rw [div_div_eq_mul_div, div_one]
        nlinarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (P : ℝ) * d by positivity)]
      exact (mul_le_mul_of_nonneg_left hcount hB).trans_eq (by ring)

end Cslib.Circuits.Frontier.ShrinkPacking
