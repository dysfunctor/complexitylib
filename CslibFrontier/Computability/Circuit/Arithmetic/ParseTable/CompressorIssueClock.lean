/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeGraphReservation
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption

/-!
# Public issue costs at the two border clocks

Section 14 charges separately for the compressed position records, the surviving shared
bits and the original description. The first two terms save powers of the input length
against the larger clock. These savings dominate the clock gap and any fixed polynomial
in the hardware word width, even after rounding both clocks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14, compressing the larger clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable
open Filter Real

/-- Every constant multiple of the charged public issue cost eventually fits underneath
the rounded shorter clock, at the literal width and reservation of the border machine. -/
abbrev IssueCostFits (b a z ρ : ℝ) (cost : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
      let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
      let T := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
      ∀ ticks : ℕ, (ticks : ℝ) ≤
        ((U : ℝ) * ((n : ℝ) ^ (-(3 * a / 4)) + (n : ℝ) ^ (-z)) + R) * cost w →
        C * ticks ≤ T

/-- The public issue bound is little-o of the shorter clock. One threshold for the
reservation exponent works for every requested constant-factor saving. The three
summands charge compressed position records, surviving arc bits and description words. -/
theorem exists_issue_cost_threshold {b a z : ℝ} (hb : 0 < b) (hb' : b < 1)
    (ha : 2 * b < 3 * a / 4) (hz : 2 * b < z) {cost : ℕ → ℕ}
    (hcost : PolynomiallyBounded cost) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ρ < η → IssueCostFits b a z ρ cost := by
  let d := min (3 * a / 4) (min z (1 + b))
  have hd : 2 * b < d := lt_min ha (lt_min hz (by linarith))
  have hd₁ : d ≤ 3 * a / 4 := min_le_left ..
  have hd₂ : d ≤ z := (min_le_right ..).trans (min_le_left ..)
  have hd₃ : d ≤ 1 + b := (min_le_right ..).trans (min_le_right ..)
  let γ := (d - 2 * b) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hgap : 1 + b - d + γ < 1 - b := by dsimp [γ]; linarith
  obtain ⟨η, hη, H⟩ := exists_word_cost_threshold hγ hcost
  refine ⟨η, hη, fun ρ hρ hρη C => ?_⟩
  filter_upwards [H ρ hρ hρη, eventually_mul_rpow_le_rpow hgap (5 * C),
    eventually_ge_atTop 1] with n H hsave hn
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
  let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
  have hw : (cost w : ℝ) ≤ (n : ℝ) ^ γ := H
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (Nat.one_le_two_pow (n := ⌈(n : ℝ) ^ ρ⌉₊))
  have hu₁ : (1 : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ (1 + b) :=
    one_le_mul_of_one_le_of_one_le hR (one_le_rpow hn₁ (by linarith))
  have hu : (U : ℝ) ≤ 2 * ((R : ℝ) * (n : ℝ) ^ (1 + b)) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (R : ℝ) * (n : ℝ) ^ (1 + b))
    dsimp [U]
    linarith
  have hα : (n : ℝ) ^ (-(3 * a / 4)) ≤ (n : ℝ) ^ (-d) :=
    rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hζ : (n : ℝ) ^ (-z) ≤ (n : ℝ) ^ (-d) := rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hpow : (n : ℝ) ^ (1 + b - d) = (n : ℝ) ^ (1 + b) * (n : ℝ) ^ (-d) := by
    rw [sub_eq_add_neg, rpow_add hn₀]
  have hcopy : (R : ℝ) ≤ R * (n : ℝ) ^ (1 + b - d) :=
    le_mul_of_one_le_right (by positivity) (one_le_rpow hn₁ (by linarith))
  have htotal : (U : ℝ) * ((n : ℝ) ^ (-(3 * a / 4)) + (n : ℝ) ^ (-z)) + R ≤
      5 * (R : ℝ) * (n : ℝ) ^ (1 + b - d) := by
    have hrun := mul_le_mul hu (add_le_add hα hζ) (by positivity) (by positivity)
    rw [hpow] at hcopy ⊢
    linarith only [hrun, hcopy]
  change ∀ ticks : ℕ, (ticks : ℝ) ≤ _ * cost w → C * ticks ≤ _
  intro ticks ht
  apply Nat.le_floor
  rw [Nat.cast_mul]
  change (C : ℝ) * ticks ≤ (R : ℝ) * (n : ℝ) ^ (1 - b)
  calc
    (C : ℝ) * ticks ≤ C * ((5 * (R : ℝ) * (n : ℝ) ^ (1 + b - d)) * (n : ℝ) ^ γ) :=
      mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul htotal hw (by positivity) (by positivity)))
        (by positivity)
    _ = R * ((5 * C) * (n : ℝ) ^ (1 + b - d + γ)) := by rw [rpow_add hn₀]; ring
    _ ≤ R * (n : ℝ) ^ (1 - b) := mul_le_mul_of_nonneg_left hsave (by positivity)

open WordRAM.RegisterTrace.Compiler PublicControl PublicWiring

/-- Choose both exponents after the per-row polynomial and the two compression savings
are fixed. The same clocks and reservation serve the actual public graph, its native
coefficient evaluator, and every constant multiple of the compressed issue cost. -/
theorem exists_graph_and_issue_clocks {a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (cost : ℕ → ℕ) (hc : PolynomiallyBounded cost) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) :
    ∃ b ρ : ℝ, 0 < b ∧ b < 1 / 20 ∧ 0 < ρ ∧ ρ < b ∧
      RecordWords.NativeLinked.GraphCoefficientReservation b ρ emit addr sel cmp family alu ∧
      IssueCostFits b a z ρ cost := by
  let b := min (1 / 40 : ℝ) (min (3 * a / 16) (z / 4))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 / 40 := min_le_left ..
  have hb₂ : b ≤ 3 * a / 16 := (min_le_right ..).trans (min_le_left ..)
  have hb₃ : b ≤ z / 4 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨η, hη, H⟩ := exists_issue_cost_threshold hb (by linarith)
    (a := a) (z := z) (by linarith) (by linarith) hc
  obtain ⟨ρ, hρ, hρsmall, hg⟩ :=
    RecordWords.NativeLinked.exists_graph_coefficient_reservation_below hb (by linarith)
      hη emit addr sel cmp family alu
  exact ⟨b, ρ, hb, by linarith, hρ, hρsmall.trans_le (min_le_left ..), hg,
    H ρ hρ (hρsmall.trans_le (min_le_right ..))⟩

end Cslib.Circuits.Arithmetic.ParseTable
