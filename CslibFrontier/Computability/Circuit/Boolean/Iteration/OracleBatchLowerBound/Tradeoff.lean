/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.FiniteBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic advice–query tradeoff for batched permutation inversion

This module specializes the exact finite compression inequality
`oracle_batch_inversion_finite_lower_bound` to `N = 2 ^ n` and derives the asymptotic
advice–query tradeoff for `k`-instance batched permutation inversion.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.LargeEpsBounds`: bundled consequences (`2 ^ (ε * n) > 256`,
  `ε * n > 8`, and `33 ≤ n`) of the large-`n` regime `0 < ε < 1 / 4` and
  `32 * e / ε ≤ 2 ^ (ε * n)`.

## Main results

* `Cslib.Circuits.Boolean.Iteration.large_n_bounds_of_eps`: derives `LargeEpsBounds n ε` from the
  regime hypotheses.
* `Cslib.Circuits.Boolean.Iteration.oracle_batch_inversion_tradeoff`: for `0 < ε < 1 / 4`,
  `2 ^ (ε * n) ≥ 32 * e / ε`, `1 ≤ k ≤ 2 ^ ((1 - 2 * ε) * n)`, and
  `Q ≤ (ε / (32 * e)) * 2 ^ ((1 - ε) * n)`, any `(S, Q)` batched permutation inverter satisfies
  `S + 1 ≥ (3 * ε / 16) * n * 2 ^ n ∨ (1 ≤ Q ∧ (S + 1) * Q ≥ (ε ^ 2 / 8) * k * n * 2 ^ n)`.

## Implementation notes

The proof balances the two negative terms in `finite_lower_bound_simplified` by taking
`r = min ⌊2 ^ n / (2 * k)⌋ ⌊x₂⌋₊`, where `x₂ = (ε * n) / (4 * (n + 1)) * (2 ^ n - k) / Q`.
Choosing `r ≤ x₂` caps the cross-batch penalty at `(ε * n) / 4`, leaving at least `(3 / 4) * ε * n`
bits per element; the two arms of `min r₁ r₂` yield the advice-dominated and product-dominated
branches of the tradeoff respectively.
-/

public section

namespace Cslib.Circuits.Boolean.Iteration

/-- Consequences of the large-`n` parameter regime `0 < ε < 1 / 4` and
`32 * e / ε ≤ 2 ^ (ε * n)` used by both the advice–query tradeoff and the circuit lower bound. -/
structure LargeEpsBounds (n : ℕ) (ε : ℝ) : Prop where
  /-- `2 ^ (ε * n)` strictly exceeds `256`. -/
  two_rpow_gt : (256 : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ))
  /-- `ε * n` strictly exceeds `8`. -/
  eps_mul_gt : (8 : ℝ) < ε * (n : ℝ)
  /-- The block length `n` is at least `33`. -/
  le_n : 33 ≤ n

/-- Derive `LargeEpsBounds n ε` from `0 < ε < 1 / 4` and `32 * e / ε ≤ 2 ^ (ε * n)`. -/
theorem large_n_bounds_of_eps {n : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hn_large : 32 * Real.exp 1 / ε ≤ (2 : ℝ) ^ (ε * (n : ℝ))) :
    LargeEpsBounds n ε := by
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2en_gt : (256 : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) := by
    have h1 : (256 : ℝ) < 32 * Real.exp 1 / ε := (lt_div_iff₀ hε_pos).mpr (by linarith)
    linarith
  have hεn_gt : (8 : ℝ) < ε * (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (8 : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) := by
      have : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
      linarith
    exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow
  have hn_ge : 33 ≤ n := by
    have hmul : ε * (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hε_lt.le (Nat.cast_nonneg n)
    by_contra hlt
    have : (n : ℝ) ≤ 32 := by exact_mod_cast Nat.le_of_not_lt hlt
    linarith
  exact ⟨h2en_gt, hεn_gt, hn_ge⟩

section AsymptoticAnalysis

/-- Elementary factorial lower bound `m * log₂(m / e) ≤ log₂(m!)` for `m ≥ 1`, derived directly
from `m^m / m! ≤ e^m`. -/
private theorem mul_logb_div_exp_le_logb_factorial {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.logb 2 ((m : ℝ) / Real.exp 1) ≤ Real.logb 2 (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  real_log [Real.logb, Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m]

/-- Simplified finite lower bound at `N = 2 ^ n` using `m! ≥ (m / e)^m`, `⌈log₂ k⌉ < log₂ k + 1`,
and `⌈log₂ m⌉ ≤ n`. -/
private theorem finite_lower_bound_simplified {n k r S Q : ℕ}
    (hk : 1 ≤ k) (hkN : k < 2 ^ n) (hr : 1 ≤ r) (hm : r * k ≤ 2 ^ n)
    (advice : Equiv.Perm (Fin (2 ^ n)) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin (2 ^ n)) →
      QueryTree (Fin (2 ^ n)) (Fin (2 ^ n)) (Fin k → Fin (2 ^ n)) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j)) :
    ((r * k : ℕ) : ℝ) *
      (Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) -
        ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)) ≤
      (S : ℝ) + 1 := by
  have hbase := oracle_batch_inversion_finite_lower_bound hk hkN hr hm advice alg halg
  set m := r * k
  have hm_pos_nat : 1 ≤ m := Nat.mul_le_mul hr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hNk_pos : (0 : ℝ) < ((2 ^ n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkN
  have hfac := mul_logb_div_exp_le_logb_factorial hm_pos_nat
  have hclog_k : (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 :=
    (Cslib.BitString.clog_two_lt_logb_add_one hk).le
  have hclog_m : (Nat.clog 2 m : ℝ) ≤ (n : ℝ) := by
    have hnat : Nat.clog 2 m ≤ n :=
      (Nat.clog_mono_right 2 hm).trans_eq (Nat.clog_pow 2 n (by norm_num))
    exact_mod_cast hnat
  have hlog_eq :
      Real.logb 2 ((m : ℝ) / Real.exp 1) - (Real.logb 2 (k : ℝ) + 2) =
        Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) := by real_log [m, Real.logb]
  have hterm1 : (m : ℝ) * Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) ≤
      Real.logb 2 (m.factorial : ℝ) - (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) := by
    have h1 : (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) ≤ (m : ℝ) * (Real.logb 2 (k : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    rw [← hlog_eq]
    linarith
  have hterm2 :
      ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (2 ^ n - k) : ℕ) : ℝ) * (1 + (Nat.clog 2 m : ℝ)) ≤
        (m : ℝ) * (((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)) := by
    have hmk_le : ((m - k : ℕ) : ℝ) ≤ (r : ℝ) * (k : ℝ) := by
      exact_mod_cast Nat.sub_le m k
    have hfrac : ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (2 ^ n - k) : ℕ) : ℝ) ≤
        (m : ℝ) * ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) := by
      push_cast
      rw [div_le_iff₀ (mul_pos hk_pos hNk_pos)]
      have heq : (m : ℝ) * ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) *
          ((k : ℝ) * ((2 ^ n - k : ℕ) : ℝ)) = (Q : ℝ) * (m : ℝ) * ((r : ℝ) * (k : ℝ)) := by
        field_simp [hNk_pos.ne']
      rw [heq]
      gcongr
    calc ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (2 ^ n - k) : ℕ) : ℝ) * (1 + (Nat.clog 2 m : ℝ))
        ≤ ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (2 ^ n - k) : ℕ) : ℝ) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (m : ℝ) * ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = (m : ℝ) * (((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)) := by ring
  linarith

private theorem eps_mul_le_logb_div_four_exp {x r : ℝ}
    (hr : 4 * Real.exp 1 * (2 : ℝ) ^ x ≤ r) :
    x ≤ Real.logb 2 (r / (4 * Real.exp 1)) := by
  have : 0 < r := lt_of_lt_of_le (by positivity) hr
  real_log [Real.logb, hr]

end AsymptoticAnalysis

/-- **Theorem 4 (Part 2, asymptotic advice–query tradeoff)**: For `0 < ε < 1 / 4`, `n` with
`2^(ε * n) ≥ 32 * e / ε`, `1 ≤ k ≤ 2^((1 - 2ε) n)`, and `Q ≤ (ε / (32 * e)) * 2^((1 - ε) n)`
(including `Q = 0`), any `S`-bit advice, `Q`-query deterministic oracle algorithm inverting
every `π ∈ Equiv.Perm (Fin (2 ^ n))` on all distinct `k`-tuples satisfies either
`S + 1 ≥ (3ε / 16) * n * 2^n` or `1 ≤ Q ∧ (S + 1) * Q ≥ (ε² / 8) * k * n * 2^n`. -/
theorem oracle_batch_inversion_tradeoff {n k S Q : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hn_large : 32 * Real.exp 1 / ε ≤ (2 : ℝ) ^ (ε * (n : ℝ)))
    (hk_pos : 1 ≤ k) (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)))
    (hQ_le : (Q : ℝ) ≤ (ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)))
    (advice : Equiv.Perm (Fin (2 ^ n)) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin (2 ^ n)) →
      QueryTree (Fin (2 ^ n)) (Fin (2 ^ n)) (Fin k → Fin (2 ^ n)) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j)) :
    (3 * ε / 16) * (n : ℝ) * (2 : ℝ) ^ n ≤ (S : ℝ) + 1 ∨
      (1 ≤ Q ∧ (ε ^ 2 / 8) * (k : ℝ) * (n : ℝ) * (2 : ℝ) ^ n ≤ ((S : ℝ) + 1) * (Q : ℝ)) := by
  -- Phase 1: Derive domain-size and gap estimates from the large-`n` regime.
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hbounds := large_n_bounds_of_eps hε_pos hε_lt hn_large
  have h2en_gt := hbounds.two_rpow_gt
  have hn_gt : (32 : ℝ) < (n : ℝ) := by
    have : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbounds.le_n
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hpow2 : (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 = (2 : ℝ) ^ n := by
    real_log
  have hpow1 : (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ)) = (2 : ℝ) ^ n := by real_log
  have hk_mul_sq : (k : ℝ) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 ≤ (2 : ℝ) ^ n := by
    calc (k : ℝ) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2
        ≤ (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ n := hpow2
  have hk_small : (k : ℝ) * 65536 < (2 : ℝ) ^ n := by
    have hsq : (65536 : ℝ) < ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 := by nlinarith
    have h1 : (k : ℝ) * 65536 < (k : ℝ) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 := by gcongr
    linarith
  have hkN : k < 2 ^ n := by
    have hlt : (k : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hlt
  have hNk_ge : (9 / 10 : ℝ) * (2 : ℝ) ^ n ≤ ((2 ^ n - k : ℕ) : ℝ) := by
    have hNk_real : ((2 ^ n - k : ℕ) : ℝ) = (2 : ℝ) ^ n - (k : ℝ) := by
      rw [Nat.cast_sub hkN.le, Nat.cast_pow, Nat.cast_ofNat]
    rw [hNk_real]
    linarith
  have h4e2en_ge : (2048 : ℝ) ≤ 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) := by
    calc (2048 : ℝ) = 4 * 2 * 256 := by norm_num
      _ ≤ 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) := by gcongr
  -- Phase 2: Analyze the batch-count cap `r₁ = ⌊2 ^ n / (2 * k)⌋` and settle `Q = 0`.
  set r₁ : ℕ := 2 ^ n / (2 * k)
  have hr₁_mul_le : r₁ * k ≤ 2 ^ n :=
    (Nat.mul_le_mul_left r₁ (by omega : k ≤ 2 * k)).trans (Nat.div_mul_le_self (2 ^ n) (2 * k))
  have hr₁_ge_quarter : (2 : ℝ) ^ n / (4 * (k : ℝ)) ≤ (r₁ : ℝ) := by
    have hmod : (2 * k) * r₁ + 2 ^ n % (2 * k) = 2 ^ n := Nat.div_add_mod (2 ^ n) (2 * k)
    have hlt : 2 ^ n % (2 * k) < 2 * k := Nat.mod_lt (2 ^ n) (by omega)
    have hnat : 2 ^ n < (2 * k) * (r₁ + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hreal : (2 : ℝ) ^ n < (2 * (k : ℝ)) * ((r₁ : ℝ) + 1) := by exact_mod_cast hnat
    have hdiv : (2 : ℝ) ^ n / (2 * (k : ℝ)) < (r₁ : ℝ) + 1 :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mpr (by linarith)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n / (2 * (k : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h3 : (2 : ℝ) ^ n / (4 * (k : ℝ)) = (2 : ℝ) ^ n / (2 * (k : ℝ)) / 2 := by ring
    linarith
  have hr₁_mul_k_ge : (2 : ℝ) ^ n / 4 ≤ (r₁ : ℝ) * (k : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hr₁_ge_quarter hk_real_pos.le
    have heq : (2 : ℝ) ^ n / (4 * (k : ℝ)) * (k : ℝ) = (2 : ℝ) ^ n / 4 := by
      field_simp [hk_real_pos.ne']
    linarith
  have hr₁_ge_4e : 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (r₁ : ℝ) := by
    have h1 : ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 / 4 ≤ (2 : ℝ) ^ n / (4 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
      linarith [hk_mul_sq]
    have h2 : 16 * Real.exp 1 ≤ (2 : ℝ) ^ (ε * (n : ℝ)) := by
      have : 16 * Real.exp 1 ≤ 32 * Real.exp 1 / ε :=
        (le_div_iff₀ hε_pos).mpr (by nlinarith)
      linarith
    nlinarith [sq ((2 : ℝ) ^ (ε * (n : ℝ)))]
  have hr₁_pos : 1 ≤ r₁ := by
    have : (1 : ℝ) ≤ (r₁ : ℝ) := by linarith
    exact_mod_cast this
  by_cases hQ0 : Q = 0
  · left
    have hfin := finite_lower_bound_simplified hk_pos hkN hr₁_pos hr₁_mul_le advice alg halg
    rw [hQ0, Nat.cast_zero, zero_mul, zero_div, zero_mul, sub_zero] at hfin
    have hlog_ge := eps_mul_le_logb_div_four_exp hr₁_ge_4e
    have hmul : (2 : ℝ) ^ n / 4 * (ε * (n : ℝ)) ≤
        ((r₁ * k : ℕ) : ℝ) * Real.logb 2 ((r₁ : ℝ) / (4 * Real.exp 1)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hr₁_mul_k_ge hlog_ge (by positivity) (by positivity)
    linarith
  -- Phase 3: For `Q ≥ 1`, balance the query penalty via `r₂ = ⌊x₂⌋₊` and take `r = min r₁ r₂`.
  · have hQ_pos_nat : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos_nat
    set x₂ : ℝ := (ε * (n : ℝ)) / (4 * ((n : ℝ) + 1)) * (((2 ^ n - k : ℕ) : ℝ) / (Q : ℝ))
    have hn_ratio : (9 / 10 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by positivity)]
      linarith
    have hQ_inv : (32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (2 : ℝ) ^ n / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos]
      have hcancel : (32 * Real.exp 1 / ε) * (ε / (32 * Real.exp 1)) = 1 := by
        field_simp [hε_pos.ne', he_pos.ne']
      calc (32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)) * (Q : ℝ)
          ≤ (32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)) *
              ((ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ))) := by gcongr
        _ = ((32 * Real.exp 1 / ε) * (ε / (32 * Real.exp 1))) *
              ((2 : ℝ) ^ ((1 - ε) * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ))) := by ring
        _ = (2 : ℝ) ^ n := by rw [hcancel, one_mul, hpow1]
    have hx₂Q : x₂ * (Q : ℝ) = (ε / 4) * ((n : ℝ) / ((n : ℝ) + 1)) * ((2 ^ n - k : ℕ) : ℝ) := by
      dsimp only [x₂]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hQ_pos.ne', hn1]
    have hx₂_ge : 6 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ x₂ := by
      have hfrac : (9 / 10 : ℝ) * ((2 : ℝ) ^ n / (Q : ℝ)) ≤ ((2 ^ n - k : ℕ) : ℝ) / (Q : ℝ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hNk_ge hQ_pos.le
      have hx₂_eq :
          x₂ = (ε / 4) * ((n : ℝ) / ((n : ℝ) + 1)) * (((2 ^ n - k : ℕ) : ℝ) / (Q : ℝ)) := by
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [x₂]
        field_simp [hn1, hQ_pos.ne']
      have hprod1 :
          (ε / 4) * (9 / 10) * ((9 / 10) * ((32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)))) ≤
          x₂ := by
        rw [hx₂_eq]
        gcongr
        exact (mul_le_mul_of_nonneg_left hQ_inv (by norm_num)).trans hfrac
      have hsimp :
          (ε / 4) * (9 / 10) * ((9 / 10) * ((32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)))) =
          (162 / 25 : ℝ) * (Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ))) := by
        field_simp [hε_pos.ne']
        ring
      have hcoef : (6 : ℝ) * (Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ))) ≤
          (162 / 25 : ℝ) * (Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    set r₂ : ℕ := ⌊x₂⌋₊
    have hr₂_le : (r₂ : ℝ) ≤ x₂ := Nat.floor_le (by positivity)
    have hr₂_gt : x₂ - 1 < (r₂ : ℝ) := by linarith [Nat.lt_floor_add_one x₂]
    have hr₂_ge_4e : 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (r₂ : ℝ) := by linarith
    -- Phase 4: Evaluate `finite_lower_bound_simplified` at `r = min r₁ r₂` and split on the cap.
    set r : ℕ := min r₁ r₂
    have hr_ge_4e : 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (r : ℝ) := by
      rcases le_total r₁ r₂ with h | h
      · simpa only [r, min_eq_left h] using hr₁_ge_4e
      · simpa only [r, min_eq_right h] using hr₂_ge_4e
    have hr_pos : 1 ≤ r := by
      have : (1 : ℝ) ≤ (r : ℝ) := by linarith
      exact_mod_cast this
    have hr_mul_le : r * k ≤ 2 ^ n :=
      (Nat.mul_le_mul_right k (min_le_left r₁ r₂)).trans hr₁_mul_le
    have hfin := finite_lower_bound_simplified hk_pos hkN hr_pos hr_mul_le advice alg halg
    have hlog_ge := eps_mul_le_logb_div_four_exp hr_ge_4e
    have hcase2_le :
        ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1) ≤ ε * (n : ℝ) / 4 := by
      have hNk_pos : (0 : ℝ) < ((2 ^ n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkN
      have hr_le_x₂ : (r : ℝ) ≤ x₂ := by
        have : (r : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast min_le_right r₁ r₂
        linarith
      calc ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)
          ≤ ((Q : ℝ) * x₂ / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1) := by gcongr
        _ = ε * (n : ℝ) / 4 := by
            rw [mul_comm (Q : ℝ) x₂, hx₂Q]
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hNk_pos.ne', hn1]
    have hS_ge : (r : ℝ) * (k : ℝ) * ((3 / 4 : ℝ) * (ε * (n : ℝ))) ≤ (S : ℝ) + 1 := by
      have hmul : (r : ℝ) * (k : ℝ) * ((3 / 4 : ℝ) * (ε * (n : ℝ))) ≤
          ((r * k : ℕ) : ℝ) *
            (Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) -
              ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    rcases le_total r₁ r₂ with hle | hle
    · left
      have hr_eq : r = r₁ := min_eq_left hle
      rw [hr_eq] at hS_ge
      have hmul := mul_le_mul_of_nonneg_right hr₁_mul_k_ge
        (by positivity : 0 ≤ (3 / 4 : ℝ) * (ε * (n : ℝ)))
      linarith
    · right
      refine ⟨hQ_pos_nat, ?_⟩
      have hr_eq : r = r₂ := min_eq_right hle
      rw [hr_eq] at hS_ge
      have hr₂_ge_frac : (9 / 10 : ℝ) * x₂ ≤ (r₂ : ℝ) := by linarith
      have hr₂Q : (9 / 10 : ℝ) * ((ε / 4) * (9 / 10) * ((9 / 10) * (2 : ℝ) ^ n)) ≤
          (r₂ : ℝ) * (Q : ℝ) := by
        have h1 : (9 / 10 : ℝ) * (x₂ * (Q : ℝ)) ≤ (r₂ : ℝ) * (Q : ℝ) := by
          have := mul_le_mul_of_nonneg_right hr₂_ge_frac hQ_pos.le
          linarith
        have h2 : (ε / 4) * (9 / 10) * ((9 / 10) * (2 : ℝ) ^ n) ≤ x₂ * (Q : ℝ) := by
          rw [hx₂Q]
          gcongr
        linarith
      have hmul := mul_le_mul_of_nonneg_right hS_ge hQ_pos.le
      have h1 := mul_le_mul_of_nonneg_right hr₂Q
        (by positivity : 0 ≤ (k : ℝ) * ((3 / 4 : ℝ) * (ε * (n : ℝ))))
      have hcoef : (1 / 8 : ℝ) * (ε ^ 2 * (k : ℝ) * (n : ℝ) * (2 : ℝ) ^ n) ≤
          (2187 / 16000 : ℝ) * (ε ^ 2 * (k : ℝ) * (n : ℝ) * (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith

end Cslib.Circuits.Boolean.Iteration
