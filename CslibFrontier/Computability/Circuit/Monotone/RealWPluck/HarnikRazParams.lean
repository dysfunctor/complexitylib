/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transcendental-Free Harnik–Raz Parameter Soundness and Padding Helpers

Verifies the explicit integer parameter schedule from
`CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs` for the `k`-dependent
Harnik–Raz [HarnikRaz2000] polynomial-graph family: the spread-lemma threshold `(P1)`, column-count
injectivity `m_k(ℓ) < q_k(ℓ)`, product Bernoulli NO-soundness `(P2)`, and strict doubling step
bounds `n_k(ℓ) < n_k(ℓ + 1) < 4 n_k(ℓ)` (`prop_hr_parameters_sound`).

Also proves monotonicity of `hrN`, the specification of `hrEll`, and coordinate embedding
properties of `padToN`. Assembling these parameter bounds with prefix approximation into the final
superpolynomial lower bound is tracked in issue #12099.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.hrR_ge_two`,
  `Cslib.Circuits.Monotone.RealWPluck.hrBits_le_bound`,
  `Cslib.Circuits.Monotone.RealWPluck.hrQ_ge_four_mul`,
  `Cslib.Circuits.Monotone.RealWPluck.hrQ_ge_eight_mul_hrR`: explicit parameter bounds relating
  `hrR`, `hrBits`, and `hrQ`.
* `Cslib.Circuits.Monotone.RealWPluck.hrP1`,
  `Cslib.Circuits.Monotone.RealWPluck.hrCol_lt_hrQ`,
  `Cslib.Circuits.Monotone.RealWPluck.hrGraph_card`,
  `Cslib.Circuits.Monotone.RealWPluck.hrP2_no_sound`,
  `Cslib.Circuits.Monotone.RealWPluck.hrN_step_bounds`,
  `Cslib.Circuits.Monotone.RealWPluck.prop_hr_parameters_sound`: full parameter soundness `(P1)`,
  `hrCol k ℓ < hrQ k ℓ`, `(P2)`, and `hrN k ℓ < hrN k (ℓ + 1) < 4 * hrN k ℓ`.
* `Cslib.Circuits.Monotone.RealWPluck.hrN_ge_sq_succ`,
  `Cslib.Circuits.Monotone.RealWPluck.hrN_ge_self`,
  `Cslib.Circuits.Monotone.RealWPluck.hrN_strictMono_from`,
  `Cslib.Circuits.Monotone.RealWPluck.hrN_mono_from`,
  `Cslib.Circuits.Monotone.RealWPluck.hrEll_spec`,
  `Cslib.Circuits.Monotone.RealWPluck.hrEll_hrN`: growth, monotonicity, and inverse parameter
  characterization for `hrN` and `hrEll`.
* `Cslib.Circuits.Monotone.RealWPluck.mem_padToN_iff_lt`,
  `Cslib.Circuits.Monotone.RealWPluck.not_mem_padToN_of_ge`,
  `Cslib.Circuits.Monotone.RealWPluck.padToN_subset_iff`,
  `Cslib.Circuits.Monotone.RealWPluck.padToN_nonempty`: coordinate embedding lemmas for `padToN`.

## References

* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open Cslib.Combinatorics.BernoulliSubset
open scoped BigOperators

/-! ### Elementary Parameter Verification (`prop_hr_parameters_sound`) -/

private theorem two_mul_lt_two_pow {n : ℕ} (hn : 4 ≤ n) : 2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ≤ 2 ^ m := by nat_log
    rw [pow_succ]; omega

private theorem self_le_two_pow_pred {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ]; omega

private theorem hrR_lt_pow {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrR k ℓ < 2 ^ (hrL ℓ + hrB k ℓ + 7) := by
  have hL3 : 3 ≤ hrL ℓ := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hB4 : 4 ≤ hrB k ℓ := Nat.le_log_of_pow_le (by norm_num) (by grind)
  have hM_lt : hrM k ℓ < 2 ^ (hrB k ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (hrM k ℓ)
  have hB_lt : 2 * hrB k ℓ < 2 ^ hrB k ℓ := two_mul_lt_two_pow hB4
  have h24 : 24 * (hrM k ℓ + hrB k ℓ) < 2 ^ (hrB k ℓ + 6) := by
    rw [show 2 ^ (hrB k ℓ + 1) = 2 * 2 ^ hrB k ℓ by ring] at hM_lt
    rw [show 2 ^ (hrB k ℓ + 6) = 64 * 2 ^ hrB k ℓ by ring]
    omega
  rw [show hrR k ℓ = ℓ * (24 * (hrM k ℓ + hrB k ℓ)) by rw [hrR]; ring, hrL]
  nat_log

/-- Lower bound `2 ≤ hrR k ℓ` for `ℓ ≥ 1`. -/
theorem hrR_ge_two {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 2 ≤ hrR k ℓ := by
  rw [hrR, hrM]; nlinarith only [hℓ]

scoped grind_pattern hrR_ge_two => hrR k ℓ

/-- Upper bound on the field extension degree `hrBits k ℓ`. -/
theorem hrBits_le_bound {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrBits k ℓ ≤ k * (k - 1) / 2 + hrL ℓ + hrB k ℓ + 9 := by
  have hclog := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (hrR_lt_pow hk hℓ).le
  grind

/-- Lower bound `4 * 2^{k(k-1)/2} * hrR k ℓ ≤ hrQ k ℓ`. -/
theorem hrQ_ge_four_mul {k ℓ : ℕ} :
    4 * 2 ^ (k * (k - 1) / 2) * hrR k ℓ ≤ hrQ k ℓ := by
  rw [hrQ, hrBits]
  nat_log

/-- Lower bound `8 * hrR k ℓ ≤ hrQ k ℓ` for `k ≥ 2`. -/
theorem hrQ_ge_eight_mul_hrR {k ℓ : ℕ} (hk : 2 ≤ k) :
    8 * hrR k ℓ ≤ hrQ k ℓ := by
  have h1 : 1 ≤ k * (k - 1) / 2 := by
    have : 2 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega : 1 ≤ k - 1)
    nat_log
  rw [hrQ, hrBits]
  nat_log

/-- Spread-to-field ratio upper bound `hrR k ℓ / hrQ k ℓ ≤ 1 / 8` for `k ≥ 2`. -/
theorem hrR_div_hrQ_le_eighth {k ℓ : ℕ} (hk : 2 ≤ k) :
    (hrR k ℓ : ℝ) / (hrQ k ℓ : ℝ) ≤ (1 : ℝ) / 8 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (hrQ_pos k ℓ))]
  have hnat : (8 * hrR k ℓ : ℝ) ≤ (hrQ k ℓ : ℝ) := by
    exact_mod_cast hrQ_ge_eight_mul_hrR (ℓ := ℓ) hk
  linarith

/-- Spread-lemma parameter inequality `(P1)` for `k ≥ 2` and `ℓ ≥ max 10 k`. -/
theorem hrP1 {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    24 * (Nat.log 2 (2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ) + 1) ≤ hrR k ℓ := by
  have h10 : 10 ≤ ℓ := le_trans (le_max_left 10 k) hℓ
  have hkℓ : k ≤ ℓ := le_trans (le_max_right 10 k) hℓ
  have hL_lt_ℓ : Nat.log 2 ℓ < ℓ := by nat_log
  have hR_lt := hrR_lt_pow hk hℓ
  rw [hrL] at hR_lt
  have hlog :
      Nat.log 2 (2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ) <
        ℓ * (hrM k ℓ + hrB k ℓ) := by
    have hexp :
        k + 1 + (Nat.log 2 ℓ + 1) * 2 + (k + 1 + (Nat.log 2 ℓ + hrB k ℓ + 7)) * ℓ ≤
          ℓ * (hrM k ℓ + hrB k ℓ) := by
      rw [hrM, hrL]
      nlinarith only [h10, hkℓ, hL_lt_ℓ]
    have hR0 : 0 < hrR k ℓ := by grind
    nat_log
  exact (Nat.mul_le_mul_left 24 hlog).trans_eq (by rw [hrR]; ring)

/-- Column count strictly fits inside the finite field order: `hrCol k ℓ < hrQ k ℓ`. -/
theorem hrCol_lt_hrQ {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrCol k ℓ < hrQ k ℓ := by
  have h10 : 10 ≤ ℓ := le_trans (le_max_left 10 k) hℓ
  set t := k * (k - 1) / 2
  have hk_le_pow : k ≤ 2 ^ t := by
    have ht_ge : k - 1 ≤ t :=
      (Nat.le_div_iff_mul_le (by norm_num)).mpr
        (by have := Nat.mul_le_mul_right (k - 1) hk; linarith)
    exact (self_le_two_pow_pred (by omega)).trans (Nat.pow_le_pow_right (by norm_num) ht_ge)
  have hkb : k * hrBits k ℓ < 96 * 2 ^ t * (hrM k ℓ + hrB k ℓ) := by
    have h1 : k * hrBits k ℓ ≤ k * t + k * (hrL ℓ + hrB k ℓ + 9) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left k (by have := hrBits_le_bound hk hℓ; omega)
    have h2 : k * t < k * 2 ^ t := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by omega)
    have h3 : k * (hrL ℓ + hrB k ℓ + 9) ≤ 2 ^ t * (hrL ℓ + hrB k ℓ + 9) :=
      Nat.mul_le_mul_right _ hk_le_pow
    have h4 : k * 2 ^ t + 2 ^ t * (hrL ℓ + hrB k ℓ + 9) ≤ 2 ^ t * (hrM k ℓ + hrB k ℓ) := by
      have hMB : hrL ℓ + k + 9 + hrB k ℓ ≤ hrM k ℓ + hrB k ℓ := by grind
      have := Nat.mul_le_mul_left (2 ^ t) hMB
      linarith
    nlinarith only [h1, h2, h3, h4]
  have hq : ℓ * (96 * 2 ^ t * (hrM k ℓ + hrB k ℓ)) ≤ hrQ k ℓ := by
    have h := hrQ_ge_four_mul (k := k) (ℓ := ℓ)
    rw [hrR] at h
    linarith only [h]
  rw [show hrCol k ℓ = ℓ * (k * hrBits k ℓ) by rw [hrCol]; ring]
  exact (Nat.mul_lt_mul_of_pos_left hkb (by omega)).trans_le hq

/-- Every polynomial graph `hrGraph k ℓ P` has exact cardinality `hrCol k ℓ`. -/
@[simp]
theorem hrGraph_card (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) :
    (hrGraph k ℓ P).card = hrCol k ℓ := by
  rw [hrGraph, Finset.card_image_of_injective _ fun _ _ hij => (Prod.mk.inj hij).left,
    Finset.card_univ, Fintype.card_fin]

/-- NO-soundness `(P2)`: a `Ber(1/4)` grid contains some polynomial graph with probability
at most `q_k^{-d_k} ≤ 2^{-20}` for `k ≥ 2` and `ℓ ≥ 10`. -/
theorem hrP2_no_sound {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 10 ≤ ℓ) :
    bernProb Finset.univ ((1 : ℝ) / 4)
      (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) =>
        ∃ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), hrGraph k ℓ P ⊆ Y) ≤
      ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ ∧
    ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ ≤ (2 : ℝ) ^ (-(20 : ℤ)) := by
  constructor
  · calc bernProb Finset.univ ((1 : ℝ) / 4)
          (fun Y => ∃ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), hrGraph k ℓ P ⊆ Y)
        ≤ ∑ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ),
            bernProb Finset.univ ((1 : ℝ) / 4) (fun Y => hrGraph k ℓ P ⊆ Y) :=
          (bernProb_congr fun _ _ => by simp only [Finset.mem_univ, true_and]).symm.trans_le
            (bernProb_exists_le Finset.univ Finset.univ (by norm_num) (by norm_num) _)
      _ = ∑ _P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), ((1 : ℝ) / 4) ^ hrCol k ℓ :=
          Finset.sum_congr rfl fun P _ => by
            rw [bernProb_subset (Finset.subset_univ _), hrGraph_card]
      _ = ((hrQ k ℓ : ℝ) ^ (hrD k ℓ)) * ((1 : ℝ) / 4) ^ hrCol k ℓ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
      _ = ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ := by
          have hq_eq : (hrQ k ℓ : ℝ) ^ (hrD k ℓ) = (2 : ℝ) ^ (hrCol k ℓ) := by
            rw [hrQ, hrD, hrCol, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
          have h4_eq : ((1 : ℝ) / 4) ^ hrCol k ℓ = (((2 : ℝ) ^ (hrCol k ℓ)) ^ 2)⁻¹ := by
            rw [one_div, inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hq_eq, h4_eq]
          field_simp [show (2 : ℝ) ^ hrCol k ℓ ≠ 0 by positivity]
  · have hexp : 20 ≤ hrBits k ℓ * hrD k ℓ := by
      rw [hrD]
      exact le_trans (by norm_num) (Nat.mul_le_mul (hrBits_ge_two k ℓ) (Nat.mul_le_mul hk hℓ))
    have hpow : (2 : ℝ) ^ (20 : ℕ) ≤ (hrQ k ℓ : ℝ) ^ (hrD k ℓ) := by
      rw [hrQ, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hexp
    rw [zpow_neg]
    exact_mod_cast inv_anti₀ (by positivity) hpow

/-- Strict monotonicity and factor-4 step growth `hrN k ℓ < hrN k (ℓ + 1) < 4 * hrN k ℓ`. -/
theorem hrN_step_bounds {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrN k ℓ < hrN k (ℓ + 1) ∧ hrN k (ℓ + 1) < 4 * hrN k ℓ := by
  have h10 : 10 ≤ ℓ := le_trans (le_max_left 10 k) hℓ
  have hL_mono : hrL ℓ ≤ hrL (ℓ + 1) := Nat.log_mono_right (Nat.le_succ ℓ)
  have hB_mono : hrB k ℓ ≤ hrB k (ℓ + 1) := Nat.log_mono_right (by grind)
  have hR_mono : hrR k ℓ ≤ hrR k (ℓ + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 24 (Nat.le_succ ℓ)) (by grind)
  have hb_mono : hrBits k ℓ ≤ hrBits k (ℓ + 1) :=
    Nat.add_le_add_left (Nat.clog_mono_right 2 hR_mono) _
  have hq_mono : hrQ k ℓ ≤ hrQ k (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) hb_mono
  constructor
  · have hcol_lt : hrCol k ℓ < hrCol k (ℓ + 1) :=
      (Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self ℓ) (by omega)) (by grind)).trans_le
        (Nat.mul_le_mul_left _ hb_mono)
    exact (Nat.mul_lt_mul_of_pos_right hcol_lt (hrQ_pos k ℓ)).trans_le
      (Nat.mul_le_mul_left _ hq_mono)
  · have hL_up : hrL (ℓ + 1) ≤ hrL ℓ + 1 := by rw [hrL, hrL]; nat_log
    have hM_pos : 17 ≤ hrM k ℓ := by
      have : 3 ≤ hrL ℓ := Nat.le_log_of_pow_le (by norm_num) (by omega)
      grind
    have hB_up : hrB k (ℓ + 1) ≤ hrB k ℓ + 1 := by
      have : hrM k (ℓ + 1) ≤ hrM k ℓ + 1 := by grind
      rw [hrB, hrB]; nat_log
    have hB4 : 4 ≤ hrB k ℓ := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hR_up : hrR k (ℓ + 1) ≤ 2 * hrR k ℓ := by
      rw [hrR, hrR]
      have hMB : 21 ≤ hrM k ℓ + hrB k ℓ := by omega
      have hMB_up : hrM k (ℓ + 1) + hrB k (ℓ + 1) ≤ hrM k ℓ + hrB k ℓ + 2 := by grind
      nlinarith only [h10, hMB, hMB_up]
    have hclog_up : Nat.clog 2 (hrR k (ℓ + 1)) ≤ Nat.clog 2 (hrR k ℓ) + 1 := by nat_log
    have hb_up : hrBits k (ℓ + 1) ≤ hrBits k ℓ + 1 := by grind
    have hq_up : hrQ k (ℓ + 1) ≤ 2 * hrQ k ℓ := by rw [hrQ, hrQ]; nat_log
    have hb3 : 3 ≤ hrBits k ℓ := by
      have h2le : 2 ≤ k * (k - 1) :=
        le_trans (by norm_num) (Nat.mul_le_mul hk (by omega : 1 ≤ k - 1))
      have h1le : 1 ≤ k * (k - 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      grind
    have hmul_strict : (ℓ + 1) * (hrBits k ℓ + 1) < 2 * (ℓ * hrBits k ℓ) := by
      nlinarith only [h10, hb3]
    have hkq_pos : 0 < k * hrQ k ℓ := Nat.mul_pos (by omega) (hrQ_pos k ℓ)
    rw [hrN, hrN, hrCol, hrCol]
    calc k * (ℓ + 1) * hrBits k (ℓ + 1) * hrQ k (ℓ + 1)
        ≤ k * (ℓ + 1) * (hrBits k ℓ + 1) * (2 * hrQ k ℓ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hb_up) hq_up
      _ = 2 * (k * hrQ k ℓ) * ((ℓ + 1) * (hrBits k ℓ + 1)) := by ring
      _ < 2 * (k * hrQ k ℓ) * (2 * (ℓ * hrBits k ℓ)) :=
          Nat.mul_lt_mul_of_pos_left hmul_strict (by omega)
      _ = 4 * (k * ℓ * hrBits k ℓ * hrQ k ℓ) := by ring

/-- **Parameter Verification Proposition (Transcendental-Free Harnik–Raz Parameters).**
For all `k ≥ 2` and `ℓ ≥ max 10 k`: the spread-lemma inequality `(P1)` holds, `m_k(ℓ) < q_k(ℓ)`,
NO-soundness `(P2)` holds with `Pr_Y[∃ P, Γ(P) ⊆ Y] ≤ q_k^{-kℓ} ≤ 2^{-20}`, and
`n_k(ℓ) < n_k(ℓ + 1) < 4 n_k(ℓ)`. -/
theorem prop_hr_parameters_sound {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    24 * (Nat.log 2 (2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ) + 1) ≤ hrR k ℓ ∧
    hrCol k ℓ < hrQ k ℓ ∧
    bernProb Finset.univ ((1 : ℝ) / 4)
      (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) =>
        ∃ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), hrGraph k ℓ P ⊆ Y) ≤
      ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ ∧
    ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ ≤ (2 : ℝ) ^ (-(20 : ℤ)) ∧
    hrN k ℓ < hrN k (ℓ + 1) ∧
    hrN k (ℓ + 1) < 4 * hrN k ℓ :=
  ⟨hrP1 hk hℓ, hrCol_lt_hrQ hk hℓ, (hrP2_no_sound hk (le_trans (le_max_left 10 k) hℓ)).left,
   (hrP2_no_sound hk (le_trans (le_max_left 10 k) hℓ)).right, (hrN_step_bounds hk hℓ).left,
   (hrN_step_bounds hk hℓ).right⟩

/-! ### `hrEll` and `padToN` Coordinate Embedding Helpers -/

/-- Quadratic lower bound `(ℓ + 1)^2 ≤ hrN k ℓ` for `k ≥ 2` and `ℓ ≥ 1`. -/
theorem hrN_ge_sq_succ {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ℓ + 1) ^ 2 ≤ hrN k ℓ := by
  have hcol : 4 * ℓ ≤ hrCol k ℓ := by
    rw [hrCol]
    have := Nat.mul_le_mul (Nat.mul_le_mul_right ℓ hk) (hrBits_ge_two k ℓ)
    linarith
  have hR_ge : ℓ ≤ hrR k ℓ := by
    have hM : 12 ≤ hrM k ℓ := by grind
    rw [hrR]
    nlinarith only [hℓ, hM]
  have hq_ge : ℓ ≤ hrQ k ℓ := by
    have hpow : 1 ≤ 2 ^ (k * (k - 1) / 2) := Nat.one_le_two_pow
    have h4 := hrQ_ge_four_mul (k := k) (ℓ := ℓ)
    nlinarith only [hpow, hR_ge, h4]
  exact le_trans (by nlinarith only [hℓ] : (ℓ + 1) ^ 2 ≤ 4 * ℓ * ℓ)
    (Nat.mul_le_mul hcol hq_ge)

/-- Linear lower bound `ℓ ≤ hrN k ℓ` for `k ≥ 2` and `ℓ ≥ 1`. -/
theorem hrN_ge_self {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) : ℓ ≤ hrN k ℓ := by
  have h := hrN_ge_sq_succ hk hℓ
  nlinarith only [h, hℓ]

/-- Strict monotonicity of `hrN k` on `[max 10 k, ∞)`. -/
theorem hrN_strictMono_from {k ℓ₁ ℓ₂ : ℕ} (hk : 2 ≤ k) (hℓ₁ : max 10 k ≤ ℓ₁) (hlt : ℓ₁ < ℓ₂) :
    hrN k ℓ₁ < hrN k ℓ₂ := by
  induction ℓ₂ with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · exact (ih hlt').trans (hrN_step_bounds hk (hℓ₁.trans hlt'.le)).left
    · exact (hrN_step_bounds hk hℓ₁).left

/-- Weak monotonicity of `hrN k` on `[max 10 k, ∞)`. -/
theorem hrN_mono_from {k ℓ₁ ℓ₂ : ℕ} (hk : 2 ≤ k) (hℓ₁ : max 10 k ≤ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    hrN k ℓ₁ ≤ hrN k ℓ₂ :=
  hle.eq_or_lt.elim (fun h => h ▸ le_rfl) fun hlt => (hrN_strictMono_from hk hℓ₁ hlt).le

/-- Specification of `hrEll k N`: `max 10 k ≤ hrEll k N` and
`hrN k (hrEll k N) ≤ N < hrN k (hrEll k N + 1)`. -/
theorem hrEll_spec {k N : ℕ} (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N) :
    max 10 k ≤ hrEll k N ∧ hrN k (hrEll k N) ≤ N ∧ N < hrN k (hrEll k N + 1) := by
  set s := (Finset.Icc (max 10 k) N).filter (fun ℓ => hrN k ℓ ≤ N)
  have hmem0 : max 10 k ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, (hrN_ge_self hk (by omega)).trans hN⟩, hN⟩
  have hEq : hrEll k N = s.sup id := by
    simp only [hrEll, hk, hN, and_self, ↓reduceIte, s]
  obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup s ⟨max 10 k, hmem0⟩ id
  rw [id_eq] at hmeq
  have hmem' := Finset.mem_filter.mp ((hEq.trans hmeq).symm ▸ hm)
  have hge : max 10 k ≤ hrEll k N := (Finset.mem_Icc.mp hmem'.left).left
  refine ⟨hge, hmem'.right, Nat.lt_of_not_ge fun hleN => ?_⟩
  have hmem_succ : hrEll k N + 1 ∈ s :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, (hrN_ge_self hk (by omega)).trans hleN⟩, hleN⟩
  have hsup_le : hrEll k N + 1 ≤ hrEll k N := by
    rw [hEq] at hmem_succ ⊢
    exact Finset.le_sup (f := id) hmem_succ
  omega

/-- Any `m ≥ max 10 k` with `hrN k m ≤ N` lower-bounds `hrEll k N`. -/
theorem hrEll_ge_of_hrN_le {k m N : ℕ} (hk : 2 ≤ k) (hm : max 10 k ≤ m)
    (hN : hrN k m ≤ N) : m ≤ hrEll k N := by
  have hbase : hrN k (max 10 k) ≤ N := (hrN_mono_from hk le_rfl hm).trans hN
  have hmem : m ∈ (Finset.Icc (max 10 k) N).filter (fun ℓ => hrN k ℓ ≤ N) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm, (hrN_ge_self hk (by omega)).trans hN⟩, hN⟩
  have hEq : hrEll k N = ((Finset.Icc (max 10 k) N).filter (fun ℓ => hrN k ℓ ≤ N)).sup id := by
    simp only [hrEll, hk, hbase, and_self, ↓reduceIte]
  exact hEq ▸ Finset.le_sup (f := id) hmem

/-- Left inverse property `hrEll k (hrN k ℓ) = ℓ` for `ℓ ≥ max 10 k`. -/
theorem hrEll_hrN {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ) :
    hrEll k (hrN k ℓ) = ℓ := by
  have hge : ℓ ≤ hrEll k (hrN k ℓ) := hrEll_ge_of_hrN_le hk hℓ le_rfl
  have hle : hrN k (hrEll k (hrN k ℓ)) ≤ hrN k ℓ :=
    (hrEll_spec hk (hrN_mono_from hk le_rfl hℓ)).2.1
  exact le_antisymm (le_of_not_gt fun hlt => (hrN_strictMono_from hk hℓ hlt).not_ge hle) hge

private theorem prod_idx_lt {m q : ℕ} (i : Fin m) (j : Fin q) :
    i.val * q + j.val < m * q := by
  calc i.val * q + j.val < i.val * q + q := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * q := by ring
    _ ≤ m * q := Nat.mul_le_mul_right q i.isLt

private theorem prod_idx_div_mod {m q : ℕ} (hq : 0 < q) (i : Fin m) (j : Fin q) :
    (i.val * q + j.val) / q = i.val ∧ (i.val * q + j.val) % q = j.val :=
  ⟨by rw [mul_comm i.val q, Nat.mul_add_div hq, Nat.div_eq_of_lt j.isLt, add_zero],
   by rw [mul_comm i.val q, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]⟩

/-- Membership characterization for active coordinates `idx < m * q` under `padToN`. -/
theorem mem_padToN_iff_lt {m q N : ℕ} (hq : 0 < q) (z : Finset (Fin m × Fin q))
    (idx : Fin N) (hidx : idx.val < m * q) :
    idx ∈ padToN N z ↔
      (⟨idx.val / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)⟩,
       ⟨idx.val % q, Nat.mod_lt _ hq⟩) ∈ z := by
  rw [mem_padToN]
  constructor
  · rintro ⟨i, j, hij, heq⟩
    have hdm := prod_idx_div_mod hq i j
    rw [heq] at hdm
    have hi : (⟨idx.val / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)⟩ : Fin m) = i :=
      Fin.ext hdm.left
    have hj : (⟨idx.val % q, Nat.mod_lt _ hq⟩ : Fin q) = j := Fin.ext hdm.right
    rwa [hi, hj]
  · intro hmem
    exact ⟨_, _, hmem, by rw [mul_comm (idx.val / q) q]; exact Nat.div_add_mod idx.val q⟩

/-- Dummy coordinates `idx ≥ m * q` never belong to `padToN N z`. -/
theorem not_mem_padToN_of_ge {m q N : ℕ} (z : Finset (Fin m × Fin q))
    (idx : Fin N) (hidx : m * q ≤ idx.val) :
    idx ∉ padToN N z := by
  rw [mem_padToN]
  rintro ⟨i, j, _, heq⟩
  have := prod_idx_lt i j
  omega

/-- `padToN N` reflects and preserves subset inclusion whenever `m * q ≤ N` and `0 < q`. -/
theorem padToN_subset_iff {m q N : ℕ} (hq : 0 < q) (hN : m * q ≤ N)
    (A B : Finset (Fin m × Fin q)) :
    padToN N A ⊆ padToN N B ↔ A ⊆ B := by
  constructor
  · intro hsub p hp
    have hlt := prod_idx_lt p.fst p.snd
    let idx : Fin N := ⟨p.fst.val * q + p.snd.val, hlt.trans_le hN⟩
    have hB : idx ∈ padToN N B := hsub (mem_padToN.mpr ⟨p.fst, p.snd, hp, rfl⟩)
    rw [mem_padToN_iff_lt hq B idx hlt] at hB
    have hdm := prod_idx_div_mod hq p.fst p.snd
    rwa [show (⟨idx.val / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩,
        ⟨idx.val % q, Nat.mod_lt _ hq⟩) = p from
      Prod.ext (Fin.ext hdm.left) (Fin.ext hdm.right)] at hB
  · intro hsub idx hidx
    rcases mem_padToN.mp hidx with ⟨i, j, hij, heq⟩
    exact mem_padToN.mpr ⟨i, j, hsub hij, heq⟩

/-- `padToN N` preserves nonemptiness whenever `m * q ≤ N`. -/
theorem padToN_nonempty {m q N : ℕ} (hN : m * q ≤ N)
    {A : Finset (Fin m × Fin q)} (hA : A.Nonempty) :
    (padToN N A).Nonempty := by
  rcases hA with ⟨p, hp⟩
  exact ⟨⟨p.fst.val * q + p.snd.val, (prod_idx_lt p.fst p.snd).trans_le hN⟩,
    mem_padToN.mpr ⟨p.fst, p.snd, hp, rfl⟩⟩

/-- Every padded polynomial graph `padToN N (hrGraph k ℓ P)` is nonempty for `k, ℓ ≥ 1` and
`hrN k ℓ ≤ N`. -/
theorem padToN_hrGraph_nonempty {k ℓ N : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hN : hrN k ℓ ≤ N)
    (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) :
    (padToN N (hrGraph k ℓ P)).Nonempty := by
  refine padToN_nonempty hN (Finset.card_pos.mp ?_)
  rw [hrGraph_card, hrCol]
  have : 0 < hrBits k ℓ := by grind
  positivity

end Cslib.Circuits.Monotone.RealWPluck
