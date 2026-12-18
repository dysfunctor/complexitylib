/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Asymptotic Fan-In-`k` and Fan-In-`2` Harnik–Raz Lower Bounds

Derives explicit asymptotic lower bounds for `δ · 4^{hrEll k N}` as `N → ∞` from the
transcendental-free integer parameter schedule of
`CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs` and
`CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams`
[HarnikRaz2000], [CavalarKumarRossman2022].

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.eventually_hrN_upper`: eventual asymptotic upper bound
  `hrN k m ≤ 192 k · 2^{k(k-1)/2} (1 + α)^2 m^2 (log_2 m)^2`.
* `Cslib.Circuits.Monotone.RealWPluck.eventually_hrEll_ge`: `hrEll k N → ∞` as `N → ∞`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_asymptotic_logb2_lb`: base-2 asymptotic bound for
  general `k ≥ 2` and `δ, ε > 0`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_asymptotic_kary_lb`: combined base-2 and base-`e`
  asymptotic bounds for general `k ≥ 2` and the simplified fan-in-2 constants `1 / (4√3)`,
  `(ln 2)^2 / (4√3)`, and `1 / (8√3)` for exponentially weak advantage `δ = 2^{-hrEll 2 N}`.

## References

* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

private theorem nat_le_real_logb2_of_pow_le {n m : ℕ} (h : 2 ^ n ≤ m) :
    (n : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hpow : (2 : ℝ) ^ n ≤ (m : ℝ) := by exact_mod_cast h
  real_log [Real.logb, hpow]

private theorem eventually_hrL_hrB_le_logb2 (k : ℕ) (A α : ℝ) (hα : 0 < α) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      (hrL m : ℝ) + (hrB k m : ℝ) + A ≤ (1 + α) * Real.logb 2 (m : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (k : ℝ) + 12 ≤ x ∧ 1 ≤ x ∧ Real.logb 2 (2 * x) + A ≤ α * x := by
    filter_upwards [Filter.eventually_ge_atTop ((k : ℝ) + 12), Filter.eventually_ge_atTop (1 : ℝ),
      Real.eventually_mul_log_add_le_rpow (1 / (α * Real.log 2)) ((1 + A) / α) one_pos]
      with x hxk hx1 hdom
    refine ⟨hxk, hx1, ?_⟩
    rw [Real.rpow_one] at hdom
    have hmul := mul_le_mul_of_nonneg_left hdom hα.le
    have hEq : α * (1 / (α * Real.log 2) * Real.log x + (1 + A) / α) =
        Real.logb 2 (2 * x) + A := by
      rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two, Real.logb]
      field_simp
      ring
    linarith
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp <|
    ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually hev
  refine ⟨max 2 M₀, fun m hm => ?_⟩
  obtain ⟨hxk, hx1, hdom⟩ := hM₀ m (le_of_max_le_right hm)
  simp only [Function.comp_apply] at hxk hx1 hdom
  have hm2 : 2 ≤ m := le_of_max_le_left hm
  have hL : (hrL m : ℝ) ≤ Real.logb 2 (m : ℝ) :=
    nat_le_real_logb2_of_pow_le (Nat.pow_log_le_self 2 (by omega))
  have hB : (hrB k m : ℝ) ≤ Real.logb 2 (2 * Real.logb 2 (m : ℝ)) :=
    (nat_le_real_logb2_of_pow_le (Nat.pow_log_le_self 2 (by grind))).trans <|
      Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast (by grind : 0 < hrM k m))
        (by rw [hrM]; cast_linarith [hL, hxk])
  linarith

private theorem hrQ_lt_eight_mul {k m : ℕ} (hm : 1 ≤ m) :
    hrQ k m < 8 * 2 ^ (k * (k - 1) / 2) * hrR k m := by
  have hR_ge2 : 2 ≤ hrR k m := hrR_ge_two hm
  have hclog_pos : 1 ≤ Nat.clog 2 (hrR k m) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by rw [pow_zero]; omega)
  have hpow_lt : 2 ^ (Nat.clog 2 (hrR k m) - 1) < hrR k m :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  have hpow_2r : 2 ^ Nat.clog 2 (hrR k m) < 2 * hrR k m := by
    conv_lhs => rw [show Nat.clog 2 (hrR k m) = (Nat.clog 2 (hrR k m) - 1) + 1 by omega, pow_succ]
    omega
  rw [hrQ, hrBits]
  calc 2 ^ (k * (k - 1) / 2 + 2 + Nat.clog 2 (hrR k m))
      = 4 * 2 ^ (k * (k - 1) / 2) * 2 ^ Nat.clog 2 (hrR k m) := by rw [pow_add, pow_add]; ring
    _ < 4 * 2 ^ (k * (k - 1) / 2) * (2 * hrR k m) :=
        Nat.mul_lt_mul_of_pos_left hpow_2r (by positivity)
    _ = 8 * 2 ^ (k * (k - 1) / 2) * hrR k m := by ring

/-- Eventual asymptotic upper bound on `hrN k m` in terms of `m^2 (log_2 m)^2`. -/
theorem eventually_hrN_upper {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 < α) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      (hrN k m : ℝ) ≤
        192 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (1 + α) ^ 2 *
          (m : ℝ) ^ 2 * (Real.logb 2 (m : ℝ)) ^ 2 := by
  set c := k * (k - 1) / 2
  obtain ⟨M₁, hM₁⟩ := eventually_hrL_hrB_le_logb2 k ((c : ℝ) + 9) α hα
  obtain ⟨M₂, hM₂⟩ := eventually_hrL_hrB_le_logb2 k ((k : ℝ) + 12) α hα
  refine ⟨max (max 10 k) (max M₁ M₂), fun m hm => ?_⟩
  have hb_le : (hrBits k m : ℝ) ≤ (1 + α) * Real.logb 2 (m : ℝ) :=
    le_trans (by cast_linarith [hrBits_le_bound hk (by omega : max 10 k ≤ m)])
      (hM₁ m (by omega))
  have hMB_le : (hrM k m : ℝ) + (hrB k m : ℝ) ≤ (1 + α) * Real.logb 2 (m : ℝ) := by
    rw [show (hrM k m : ℝ) + (hrB k m : ℝ) = (hrL m : ℝ) + (hrB k m : ℝ) + ((k : ℝ) + 12) by
      rw [hrM]; push_cast; ring]
    exact hM₂ m (by omega)
  have hQ_lt : (hrQ k m : ℝ) ≤ 192 * (2 : ℝ) ^ c * (m : ℝ) * ((hrM k m : ℝ) + (hrB k m : ℝ)) := by
    have hnat : hrQ k m ≤ 8 * 2 ^ c * hrR k m := (hrQ_lt_eight_mul (k := k) (by omega)).le
    rw [hrR] at hnat
    cast_linarith [hnat]
  have hlog_nonneg : 0 ≤ Real.logb 2 (m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
      (Real.log_pos (by norm_num)).le
  rw [show (hrN k m : ℝ) = (k : ℝ) * (m : ℝ) * (hrBits k m : ℝ) * (hrQ k m : ℝ) by
    rw [hrN, hrCol]; push_cast; rfl]
  calc (k : ℝ) * (m : ℝ) * (hrBits k m : ℝ) * (hrQ k m : ℝ)
      ≤ (k : ℝ) * (m : ℝ) * ((1 + α) * Real.logb 2 (m : ℝ)) *
          (192 * (2 : ℝ) ^ c * (m : ℝ) * ((1 + α) * Real.logb 2 (m : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb_le (by positivity))
          (hQ_lt.trans (mul_le_mul_of_nonneg_left hMB_le (by positivity)))
          (by positivity) (by positivity)
    _ = 192 * (k : ℝ) * (2 : ℝ) ^ c * (1 + α) ^ 2 * (m : ℝ) ^ 2 * (Real.logb 2 (m : ℝ)) ^ 2 := by
        ring

/-- For fixed `k ≥ 2`, `hrEll k N` eventually exceeds any threshold `M₀`. -/
theorem eventually_hrEll_ge {k : ℕ} (hk : 2 ≤ k) (M₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, M₀ ≤ hrEll k N :=
  ⟨hrN k (max M₀ (max 10 k)), fun _ hN =>
    (le_max_left _ _).trans (hrEll_ge_of_hrN_le hk (le_max_right _ _) hN)⟩

private theorem eventually_sqrt_div_logb2_ge (B : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, B ≤ Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ) := by
  have hM : (0 : ℝ) < max B 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <| tendsto_natCast_atTop_atTop.eventually <|
    Real.eventually_logb_le_mul_rpow one_lt_two one_half_pos (inv_pos.mpr hM)
  refine ⟨max 2 N₀, fun N hN => ?_⟩
  have hlog : 0 < Real.logb 2 (N : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (show 1 < N by omega))
  have h := hN₀ N (le_of_max_le_right hN)
  rw [← Real.sqrt_eq_rpow, inv_mul_eq_div, le_div_iff₀' hM] at h
  exact (le_max_left B 1).trans ((le_div_iff₀ hlog).mpr h)

private theorem sqrt_hrK_eq {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (48 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2)) =
      4 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4) := by
  have hnat : ((2 * (k * (k - 1) / 2) : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_one] at hnat
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [← Real.rpow_natCast, show ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 by
    linarith]
  real_log

/-- From the asymptotic upper bound on `hrN k (ℓ + 1)`, derive the linear lower bound
`(C_k / (1 + α)) · (√N / log_2 N) ≤ 2 ℓ + 2`. -/
private theorem harnikRaz_two_ell_lower_bound {k N : ℕ} (hk : 2 ≤ k) (hN2 : 2 ≤ N)
    (hN_base : hrN k (max 10 k) ≤ N) {α : ℝ} (hα : 0 < α)
    (hN_succ_ub : (hrN k (hrEll k N + 1) : ℝ) ≤
      192 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (1 + α) ^ 2 *
        ((hrEll k N + 1 : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((hrEll k N + 1 : ℕ) : ℝ)) ^ 2) :
    let C_k : ℝ := 1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4))
    (C_k / (1 + α)) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤ 2 * (hrEll k N : ℝ) + 2 := by
  intro C_k
  set ℓ := hrEll k N
  obtain ⟨hℓ_ge, hN_ℓ_le, hN_lt_succ⟩ := hrEll_spec hk hN_base
  have hsq_le_N : ((ℓ + 1 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast (hrN_ge_sq_succ hk (by omega)).trans hN_ℓ_le
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_cmp : 2 * Real.logb 2 ((ℓ + 1 : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    real_log [Real.logb, hsq_le_N]
  have hlog_ell_nonneg : 0 ≤ Real.logb 2 ((ℓ + 1 : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ + 1))) hlog2.le
  have hlog_sq :
      (Real.logb 2 ((ℓ + 1 : ℕ) : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 := by
    have hsq := mul_self_le_mul_self (by linarith only [hlog_ell_nonneg]) hlog_cmp
    nlinarith only [hsq]
  set K := 48 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2)
  have hK_pos : 0 < K := by positivity
  have hN_ub : (N : ℝ) ≤ K * (1 + α) ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ 2 :=
    calc (N : ℝ)
        ≤ 192 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (1 + α) ^ 2 *
            ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((ℓ + 1 : ℕ) : ℝ)) ^ 2 :=
          le_trans (by exact_mod_cast hN_lt_succ.le) hN_succ_ub
      _ ≤ 192 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (1 + α) ^ 2 *
            ((ℓ + 1 : ℕ) : ℝ) ^ 2 * ((1 / 4 : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = K * (1 + α) ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ 2 := by
          dsimp only [K]; ring
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) hlog2
  have hN_pos : (0 : ℝ) < N := by positivity
  have hsqrtN :
      Real.sqrt (N : ℝ) ≤ Real.sqrt K * (1 + α) * ((ℓ + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) := by
    real_log [hN_ub]
  have h2_div_sqrtK : 2 / Real.sqrt K = C_k := by
    rw [sqrt_hrK_eq hk]
    dsimp only [C_k]
    field_simp [show (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) ≠ 0 by
      positivity]
    ring
  have h2 : (C_k / (1 + α)) * (Real.sqrt K * (1 + α)) = 2 := by
    rw [← h2_div_sqrtK]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hK_pos), show 1 + α ≠ 0 by positivity]
  calc (C_k / (1 + α)) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ))
      ≤ (C_k / (1 + α)) * (Real.sqrt K * (1 + α) * ((ℓ + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hlogN_pos).mpr hsqrtN) (by positivity)
    _ = ((C_k / (1 + α)) * (Real.sqrt K * (1 + α))) * ((ℓ + 1 : ℕ) : ℝ) := by ring
    _ = 2 * (ℓ : ℝ) + 2 := by rw [h2]; push_cast; ring

/-- Base-2 asymptotic lower bound on `log_2 (δ · 4^{hrEll k N})` for fixed `k ≥ 2`, `δ > 0`,
and `ε > 0` [HarnikRaz2000], [CavalarKumarRossman2022]. -/
theorem harnikRaz_asymptotic_logb2_lb {k : ℕ} (hk : 2 ≤ k) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
          (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
        Real.logb 2 (δ * (4 : ℝ) ^ (hrEll k N)) := by
  let C_k : ℝ := 1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4))
  have hCk_pos : 0 < C_k := by positivity
  let α : ℝ := ε / (2 * C_k)
  have hα_pos : 0 < α := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_hrN_upper hk hα_pos
  obtain ⟨N₁, hN₁⟩ := eventually_hrEll_ge hk M₀
  let B : ℝ := (2 + |Real.logb 2 δ|) / (ε / 2)
  obtain ⟨N₂, hN₂⟩ := eventually_sqrt_div_logb2_ge B
  rw [Filter.eventually_atTop]
  refine ⟨max (max 2 (hrN k (max 10 k))) (max N₁ N₂), fun N hN => ?_⟩
  set ℓ := hrEll k N
  have h2ℓ_lb := harnikRaz_two_ell_lower_bound hk (by omega) (by omega) hα_pos
    (hM₀ (ℓ + 1) ((hN₁ N (by omega)).trans (Nat.le_succ ℓ)))
  have hgap_α : C_k - ε / 2 ≤ C_k / (1 + α) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + α)]
    have hCα : C_k * α = ε / 2 := by dsimp only [α]; field_simp [hCk_pos.ne']
    nlinarith only [hCα, hε, hα_pos]
  have htail : 2 + |Real.logb 2 δ| ≤ (ε / 2) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (hN₂ N (by omega)) (by linarith only [hε] : 0 ≤ ε / 2)
    have h2 : (ε / 2) * B = 2 + |Real.logb 2 δ| := by
      dsimp only [B]; field_simp [show ε / 2 ≠ 0 by linarith only [hε]]
    linarith only [h1, h2]
  have hlogb_val : Real.logb 2 (δ * (4 : ℝ) ^ ℓ) = Real.logb 2 δ + 2 * (ℓ : ℝ) := by
    real_log [Real.logb]
  have habs_δ : -Real.logb 2 δ ≤ |Real.logb 2 δ| := neg_le_abs _
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) (Real.log_pos (by norm_num))
  have hstep1 := mul_le_mul_of_nonneg_right hgap_α
    (by positivity : 0 ≤ Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ))
  rw [hlogb_val]
  linarith only [hstep1, h2ℓ_lb, htail, habs_δ]

private theorem harnikRaz_asymptotic_kary_pair {k : ℕ} (hk : 2 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
          (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
        Real.logb 2 (δ * (4 : ℝ) ^ (hrEll k N)) ∧
      ((Real.log 2) ^ 2 /
            (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
          (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤
        Real.log (δ * (4 : ℝ) ^ (hrEll k N)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [harnikRaz_asymptotic_logb2_lb hk hδ hε,
    harnikRaz_asymptotic_logb2_lb hk hδ (div_pos hε (pow_pos hlog2 2))] with N hN1 hN2
  refine ⟨hN1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hN2 hlog2.le
  rw [show Real.log 2 * Real.logb 2 (δ * (4 : ℝ) ^ hrEll k N) =
      Real.log (δ * (4 : ℝ) ^ hrEll k N) by rw [Real.logb, mul_div_cancel₀ _ hlog2.ne'],
    show Real.log 2 *
        ((1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) -
          ε / Real.log 2 ^ 2) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ))) =
      ((Real.log 2) ^ 2 /
            (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
        (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) by
      rw [Real.logb]; field_simp [hlog2.ne']] at hmul
  exact hmul

/-- **Explicit Asymptotic Fan-In-`k` and Fan-In-`2` Lower Bounds**
[HarnikRaz2000], [CavalarKumarRossman2022].
For every fixed `k ≥ 2`, fixed `δ > 0`, and `ε > 0`, eventually as `N → ∞`:
`log_2(δ · 4^{ℓ_k(N)}) ≥ (1 / (2 √(3k) · 2^{k(k-1)/4}) - ε) · √N / log_2 N` and
`ln(δ · 4^{ℓ_k(N)}) ≥ ((ln 2)^2 / (2 √(3k) · 2^{k(k-1)/4}) - ε) · √N / ln N`;
at `k = 2` the constants simplify to `1 / (4√3)` (base 2), `(ln 2)^2 / (4√3)` (base `e`),
and `1 / (8√3)` for exponentially weak advantage `δ = 2^{-ℓ_2(N)}`. -/
theorem harnikRaz_asymptotic_kary_lb :
    (∀ (k : ℕ), 2 ≤ k → ∀ (δ ε : ℝ), 0 < δ → 0 < ε →
      ∀ᶠ N : ℕ in Filter.atTop,
        (1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
            (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
          Real.logb 2 (δ * (4 : ℝ) ^ (hrEll k N)) ∧
        ((Real.log 2) ^ 2 /
              (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
            (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤
          Real.log (δ * (4 : ℝ) ^ (hrEll k N))) ∧
    (∀ (δ ε : ℝ), 0 < δ → 0 < ε →
      ∀ᶠ N : ℕ in Filter.atTop,
        (1 / (4 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
          Real.logb 2 (δ * (4 : ℝ) ^ (hrEll 2 N)) ∧
        ((Real.log 2) ^ 2 / (4 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤
          Real.log (δ * (4 : ℝ) ^ (hrEll 2 N)) ∧
        (1 / (8 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
          Real.logb 2 ((2 : ℝ) ^ (hrEll 2 N))) := by
  refine ⟨fun _ hk _ _ hδ hε => harnikRaz_asymptotic_kary_pair hk hδ hε, fun δ ε hδ hε => ?_⟩
  have hconst2 :
      2 * Real.sqrt (3 * ((2 : ℕ) : ℝ)) * (2 : ℝ) ^ ((((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) / 4) =
        4 * Real.sqrt 3 := by real_log
  have h2a := harnikRaz_asymptotic_kary_pair (k := 2) le_rfl hδ hε
  have h2b := harnikRaz_asymptotic_kary_pair (k := 2) le_rfl (δ := 1) (ε := 2 * ε)
    (by norm_num) (by linarith)
  filter_upwards [h2a, h2b] with N hNa hNb
  rw [hconst2] at hNa hNb
  refine ⟨hNa.left, hNa.right, ?_⟩
  have hlog_half : Real.logb 2 ((2 : ℝ) ^ hrEll 2 N) =
      (1 / 2 : ℝ) * Real.logb 2 (1 * (4 : ℝ) ^ hrEll 2 N) := by real_log [Real.logb]
  rw [hlog_half]
  have hmul := mul_le_mul_of_nonneg_left hNb.left (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs :
      (1 / 2 : ℝ) * ((1 / (4 * Real.sqrt 3) - 2 * ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ))) =
      (1 / (8 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) := by ring
  rwa [hlhs] at hmul

end Cslib.Circuits.Monotone.RealWPluck
