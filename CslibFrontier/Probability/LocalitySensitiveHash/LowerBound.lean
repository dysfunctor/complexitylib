/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.LocalitySensitiveHash
public import CslibFrontier.Probability.LocalitySensitiveHash.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.LocalitySensitiveHash.NoiseStability
import CslibFrontier.Tactic.RealLog
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal locality-sensitive hashing lower bounds (O'Donnell–Wu–Zhou & Motwani–Naor–Panigrahy)

This module proves the **O'Donnell–Wu–Zhou** optimal lower bounds on the LSH exponent
`ρ = log (1 / p₁) / log (1 / p₂)` [ODonnellWuZhou2014] and the **hypercontractive `ρ₂ = 0`** lower
bounds [MotwaniNaorPanigrahy2007] [ODonnellWuZhou2014] directly on the canonical
`Cslib.Probability.IsLocalitySensitive` interface (`CslibFrontier.Probability.LocalitySensitiveHash`
and `CslibFrontier.Probability.LocalitySensitiveHash.Measure`):

1. **Finite-dimension collision-probability bounds (`isLocalitySensitive_hamming_rpow_le`,
   `isLocalitySensitive_hamming_zero_rpow_le`):**
   Combining the multi-bucket noise-stability log-convexity (`avgCorrelatedCollisionProb_le_rpow`)
   and hypercontractive `ρ₂ = 0` bound (`avgCorrelatedCollisionProb_le_zero_rpow`) with binomial
   Hoeffding concentration (`Cslib.sum_filter_le_sub_choose_mul_pow_le`,
   `Cslib.sum_filter_le_mul_sub_choose_mul_pow_le`) yields explicit finite-`d` bounds for every
   `(r₁, r₂, p₁, p₂)`-locality-sensitive hash family on `ι → Bool` over a nonempty finite index
   type `ι` (with arbitrary seed `PMF κ` and codomain `Y`).
2. **O'Donnell–Wu–Zhou Hamming / `ℓ₁` lower bound (`lshExponent_hamming_ge`,
   `lshExponent_hamming_ge_inv_sub`):**
   Internally applying `k`-fold `AND`-amplification (`IsLocalitySensitive.and`) eliminates any
   upper-bound assumption on `p₂`: in the small-radius regime `r₁ = α * d`
   (`α = min (1 / (8 * c)) (η / (64 * c ^ 2))`), for every `0 < p₁` and `p₂ < 1` not exponentially
   tiny (`exp (-2 * d * δ²) ≤ p₂ * exp (-(4 log 2 / η))` with `δ = α * min (1 / 4) (η / 8)`),
   every `(r₁, c * r₁, p₁, p₂)`-LSH on `Fin d → Bool` satisfies
   `1 / c - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂)` for arbitrarily small `η > 0`
   [ODonnellWuZhou2014], matching the `ρ = 1 / c` bit-sampling upper bound
   (`isLocalitySensitive_bitSampling`) [IndykMotwani1998].
3. **O'Donnell–Wu–Zhou Euclidean `ℓ₂` lower bound (`lshExponent_euclidean_ge_inv_sq_sub`,
   `lshExponent_euclidean_measure_ge_inv_sq_sub`):**
   Embedding `Fin d → Bool` into `EuclideanSpace ℝ (Fin d)` via a rescaled hypercube
   `(R / R₀) • boolToEuclidean d` (where `dist (s • u) (s • v) = s * √(hammingDist x y)`)
   transfers the Hamming bound at factor `c ^ 2` to arbitrary positive radius `0 < R`. For
   `0 < p₁` and `p₂ < 1` not exponentially small in `d` (the condition of item 2 with `c ^ 2` in
   place of `c`), it yields `1 / c ^ 2 - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂)` for every
   `(R, c * R, p₁, p₂)`-LSH on `EuclideanSpace ℝ (Fin d)` — both for discrete seed laws
   `seed : PMF κ` (`collisionProb`) and for general probability-measure seed laws
   `seed : Measure κ` (`measureCollisionProb`, including Gaussian `p`-stable LSH `p2StableHash` and
   `simHash`) [ODonnellWuZhou2014], matching Andoni–Indyk's `1 / c²` [AndoniIndyk2008].
4. **Hypercontractive `ρ₂ = 0` bounds (`lshExponent_hamming_ge_hypercontractive`,
   `lshExponent_euclidean_ge_hypercontractive`,
   `lshExponent_euclidean_measure_ge_hypercontractive`):**
   Evaluating at the macroscopic far radius `c * r = (1 / 2 - δ) * d` (`ρ₂ = 0`, exact ratio `c`,
   with the larger concentration shift `δ = min (1 / (8 * c)) (η / 16)`, where `c ^ 2` replaces `c`
   in the Euclidean case) yields, again for `0 < p₁` and `p₂ < 1` not exponentially small in `d`
   (`exp (-2 * d * δ²) ≤ p₂ * exp (-(4 log 2 / η))`),
   `1 / (2 * c - 1) - η ≤ log (1 / p₁) / log (1 / p₂)` for Hamming distance and
   `1 / (2 * c ^ 2 - 1) - η ≤ log (1 / p₁) / log (1 / p₂)` for Euclidean `ℓ₂` at arbitrary `0 < R`
   (for both `PMF` and `Measure` seeds) [ODonnellWuZhou2014] [MotwaniNaorPanigrahy2007].

## Main results

* `Cslib.Probability.isLocalitySensitive_hamming_rpow_le`: exact finite-`d` log-convexity bound
  on `(r₁, r₂, p₁, p₂)`-LSH collision probabilities over `ι → Bool` [ODonnellWuZhou2014].
* `Cslib.Probability.isLocalitySensitive_hamming_zero_rpow_le`: exact finite-`d` hypercontractive
  bound at `ρ₂ = 0` [MotwaniNaorPanigrahy2007] [ODonnellWuZhou2014].
* `Cslib.Probability.lshExponent_hamming_ge`: explicit LSH exponent lower bound
  `log ρ₁ / log ρ₂ - 2 log 2 / log (1 / p₂) ≤ log (1 / p₁) / log (1 / p₂)` for general
  `(r₁, r₂, ρ₁, ρ₂)` [ODonnellWuZhou2014].
* `Cslib.Probability.lshExponent_hamming_ge_inv_sub`: O'Donnell–Wu–Zhou optimal `ρ ≥ 1 / c - η`
  lower bound for Hamming / `ℓ₁` LSH, for `p₂` not exponentially small in `d` [ODonnellWuZhou2014].
* `Cslib.Probability.lshExponent_euclidean_ge_inv_sq_sub`,
  `Cslib.Probability.lshExponent_euclidean_measure_ge_inv_sq_sub`: O'Donnell–Wu–Zhou optimal
  `ρ ≥ 1 / c² - η` lower bounds for Euclidean `ℓ₂` LSH at arbitrary radius `0 < R` (over `PMF`
  and `Measure` seed laws respectively), for `p₂` not exponentially small in `d`
  [ODonnellWuZhou2014].
* `Cslib.Probability.lshExponent_hamming_ge_hypercontractive`,
  `Cslib.Probability.lshExponent_euclidean_ge_hypercontractive`,
  `Cslib.Probability.lshExponent_euclidean_measure_ge_hypercontractive`: hypercontractive
  `1 / (2 c - 1) - η` and `1 / (2 c² - 1) - η` LSH lower bounds at exact ratio `c`, macroscopic
  far radius `r₂ = (1 / 2 - δ) * d`, and arbitrary Euclidean `0 < R`, for `p₂` not exponentially
  small in `d` [ODonnellWuZhou2014] [MotwaniNaorPanigrahy2007].

## References

* [R. O'Donnell, Y. Wu, and Y. Zhou, *Optimal Lower Bounds for Locality-Sensitive Hashing (Except
  When q is Tiny)*][ODonnellWuZhou2014]
* [R. Motwani, A. Naor, and R. Panigrahy, *Lower Bounds on Locality Sensitive
  Hashing*][MotwaniNaorPanigrahy2007]
* [P. Indyk and R. Motwani, *Approximate nearest neighbors: towards removing the curse of
  dimensionality*][IndykMotwani1998]
* [A. Andoni and P. Indyk, *Near-optimal hashing algorithms for approximate nearest neighbor in
  high dimensions*][AndoniIndyk2008]
-/

public section

namespace Cslib.Probability

open Finset Real Cslib.BitString
open scoped BigOperators

/-! ### Section 1: Binomial Hoeffding tails for `bernoulliAverage` -/

/-- For `0 < ρ₂ < 1` and `ρ₂ ≤ ρ₁ ≤ 1`, the ratio `log ρ₁ / log ρ₂` lies in `[0, 1]`. -/
private theorem log_div_log_mem_Icc {ρ₁ ρ₂ : ℝ} (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1)
    (hρ₁₂ : ρ₂ ≤ ρ₁) (hρ₁_le : ρ₁ ≤ 1) :
    0 ≤ Real.log ρ₁ / Real.log ρ₂ ∧ Real.log ρ₁ / Real.log ρ₂ ≤ 1 :=
  ⟨div_nonneg_of_nonpos (Real.log_nonpos (hρ₂_pos.trans_le hρ₁₂).le hρ₁_le)
      (Real.log_neg hρ₂_pos hρ₂_lt).le,
    (div_le_one_of_neg (Real.log_neg hρ₂_pos hρ₂_lt)).mpr (Real.log_le_log hρ₂_pos hρ₁₂)⟩

/-- For `0 ≤ ρ`, `avgCorrelatedCollisionProb seed hash ρ` is nonnegative. -/
private theorem avgCorrelatedCollisionProb_nonneg {κ ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (seed : PMF κ) (hash : κ → (ι → Bool) → Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ avgCorrelatedCollisionProb seed hash ρ := by
  classical
  rw [avgCorrelatedCollisionProb_eq_tsum]
  exact tsum_nonneg fun k =>
    mul_nonneg ENNReal.toReal_nonneg (correlatedCollisionProb_nonneg hρ _)

/-- Indicator probability of any predicate `P : ℕ → Prop` on `BitString.weight` under
`bernoulliAverage p`, written as a filtered binomial sum. -/
private theorem bernoulliAverage_weight_pred_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    bernoulliAverage p (fun z : ι → Bool => if P (BitString.weight z) then (1 : ℝ) else 0) =
      ∑ k ∈ (range (Fintype.card ι + 1)).filter P,
        ((Fintype.card ι).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card ι - k) := by
  rw [bernoulliAverage_comp_weight p fun k => if P k then (1 : ℝ) else 0, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

/-- Monotonicity of filtered binomial tail sums for `bernoulliAverage` over `BitString.weight`. -/
private theorem bernoulliAverage_weight_pred_le_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k, P k → Q k) :
    bernoulliAverage p (fun z : ι → Bool => if P (BitString.weight z) then (1 : ℝ) else 0) ≤
      ∑ k ∈ (range (Fintype.card ι + 1)).filter Q,
        ((Fintype.card ι).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card ι - k) := by
  rw [bernoulliAverage_weight_pred_eq_sum_filter]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by positivity
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hPQ k hk.2⟩

/-- Upper-tail Hoeffding bound for the Hamming weight under `bernoulliAverage p`: for
`p ∈ [0, 1]` and `t ≥ 0`, the probability that `weight z > p * |ι| + t` is at most
`exp (-2 * t ^ 2 / |ι|)`. -/
private theorem bernoulliAverage_weight_gt_le_exp {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    bernoulliAverage p (fun z : ι → Bool =>
        if (Fintype.card ι : ℝ) * p + t < (BitString.weight z : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-2 * t ^ 2 / Fintype.card ι) :=
  (bernoulliAverage_weight_pred_le_sum_filter (ι := ι) hp0 hp1
      (P := fun k : ℕ => (Fintype.card ι : ℝ) * p + t < (k : ℝ))
      (Q := fun k : ℕ => t ≤ (k : ℝ) - (Fintype.card ι : ℝ) * p)
      fun _ hk => by linarith).trans
    (Cslib.sum_filter_le_sub_choose_mul_pow_le (Fintype.card ι) Fintype.card_pos hp0 hp1 ht)

/-- Lower-tail Hoeffding bound for the Hamming weight under `bernoulliAverage p`: for
`p ∈ [0, 1]` and `t ≥ 0`, the probability that `weight z < p * |ι| - t` is at most
`exp (-2 * t ^ 2 / |ι|)`. -/
private theorem bernoulliAverage_weight_lt_le_exp {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    bernoulliAverage p (fun z : ι → Bool =>
        if (BitString.weight z : ℝ) < (Fintype.card ι : ℝ) * p - t then (1 : ℝ) else 0) ≤
      Real.exp (-2 * t ^ 2 / Fintype.card ι) :=
  (bernoulliAverage_weight_pred_le_sum_filter (ι := ι) hp0 hp1
      (P := fun k : ℕ => (k : ℝ) < (Fintype.card ι : ℝ) * p - t)
      (Q := fun k : ℕ => t ≤ (Fintype.card ι : ℝ) * p - (k : ℝ))
      fun _ hk => by linarith).trans
    (Cslib.sum_filter_le_mul_sub_choose_mul_pow_le (Fintype.card ι) Fintype.card_pos hp0 hp1 ht)

/-! ### Section 2: Linking `IsLocalitySensitive` to `avgCorrelatedCollisionProb` -/

/-- Lower bound on `avgCorrelatedCollisionProb seed hash ρ₁` from the near-pair guarantee of
`IsLocalitySensitive` and Hoeffding's upper tail. -/
private theorem le_avgCorrelatedCollisionProb_of_isLocalitySensitive
    {κ ι Y : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {seed : PMF κ} {hash : κ → (ι → Bool) → Y} {r₁ r₂ p₁ p₂ ρ₁ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ r₁) (fun x y => r₂ ≤ (hammingDist x y : ℝ)) p₁ p₂)
    (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ ≤ 1)
    (hr₁ : (Fintype.card ι : ℝ) * ((1 - ρ₁) / 2) ≤ r₁) :
    p₁ * (1 - Real.exp (-2 * (r₁ - (Fintype.card ι : ℝ) * ((1 - ρ₁) / 2)) ^ 2 /
      Fintype.card ι)) ≤ avgCorrelatedCollisionProb seed hash ρ₁ := by
  set q₁ : ℝ := (1 - ρ₁) / 2 with hq₁_def
  set t₁ : ℝ := r₁ - (Fintype.card ι : ℝ) * q₁ with ht₁_def
  rcases le_or_gt p₁ 0 with hp₁_le | hp₁_pos
  · have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hexp : Real.exp (-2 * t₁ ^ 2 / Fintype.card ι) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hcard.le)
    exact (mul_nonpos_of_nonpos_of_nonneg hp₁_le (sub_nonneg.mpr hexp)).trans
      (avgCorrelatedCollisionProb_nonneg seed hash hρ₁0)
  have hq₁0 : 0 ≤ q₁ := by linarith
  have hq₁1 : q₁ ≤ 1 := by linarith
  have ht₁ : 0 ≤ t₁ := sub_nonneg.mpr hr₁
  have hrow (x : ι → Bool) :
      p₁ * (1 - Real.exp (-2 * t₁ ^ 2 / Fintype.card ι)) ≤
        bernoulliAverage q₁ fun z => collisionProb seed hash x (x + z) := by
    have hpt (z : ι → Bool) :
        p₁ * (1 - if (Fintype.card ι : ℝ) * q₁ + t₁ < (BitString.weight z : ℝ) then (1 : ℝ)
          else 0) ≤ collisionProb seed hash x (x + z) := by
      by_cases hgt : (Fintype.card ι : ℝ) * q₁ + t₁ < (BitString.weight z : ℝ)
      · simp [hgt, collisionProb_nonneg]
      · simp only [hgt, ↓reduceIte, sub_zero, mul_one]
        refine hLSH.le_of_near x (x + z) ?_
        rw [BitString.hammingDist_eq_weight_add, BitString.add_cancel_left]
        linarith
    have hmono := bernoulliAverage_mono hq₁0 hq₁1 hpt
    rw [bernoulliAverage_const_mul, bernoulliAverage_sub, bernoulliAverage_const] at hmono
    have htail := bernoulliAverage_weight_gt_le_exp (ι := ι) hq₁0 hq₁1 ht₁
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left htail 1) hp₁_pos.le).trans hmono
  calc p₁ * (1 - Real.exp (-2 * t₁ ^ 2 / Fintype.card ι))
      = 𝔼 _x : ι → Bool, p₁ * (1 - Real.exp (-2 * t₁ ^ 2 / Fintype.card ι)) :=
        (Fintype.expect_const _).symm
    _ ≤ avgCorrelatedCollisionProb seed hash ρ₁ := Finset.expect_le_expect fun x _ => hrow x

/-- Upper bound on `avgCorrelatedCollisionProb seed hash ρ₂` from the far-pair guarantee of
`IsLocalitySensitive` and Hoeffding's lower tail. -/
private theorem avgCorrelatedCollisionProb_le_of_isLocalitySensitive
    {κ ι Y : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {seed : PMF κ} {hash : κ → (ι → Bool) → Y} {r₁ r₂ p₁ p₂ ρ₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ r₁) (fun x y => r₂ ≤ (hammingDist x y : ℝ)) p₁ p₂)
    (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ ≤ 1)
    (hr₂ : r₂ ≤ (Fintype.card ι : ℝ) * ((1 - ρ₂) / 2)) :
    avgCorrelatedCollisionProb seed hash ρ₂ ≤
      p₂ + Real.exp (-2 * ((Fintype.card ι : ℝ) * ((1 - ρ₂) / 2) - r₂) ^ 2 /
        Fintype.card ι) := by
  have hp₂ : 0 ≤ p₂ := by
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hhd : hammingDist (fun _ : ι => false) (fun _ : ι => true) = Fintype.card ι := by
      simp [hammingDist]
    have hfar : r₂ ≤ (hammingDist (fun _ : ι => false) (fun _ : ι => true) : ℝ) := by
      rw [hhd]
      exact hr₂.trans (mul_le_of_le_one_right hcard.le (by linarith))
    exact (collisionProb_nonneg seed hash _ _).trans (hLSH.le_of_far _ _ hfar)
  set q₂ : ℝ := (1 - ρ₂) / 2 with hq₂_def
  set t₂ : ℝ := (Fintype.card ι : ℝ) * q₂ - r₂ with ht₂_def
  have hq₂0 : 0 ≤ q₂ := by linarith
  have hq₂1 : q₂ ≤ 1 := by linarith
  have ht₂ : 0 ≤ t₂ := sub_nonneg.mpr hr₂
  have hrow (x : ι → Bool) :
      bernoulliAverage q₂ (fun z => collisionProb seed hash x (x + z)) ≤
        p₂ + Real.exp (-2 * t₂ ^ 2 / Fintype.card ι) := by
    have hpt (z : ι → Bool) :
        collisionProb seed hash x (x + z) ≤
          p₂ + if (BitString.weight z : ℝ) < (Fintype.card ι : ℝ) * q₂ - t₂ then (1 : ℝ)
            else 0 := by
      by_cases hlt : (BitString.weight z : ℝ) < (Fintype.card ι : ℝ) * q₂ - t₂
      · simp only [hlt, ↓reduceIte]
        linarith [collisionProb_le_one seed hash x (x + z)]
      · simp only [hlt, ↓reduceIte, add_zero]
        refine hLSH.le_of_far x (x + z) ?_
        rw [BitString.hammingDist_eq_weight_add, BitString.add_cancel_left]
        linarith
    have hmono := bernoulliAverage_mono hq₂0 hq₂1 hpt
    rw [bernoulliAverage_add, bernoulliAverage_const] at hmono
    have htail := bernoulliAverage_weight_lt_le_exp (ι := ι) hq₂0 hq₂1 ht₂
    exact hmono.trans (add_le_add le_rfl htail)
  calc avgCorrelatedCollisionProb seed hash ρ₂
      ≤ 𝔼 _x : ι → Bool, (p₂ + Real.exp (-2 * t₂ ^ 2 / Fintype.card ι)) :=
        Finset.expect_le_expect fun x _ => hrow x
    _ = p₂ + Real.exp (-2 * t₂ ^ 2 / Fintype.card ι) := Fintype.expect_const _

/-! ### Section 3: Exact finite-`d` collision-probability lower bounds -/

/-- **O'Donnell–Wu–Zhou finite-dimension LSH collision-probability inequality**
[ODonnellWuZhou2014]: for any nonempty finite index type `ι`, any `(r₁, r₂, p₁, p₂)`-LSH family on
`ι → Bool`, and any `0 < ρ₂ < 1` and `ρ₂ ≤ ρ₁ ≤ 1` with `|ι| (1 - ρ₁) / 2 ≤ r₁` and
`r₂ ≤ |ι| (1 - ρ₂) / 2`,
`p₁ (1 - exp (-2 t₁² / |ι|)) ≤ (p₂ + exp (-2 t₂² / |ι|)) ^ (log ρ₁ / log ρ₂)`. -/
theorem isLocalitySensitive_hamming_rpow_le
    {κ ι Y : Type*} [Fintype ι] [Nonempty ι]
    {seed : PMF κ} {hash : κ → (ι → Bool) → Y} {r₁ r₂ p₁ p₂ ρ₁ ρ₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ r₁) (fun x y => r₂ ≤ (hammingDist x y : ℝ)) p₁ p₂)
    (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1) (hρ₁₂ : ρ₂ ≤ ρ₁) (hρ₁_le : ρ₁ ≤ 1)
    (hr₁ : (Fintype.card ι : ℝ) * ((1 - ρ₁) / 2) ≤ r₁)
    (hr₂ : r₂ ≤ (Fintype.card ι : ℝ) * ((1 - ρ₂) / 2)) :
    p₁ * (1 - Real.exp (-2 * (r₁ - (Fintype.card ι : ℝ) * ((1 - ρ₁) / 2)) ^ 2 /
        Fintype.card ι)) ≤
      (p₂ + Real.exp (-2 * ((Fintype.card ι : ℝ) * ((1 - ρ₂) / 2) - r₂) ^ 2 /
        Fintype.card ι)) ^ (Real.log ρ₁ / Real.log ρ₂) := by
  classical
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hρ₂_pos hρ₁₂
  have hθ0 : 0 ≤ Real.log ρ₁ / Real.log ρ₂ :=
    (log_div_log_mem_Icc hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le).1
  have hlb := le_avgCorrelatedCollisionProb_of_isLocalitySensitive hLSH hρ₁_pos.le hρ₁_le hr₁
  have hub := avgCorrelatedCollisionProb_le_of_isLocalitySensitive hLSH hρ₂_pos.le hρ₂_lt.le hr₂
  have hlc := avgCorrelatedCollisionProb_le_rpow seed hash hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le
  have hnn := avgCorrelatedCollisionProb_nonneg seed hash hρ₂_pos.le
  exact hlb.trans (hlc.trans (Real.rpow_le_rpow hnn hub hθ0))

/-- **Hypercontractive finite-dimension LSH collision-probability bound at `ρ₂ = 0`**
[MotwaniNaorPanigrahy2007] [ODonnellWuZhou2014]: for any nonempty finite index type `ι`, any
`(r₁, r₂, p₁, p₂)`-LSH on `ι → Bool`, `0 ≤ ρ₁ ≤ 1`, `|ι| (1 - ρ₁) / 2 ≤ r₁`, and `r₂ ≤ |ι| / 2`,
`p₁ (1 - exp (-2 t₁² / |ι|)) ≤ (p₂ + exp (-2 (|ι| / 2 - r₂)² / |ι|)) ^ ((1 - ρ₁) / (1 + ρ₁))`. -/
theorem isLocalitySensitive_hamming_zero_rpow_le
    {κ ι Y : Type*} [Fintype ι] [Nonempty ι]
    {seed : PMF κ} {hash : κ → (ι → Bool) → Y} {r₁ r₂ p₁ p₂ ρ₁ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ r₁) (fun x y => r₂ ≤ (hammingDist x y : ℝ)) p₁ p₂)
    (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ ≤ 1)
    (hr₁ : (Fintype.card ι : ℝ) * ((1 - ρ₁) / 2) ≤ r₁)
    (hr₂ : r₂ ≤ (Fintype.card ι : ℝ) / 2) :
    p₁ * (1 - Real.exp (-2 * (r₁ - (Fintype.card ι : ℝ) * ((1 - ρ₁) / 2)) ^ 2 /
        Fintype.card ι)) ≤
      (p₂ + Real.exp (-2 * ((Fintype.card ι : ℝ) / 2 - r₂) ^ 2 /
        Fintype.card ι)) ^ ((1 - ρ₁) / (1 + ρ₁)) := by
  classical
  have hθ0 : 0 ≤ (1 - ρ₁) / (1 + ρ₁) := div_nonneg (sub_nonneg.mpr hρ₁1) (by linarith)
  have hlb := le_avgCorrelatedCollisionProb_of_isLocalitySensitive hLSH hρ₁0 hρ₁1 hr₁
  have hub := avgCorrelatedCollisionProb_le_of_isLocalitySensitive hLSH le_rfl zero_le_one
    (by linarith)
  have hhc := avgCorrelatedCollisionProb_le_zero_rpow seed hash hρ₁0 hρ₁1
  have hnn := avgCorrelatedCollisionProb_nonneg seed hash le_rfl
  have hrew : (Fintype.card ι : ℝ) * ((1 - (0 : ℝ)) / 2) - r₂ = (Fintype.card ι : ℝ) / 2 - r₂ := by
    ring
  rw [hrew] at hub
  exact hlb.trans (hhc.trans (Real.rpow_le_rpow hnn hub hθ0))

/-! ### Section 4: Logarithmic LSH exponent lower bounds for Hamming (`ℓ₁`) -/

/-- Convert a power inequality `p₁ * (1 - e₁) ≤ (p₂ + e₂) ^ θ` (with `e₁ ≤ 1 / 2`, `0 ≤ e₂ ≤ p₂`)
into the LSH exponent lower bound `θ - 2 * log 2 / log (1 / p₂) ≤ log (1 / p₁) / log (1 / p₂)`. -/
private theorem lshExponent_ge_of_rpow_bound {p₁ p₂ e₁ e₂ θ : ℝ}
    (hp₁ : 0 < p₁) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (he₁ : e₁ ≤ 1 / 2) (he₂0 : 0 ≤ e₂) (he₂ : e₂ ≤ p₂)
    (hbound : p₁ * (1 - e₁) ≤ (p₂ + e₂) ^ θ) :
    θ - 2 * Real.log 2 / Real.log (1 / p₂) ≤ Real.log (1 / p₁) / Real.log (1 / p₂) := by
  have hhalf : p₁ / 2 ≤ (2 * p₂) ^ θ := by
    calc p₁ / 2 = p₁ * (1 - 1 / 2) := by ring
      _ ≤ p₁ * (1 - e₁) := mul_le_mul_of_nonneg_left (by linarith) hp₁.le
      _ ≤ (p₂ + e₂) ^ θ := hbound
      _ ≤ (2 * p₂) ^ θ := Real.rpow_le_rpow (by linarith) (by linarith) hθ0
  have hlog_inv₂_pos : 0 < Real.log (1 / p₂) := by
    rw [one_div, Real.log_inv, neg_pos]
    exact Real.log_neg hp₂0 hp₂1
  have hineq : θ * Real.log (1 / p₂) - 2 * Real.log 2 ≤ Real.log (1 / p₁) := by
    real_log [hhalf]
  rw [le_div_iff₀ hlog_inv₂_pos, sub_mul, div_mul_cancel₀ _ hlog_inv₂_pos.ne']
  exact hineq

/-- **Explicit finite-dimension LSH exponent lower bound** [ODonnellWuZhou2014]: for any nonempty
finite index type `ι`, under the Hoeffding tail thresholds `exp (-2 t₁² / |ι|) ≤ 1 / 2` and
`exp (-2 t₂² / |ι|) ≤ p₂`,
`log ρ₁ / log ρ₂ - 2 log 2 / log (1 / p₂) ≤ log (1 / p₁) / log (1 / p₂)`. -/
theorem lshExponent_hamming_ge
    {κ ι Y : Type*} [Fintype ι] [Nonempty ι]
    {seed : PMF κ} {hash : κ → (ι → Bool) → Y} {r₁ r₂ p₁ p₂ ρ₁ ρ₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ r₁) (fun x y => r₂ ≤ (hammingDist x y : ℝ)) p₁ p₂)
    (hp₁ : 0 < p₁) (hp₂1 : p₂ < 1)
    (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1) (hρ₁₂ : ρ₂ ≤ ρ₁) (hρ₁_le : ρ₁ ≤ 1)
    (hr₁ : (Fintype.card ι : ℝ) * ((1 - ρ₁) / 2) ≤ r₁)
    (hr₂ : r₂ ≤ (Fintype.card ι : ℝ) * ((1 - ρ₂) / 2))
    (he₁ : Real.exp (-2 * (r₁ - (Fintype.card ι : ℝ) * ((1 - ρ₁) / 2)) ^ 2 /
      Fintype.card ι) ≤ 1 / 2)
    (he₂ : Real.exp (-2 * ((Fintype.card ι : ℝ) * ((1 - ρ₂) / 2) - r₂) ^ 2 /
      Fintype.card ι) ≤ p₂) :
    Real.log ρ₁ / Real.log ρ₂ - 2 * Real.log 2 / Real.log (1 / p₂) ≤
      Real.log (1 / p₁) / Real.log (1 / p₂) := by
  have hp₂0 : 0 < p₂ := (Real.exp_pos _).trans_le he₂
  obtain ⟨hθ0, hθ1⟩ := log_div_log_mem_Icc hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le
  exact lshExponent_ge_of_rpow_bound hp₁ hp₂0 hp₂1 hθ0 hθ1 he₁ (Real.exp_pos _).le he₂
    (isLocalitySensitive_hamming_rpow_le hLSH hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le hr₁ hr₂)

/-- From `0 < p₂ ≤ exp (-4 * log 2 / η)` (`η > 0`), we obtain `2 * log 2 / log (1 / p₂) ≤ η / 2`. -/
private theorem two_mul_log_two_div_log_inv_le {p₂ η : ℝ} (hp₂0 : 0 < p₂) (hη : 0 < η)
    (hp₂_small : p₂ ≤ Real.exp (-(4 * Real.log 2 / η))) :
    2 * Real.log 2 / Real.log (1 / p₂) ≤ η / 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inv : 4 * Real.log 2 / η ≤ Real.log (1 / p₂) := by real_log [hp₂_small]
  have hlog_pos : 0 < Real.log (1 / p₂) := by
    have : 0 < 4 * Real.log 2 / η := by positivity
    linarith
  rw [div_le_iff₀ hlog_pos]
  have hmul := mul_le_mul_of_nonneg_left hlog_inv (by positivity : 0 ≤ η / 2)
  have hcancel : η / 2 * (4 * Real.log 2 / η) = 2 * Real.log 2 := by
    field_simp
    ring
  linarith

/-- Elementary lower bound on `Real.log (1 - u)` for `u ≤ 1 / 2`:
`-(u + 2 * u ^ 2) ≤ Real.log (1 - u)`. -/
private theorem neg_add_two_sq_le_log_one_sub {u : ℝ} (hu1 : u ≤ 1 / 2) :
    -(u + 2 * u ^ 2) ≤ Real.log (1 - u) := by
  have hpos : 0 < 1 - u := by linarith
  have hlog_inv : Real.log (1 / (1 - u)) ≤ u / (1 - u) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (1 - u))
    have hsub : 1 / (1 - u) - 1 = u / (1 - u) := by
      field_simp
      ring
    linarith
  have hdiv : u / (1 - u) ≤ u + 2 * u ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  rw [one_div, Real.log_inv] at hlog_inv
  linarith

/-- For `0 < u₁ ≤ u₂ ≤ 1 / 2`, `u₁ / (u₂ + 2 * u₂ ^ 2) ≤ log (1 - u₁) / log (1 - u₂)`. -/
private theorem div_add_two_sq_le_log_div_log {u₁ u₂ : ℝ}
    (hu₁0 : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ 1 / 2) :
    u₁ / (u₂ + 2 * u₂ ^ 2) ≤ Real.log (1 - u₁) / Real.log (1 - u₂) := by
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁0 hu₁₂
  have hlog1_le : Real.log (1 - u₁) ≤ -u₁ := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - u₁)
    linarith
  have hlog2_ge : -(u₂ + 2 * u₂ ^ 2) ≤ Real.log (1 - u₂) := neg_add_two_sq_le_log_one_sub hu₂
  have hlog2_neg : Real.log (1 - u₂) < 0 := Real.log_neg (by linarith) (by linarith)
  have hneg : Real.log (1 - u₁) / Real.log (1 - u₂) =
      (-Real.log (1 - u₁)) / (-Real.log (1 - u₂)) := (neg_div_neg_eq _ _).symm
  rw [hneg, div_le_div_iff₀ (by positivity) (by linarith)]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

/-- Basic range bounds for the O'Donnell–Wu–Zhou parameters `α, δ`. -/
private theorem owz_param_ranges {c η : ℝ} (hc : 1 < c) (hη : 0 < η) :
    let α := min (1 / (8 * c)) (η / (64 * c ^ 2))
    let δ := α * min (1 / 4) (η / 8)
    0 < 2 * (α - δ) ∧ 2 * (α - δ) ≤ 2 * (c * α + δ) ∧ 2 * (c * α + δ) ≤ 1 / 2 := by
  set α : ℝ := min (1 / (8 * c)) (η / (64 * c ^ 2))
  set lam : ℝ := min (1 / 4) (η / 8)
  set δ : ℝ := α * lam
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le1 : α ≤ 1 / (8 * c) := min_le_left _ _
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam_le1 : lam ≤ 1 / 4 := min_le_left _ _
  have hcα_le : c * α ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hα_le1 (by linarith : 0 ≤ c)
    have h2 : c * (1 / (8 * c)) = 1 / 8 := by field_simp
    linarith
  have hα_le8 : α ≤ 1 / 8 := by nlinarith
  have hδ_le : δ ≤ 1 / 32 :=
    (mul_le_mul hα_le8 hlam_le1 hlam_pos.le (by norm_num)).trans (by norm_num)
  have hδ_lt : δ < α := mul_lt_of_lt_one_right hα_pos (by linarith)
  exact ⟨by linarith, by nlinarith, by linarith⟩

/-- Pure scalar ratio bound for `lshExponent_hamming_ge_inv_sub`: for `c > 1`, `η > 0`,
`α = min (1 / (8 * c)) (η / (64 * c ^ 2))`, `lam = min (1 / 4) (η / 8)`, and `δ = α * lam`,
`1 / c - η / 2 ≤ log (1 - 2 * (α - δ)) / log (1 - 2 * (c * α + δ))`. -/
private theorem inv_sub_half_le_log_div_log {c η : ℝ} (hc : 1 < c) (hη : 0 < η) :
    let α := min (1 / (8 * c)) (η / (64 * c ^ 2))
    let δ := α * min (1 / 4) (η / 8)
    1 / c - η / 2 ≤ Real.log (1 - 2 * (α - δ)) / Real.log (1 - 2 * (c * α + δ)) := by
  set α : ℝ := min (1 / (8 * c)) (η / (64 * c ^ 2))
  set lam : ℝ := min (1 / 4) (η / 8)
  set δ : ℝ := α * lam
  obtain ⟨hu₁_pos, hu₁_le_u₂, hu₂_le⟩ := owz_param_ranges hc hη
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le2 : α ≤ η / (64 * c ^ 2) := min_le_right _ _
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam_le1 : lam ≤ 1 / 4 := min_le_left _ _
  have hlam_le2 : lam ≤ η / 8 := min_le_right _ _
  set u₁ : ℝ := 2 * (α - δ)
  set u₂ : ℝ := 2 * (c * α + δ)
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁_pos hu₁_le_u₂
  have hstep1 := div_add_two_sq_le_log_div_log hu₁_pos hu₁_le_u₂ hu₂_le
  have hquad : 4 * α * (c + lam) ^ 2 ≤ η / 4 := by
    have hsq : (c + lam) ^ 2 ≤ 4 * c ^ 2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * α)
    have h2 := mul_le_mul_of_nonneg_left hα_le2 (by positivity : 0 ≤ 16 * c ^ 2)
    have h3 : 16 * c ^ 2 * (η / (64 * c ^ 2)) = η / 4 := by
      field_simp
      ring
    linarith
  have hden_le : u₂ + 2 * u₂ ^ 2 ≤ 2 * α * (c + 3 * η / 8) := by
    have hid : u₂ + 2 * u₂ ^ 2 = 2 * α * (c + lam + 4 * α * (c + lam) ^ 2) := by
      simp only [u₂, δ]
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hstep2 : 1 / c - η / 2 ≤ u₁ / (u₂ + 2 * u₂ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    by_cases hneg : 1 / c - η / 2 ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans hu₁_pos.le
    · have hpos : 0 ≤ 1 / c - η / 2 := le_of_not_ge hneg
      have hmain : (1 / c - η / 2) * (c + 3 * η / 8) ≤ 1 - lam := by
        have h38 : 3 * η / (8 * c) ≤ 3 * η / 8 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        have hrew : (1 / c - η / 2) * (c + 3 * η / 8) =
            1 + 3 * η / (8 * c) - c * η / 2 - 3 * η ^ 2 / 16 := by
          field_simp
          ring
        have hcη : η / 2 ≤ c * η / 2 := by nlinarith
        nlinarith [sq_nonneg η]
      have hu₁_eq : u₁ = 2 * α * (1 - lam) := by
        simp only [u₁, δ]
        ring
      calc (1 / c - η / 2) * (u₂ + 2 * u₂ ^ 2)
          ≤ (1 / c - η / 2) * (2 * α * (c + 3 * η / 8)) := mul_le_mul_of_nonneg_left hden_le hpos
        _ = 2 * α * ((1 / c - η / 2) * (c + 3 * η / 8)) := by ring
        _ ≤ 2 * α * (1 - lam) := mul_le_mul_of_nonneg_left hmain (by positivity)
        _ = u₁ := hu₁_eq.symm
  exact hstep2.trans hstep1

/-- If `near x₀ x₀` holds for some `x₀`, then `p₁ ≤ 1`, hence `log (1 / p₁) / log (1 / p₂) ≥ 0`. -/
private theorem lshExponent_nonneg_of_near_refl {κ X Y : Type*} {seed : PMF κ}
    {hash : κ → X → Y} {near far : X → X → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₁ : 0 < p₁) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) {x₀ : X} (hx₀ : near x₀ x₀) :
    0 ≤ Real.log (1 / p₁) / Real.log (1 / p₂) := by
  have hp₁_le : p₁ ≤ 1 := (hLSH.le_of_near x₀ x₀ hx₀).trans (collisionProb_le_one seed hash x₀ x₀)
  exact div_nonneg (Real.log_nonneg ((one_le_div hp₁).mpr hp₁_le))
    (Real.log_pos ((one_lt_div hp₂0).mpr hp₂1)).le

/-- `AND`-amplification exponent: for any `0 < p₁`, `0 < p₂ < 1`, and `η > 0`, there exists
`k ≥ 1` with `p₂ * exp (-(4 * log 2 / η)) ≤ p₂ ^ k ≤ exp (-(4 * log 2 / η))` and identical LSH
exponent `log (1 / p₁ ^ k) / log (1 / p₂ ^ k) = log (1 / p₁) / log (1 / p₂)`. -/
private theorem exists_and_amplify_params {p₁ p₂ η : ℝ}
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) (hη : 0 < η) :
    ∃ k : ℕ, 0 < k ∧
      p₂ ^ k ≤ Real.exp (-(4 * Real.log 2 / η)) ∧
      p₂ * Real.exp (-(4 * Real.log 2 / η)) ≤ p₂ ^ k ∧
      Real.log (1 / p₁ ^ k) / Real.log (1 / p₂ ^ k) = Real.log (1 / p₁) / Real.log (1 / p₂) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp₂_neg : Real.log p₂ < 0 := Real.log_neg hp₂0 hp₂1
  have hlog_inv₂ : Real.log (1 / p₂) = -Real.log p₂ := by rw [one_div, Real.log_inv]
  have hlog_inv₂_pos : 0 < Real.log (1 / p₂) := by linarith
  set m : ℕ := ⌊(4 * Real.log 2 / η) / Real.log (1 / p₂)⌋₊ with hm_def
  let k : ℕ := m + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  refine ⟨k, hk_pos, ?_, ?_, ?_⟩
  · have hlt : (4 * Real.log 2 / η) / Real.log (1 / p₂) < (k : ℝ) := by
      simpa [k, hm_def] using Nat.lt_floor_add_one ((4 * Real.log 2 / η) / Real.log (1 / p₂))
    have hmul : 4 * Real.log 2 / η < (k : ℝ) * Real.log (1 / p₂) :=
      (div_lt_iff₀ hlog_inv₂_pos).mp hlt
    real_log [hmul]
  · have hnn : 0 ≤ (4 * Real.log 2 / η) / Real.log (1 / p₂) := by positivity
    have hle : (m : ℝ) ≤ (4 * Real.log 2 / η) / Real.log (1 / p₂) := Nat.floor_le hnn
    have hmul : (m : ℝ) * Real.log (1 / p₂) ≤ 4 * Real.log 2 / η :=
      (le_div_iff₀ hlog_inv₂_pos).mp hle
    real_log [k, hmul]
  · have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    rw [← one_div_pow, ← one_div_pow, Real.log_pow, Real.log_pow, mul_div_mul_left _ _ hkR]

/-- For `p₂ < 1` and `0 < η < 4`, `p₂ * exp (-(4 * log 2 / η)) ≤ 1 / 2`. -/
private theorem mul_exp_neg_four_log_two_div_le_half {p₂ η : ℝ}
    (hp₂1 : p₂ < 1) (hη0 : 0 < η) (hη4 : η < 4) :
    p₂ * Real.exp (-(4 * Real.log 2 / η)) ≤ 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4η : Real.log 2 ≤ 4 * Real.log 2 / η := by
    rw [le_div_iff₀ hη0]
    nlinarith
  have hexp : Real.exp (-(4 * Real.log 2 / η)) ≤ 1 / 2 := by real_log [h4η]
  calc p₂ * Real.exp (-(4 * Real.log 2 / η))
      ≤ 1 * Real.exp (-(4 * Real.log 2 / η)) :=
        mul_le_mul_of_nonneg_right hp₂1.le (Real.exp_pos _).le
    _ = Real.exp (-(4 * Real.log 2 / η)) := one_mul _
    _ ≤ 1 / 2 := hexp

/-- Positivity of `p₂` derived from the non-tiny exponential lower bound `exp a ≤ p₂ * exp b`. -/
private theorem pos_of_exp_le_mul_exp {a b p₂ : ℝ} (h : Real.exp a ≤ p₂ * Real.exp b) : 0 < p₂ :=
  pos_of_mul_pos_left ((Real.exp_pos a).trans_le h) (Real.exp_pos b).le

/-- The non-tiny threshold `exp (-2 * d * δ ^ 2) ≤ p₂ * exp (-(4 * log 2 / η))` with `p₂ < 1`
and `0 < η` forces `0 < d`. -/
private theorem pos_of_notTiny {d : ℕ} {δ p₂ η : ℝ} (hp₂1 : p₂ < 1) (hη : 0 < η)
    (hnotTiny : Real.exp (-2 * (d : ℝ) * δ ^ 2) ≤ p₂ * Real.exp (-(4 * Real.log 2 / η))) :
    0 < d := by
  by_contra hd0
  have hd0' : d = 0 := Nat.eq_zero_of_not_pos hd0
  subst hd0'
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero] at hnotTiny
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_lt : Real.exp (-(4 * Real.log 2 / η)) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    positivity
  have hmul_lt : p₂ * Real.exp (-(4 * Real.log 2 / η)) < 1 := by
    nlinarith [Real.exp_pos (-(4 * Real.log 2 / η))]
  linarith

/-- Algebraic simplification `-2 * (δ * d) ^ 2 / d = -2 * d * δ ^ 2` for `0 < d`. -/
private theorem neg_two_mul_sq_div_nat_eq {d : ℕ} (hd : 0 < d) (δ : ℝ) :
    -2 * (δ * (d : ℝ)) ^ 2 / (d : ℝ) = -2 * (d : ℝ) * δ ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp

/-- Common `AND`-amplification driver: given a Hamming `(r₁, r₂, p₁, p₂)`-LSH on `Fin d → Bool`
whose `k`-fold `AND`-amplification satisfies a power bound at exponent `θ ∈ [0, 1]` with
`target - η / 2 ≤ θ` and `target ≤ 1`, deduce `target - η ≤ log (1 / p₁) / log (1 / p₂)` whenever
`p₂` satisfies the non-tiny bound `exp (-2 * d * δ²) ≤ p₂ * exp (-(4 * log 2 / η))`. -/
private theorem lshExponent_hamming_of_and_rpow
    {κ Y : Type*} {d : ℕ} {seed : PMF κ} {hash : κ → (Fin d → Bool) → Y}
    {r₁ r₂ p₁ p₂ δ θ target η : ℝ}
    (hη : 0 < η) (hp₁ : 0 < p₁) (hp₂1 : p₂ < 1) (hr₁0 : 0 ≤ r₁)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (htarget1 : target ≤ 1) (hθ_lb : target - η / 2 ≤ θ)
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ r₁) (fun x y => r₂ ≤ (hammingDist x y : ℝ)) p₁ p₂)
    (hnotTiny : Real.exp (-2 * (d : ℝ) * δ ^ 2) ≤ p₂ * Real.exp (-(4 * Real.log 2 / η)))
    (hrpow : ∀ k : ℕ, 0 < k →
      p₁ ^ k * (1 - Real.exp (-2 * (d : ℝ) * δ ^ 2)) ≤
        (p₂ ^ k + Real.exp (-2 * (d : ℝ) * δ ^ 2)) ^ θ) :
    target - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂) := by
  have hp₂0 : 0 < p₂ := pos_of_exp_le_mul_exp hnotTiny
  by_cases hη1 : 1 ≤ η
  · have hnn := lshExponent_nonneg_of_near_refl hLSH hp₁ hp₂0 hp₂1 (x₀ := fun _ => false) (by
      rw [hammingDist_self, Nat.cast_zero]
      exact hr₁0)
    linarith
  have hη4 : η < 4 := by linarith
  obtain ⟨k, hk_pos, hp₂k_small, hp₂k_ge, hratio_eq⟩ :=
    exists_and_amplify_params (p₁ := p₁) hp₂0 hp₂1 hη
  have hnotTiny₁ : Real.exp (-2 * (d : ℝ) * δ ^ 2) ≤ 1 / 2 :=
    hnotTiny.trans (mul_exp_neg_four_log_two_div_le_half hp₂1 hη hη4)
  have hnotTiny₂ : Real.exp (-2 * (d : ℝ) * δ ^ 2) ≤ p₂ ^ k := hnotTiny.trans hp₂k_ge
  have hcore := lshExponent_ge_of_rpow_bound (pow_pos hp₁ k) (pow_pos hp₂0 k)
    (pow_lt_one₀ hp₂0.le hp₂1 hk_pos.ne') hθ0 hθ1 hnotTiny₁ (Real.exp_pos _).le hnotTiny₂
    (hrpow k hk_pos)
  rw [hratio_eq] at hcore
  have herr_le : 2 * Real.log 2 / Real.log (1 / p₂ ^ k) ≤ η / 2 :=
    two_mul_log_two_div_log_inv_le (pow_pos hp₂0 k) hη hp₂k_small
  linarith

/-- **O'Donnell–Wu–Zhou optimal `ρ ≥ 1 / c - η` lower bound for Hamming / `ℓ₁` LSH**
[ODonnellWuZhou2014]: for every approximation factor `c > 1` and error `η > 0`, choosing the
explicit scale `α = min (1 / (8 * c)) (η / (64 * c ^ 2))` and shift
`δ = α * min (1 / 4) (η / 8)`, every `(α * d, c * (α * d), p₁, p₂)`-locality-sensitive hash
family on `Fin d → Bool` with `0 < p₁`, `p₂ < 1`, and
`exp (-2 * d * δ²) ≤ p₂ * exp (-(4 * log 2 / η))` satisfies
`1 / c - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂)`, matching the `1 / c` upper bound of
bit sampling (`isLocalitySensitive_bitSampling`) [IndykMotwani1998]. -/
theorem lshExponent_hamming_ge_inv_sub
    {κ Y : Type*} {d : ℕ} {seed : PMF κ} {hash : κ → (Fin d → Bool) → Y}
    {c η p₁ p₂ : ℝ} (hc : 1 < c) (hη : 0 < η) (hp₁ : 0 < p₁) (hp₂1 : p₂ < 1)
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ min (1 / (8 * c)) (η / (64 * c ^ 2)) * (d : ℝ))
      (fun x y => c * (min (1 / (8 * c)) (η / (64 * c ^ 2)) * (d : ℝ)) ≤ (hammingDist x y : ℝ))
      p₁ p₂)
    (hnotTiny : Real.exp (-2 * (d : ℝ) *
      (min (1 / (8 * c)) (η / (64 * c ^ 2)) * min (1 / 4) (η / 8)) ^ 2) ≤
      p₂ * Real.exp (-(4 * Real.log 2 / η))) :
    1 / c - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂) := by
  set α : ℝ := min (1 / (8 * c)) (η / (64 * c ^ 2))
  set δ : ℝ := α * min (1 / 4) (η / 8)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hδ_pos : 0 < δ := mul_pos hα_pos (lt_min (by norm_num) (by positivity))
  obtain ⟨hu₁_pos, hu₁_le_u₂, hu₂_le⟩ := owz_param_ranges hc hη
  set ρ₁ : ℝ := 1 - 2 * (α - δ)
  set ρ₂ : ℝ := 1 - 2 * (c * α + δ)
  have hρ₂_pos : 0 < ρ₂ := by linarith
  have hρ₂_lt : ρ₂ < 1 := by linarith
  have hρ₁₂ : ρ₂ ≤ ρ₁ := by linarith
  have hρ₁_le : ρ₁ ≤ 1 := by linarith
  obtain ⟨hθ0, hθ1⟩ := log_div_log_mem_Icc hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le
  have hr₁ : (Fintype.card (Fin d) : ℝ) * ((1 - ρ₁) / 2) ≤ α * (d : ℝ) := by
    rw [Fintype.card_fin]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hr₂ : c * (α * (d : ℝ)) ≤ (Fintype.card (Fin d) : ℝ) * ((1 - ρ₂) / 2) := by
    rw [Fintype.card_fin]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hd_pos : 0 < d := pos_of_notTiny hp₂1 hη hnotTiny
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hexp_eq₁ : -2 * (α * (d : ℝ) - (Fintype.card (Fin d) : ℝ) * ((1 - ρ₁) / 2)) ^ 2 /
      Fintype.card (Fin d) = -2 * (d : ℝ) * δ ^ 2 := by
    rw [Fintype.card_fin, show α * (d : ℝ) - (d : ℝ) * ((1 - ρ₁) / 2) = δ * (d : ℝ) by ring]
    exact neg_two_mul_sq_div_nat_eq hd_pos δ
  have hexp_eq₂ : -2 * ((Fintype.card (Fin d) : ℝ) * ((1 - ρ₂) / 2) - c * (α * (d : ℝ))) ^ 2 /
      Fintype.card (Fin d) = -2 * (d : ℝ) * δ ^ 2 := by
    rw [Fintype.card_fin, show (d : ℝ) * ((1 - ρ₂) / 2) - c * (α * (d : ℝ)) = δ * (d : ℝ) by ring]
    exact neg_two_mul_sq_div_nat_eq hd_pos δ
  refine lshExponent_hamming_of_and_rpow hη hp₁ hp₂1 (mul_nonneg hα_pos.le (Nat.cast_nonneg d))
    hθ0 hθ1 ((div_lt_one (by linarith)).mpr hc).le (inv_sub_half_le_log_div_log hc hη) hLSH
    hnotTiny fun k _ => ?_
  have hbound := isLocalitySensitive_hamming_rpow_le (hLSH.and hp₁.le k)
    hρ₂_pos hρ₂_lt hρ₁₂ hρ₁_le hr₁ hr₂
  rwa [hexp_eq₁, hexp_eq₂] at hbound

/-- Pure scalar ratio bound for `lshExponent_hamming_ge_hypercontractive`: for `c > 1`, `η > 0`,
`δ = min (1 / (8 * c)) (η / 16)`, `q₁ = (1 / 2 - δ) / c - δ`, and `ρ₁ = 1 - 2 * q₁`, we have
`1 / (2 * c - 1) - η / 2 ≤ (1 - ρ₁) / (1 + ρ₁)`. -/
private theorem hypercontractive_ratio_lb {c η δ q₁ : ℝ} (hc : 1 < c) (hδ_pos : 0 < δ)
    (hδ_le2 : δ ≤ η / 16) (hq₁_lt : q₁ < 1 / 2) (h2cq₁ : 2 * c * q₁ = 1 - 2 * (c + 1) * δ) :
    1 / (2 * c - 1) - η / 2 ≤ (1 - (1 - 2 * q₁)) / (1 + (1 - 2 * q₁)) := by
  have h1q : 0 < 1 - q₁ := by linarith
  have h2c1 : 0 < 2 * c - 1 := by linarith
  have hrew : (1 - (1 - 2 * q₁)) / (1 + (1 - 2 * q₁)) = q₁ / (1 - q₁) := by
    rw [show 1 - (1 - 2 * q₁) = 2 * q₁ by ring, show 1 + (1 - 2 * q₁) = 2 * (1 - q₁) by ring]
    field_simp [h1q.ne']
  rw [hrew]
  have hdiff : 1 / (2 * c - 1) - q₁ / (1 - q₁) =
      (2 * (c + 1) * δ) / ((2 * c - 1) * (1 - q₁)) := by
    rw [div_sub_div _ _ h2c1.ne' h1q.ne']
    congr 1
    linarith
  have hden_pos : 0 < (2 * c - 1) * (1 - q₁) := mul_pos h2c1 h1q
  have hden : c - 1 / 2 ≤ (2 * c - 1) * (1 - q₁) := by nlinarith
  have hle : (2 * (c + 1) * δ) / ((2 * c - 1) * (1 - q₁)) ≤ 8 * δ := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  linarith

/-- **Hypercontractive `ρ ≥ 1 / (2 c - 1) - η` lower bound for Hamming LSH at exact ratio `c`**
[ODonnellWuZhou2014] [MotwaniNaorPanigrahy2007]: for every `c > 1` and `η > 0`, with
`δ = min (1 / (8 * c)) (η / 16)` and near radius `r = ((1 / 2 - δ) / c) * d` (so far radius
`c * r = (1 / 2 - δ) * d` lies in the macroscopic `ρ₂ = 0` regime at exact ratio `c`), every
`(r, c * r, p₁, p₂)`-LSH on `Fin d → Bool` with `0 < p₁`, `p₂ < 1`, and
`exp (-2 * d * δ²) ≤ p₂ * exp (-(4 * log 2 / η))` satisfies
`1 / (2 * c - 1) - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂)`.

Unlike `lshExponent_hamming_ge_inv_sub`, this bound operates at macroscopic far radius
`(1 / 2 - δ) * d` with the larger concentration shift `δ = min (1 / (8 * c)) (η / 16)`. -/
theorem lshExponent_hamming_ge_hypercontractive
    {κ Y : Type*} {d : ℕ} {seed : PMF κ} {hash : κ → (Fin d → Bool) → Y}
    {c η p₁ p₂ : ℝ} (hc : 1 < c) (hη : 0 < η) (hp₁ : 0 < p₁) (hp₂1 : p₂ < 1)
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ (1 / 2 - min (1 / (8 * c)) (η / 16)) / c * (d : ℝ))
      (fun x y => c * ((1 / 2 - min (1 / (8 * c)) (η / 16)) / c * (d : ℝ)) ≤ (hammingDist x y : ℝ))
      p₁ p₂)
    (hnotTiny : Real.exp (-2 * (d : ℝ) * (min (1 / (8 * c)) (η / 16)) ^ 2) ≤
      p₂ * Real.exp (-(4 * Real.log 2 / η))) :
    1 / (2 * c - 1) - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂) := by
  set δ : ℝ := min (1 / (8 * c)) (η / 16)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ 1 / (8 * c) := min_le_left _ _
  have hδ_le2 : δ ≤ η / 16 := min_le_right _ _
  have hc0 : c ≠ 0 := by linarith
  have h2cδ : 2 * c * δ ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hδ_le1 (by positivity : 0 ≤ 2 * c)
    have h2 : 2 * c * (1 / (8 * c)) = 1 / 4 := by
      field_simp
      ring
    linarith
  have hδ_le8 : δ ≤ 1 / 8 := by nlinarith
  set q₁ : ℝ := (1 / 2 - δ) / c - δ
  have h2cq₁ : 2 * c * q₁ = 1 - 2 * (c + 1) * δ := by
    dsimp only [q₁]
    field_simp [hc0]
    ring
  have hq₁_pos : 0 < q₁ := by nlinarith
  have hq₁_lt : q₁ < 1 / 2 := by nlinarith
  set ρ₁ : ℝ := 1 - 2 * q₁
  have hρ₁0 : 0 ≤ ρ₁ := by linarith
  have hρ₁1 : ρ₁ ≤ 1 := by linarith
  have hθ0 : 0 ≤ (1 - ρ₁) / (1 + ρ₁) := div_nonneg (sub_nonneg.mpr hρ₁1) (by linarith)
  have hθ1 : (1 - ρ₁) / (1 + ρ₁) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hr₂_eq : c * ((1 / 2 - δ) / c * (d : ℝ)) = (1 / 2 - δ) * (d : ℝ) := by field_simp [hc0]
  have hr₁ : (Fintype.card (Fin d) : ℝ) * ((1 - ρ₁) / 2) ≤ (1 / 2 - δ) / c * (d : ℝ) := by
    rw [Fintype.card_fin]
    have hrew : (d : ℝ) * ((1 - ρ₁) / 2) = (1 / 2 - δ) / c * (d : ℝ) - δ * (d : ℝ) := by
      dsimp only [ρ₁, q₁]
      ring
    rw [hrew]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hr₂ : c * ((1 / 2 - δ) / c * (d : ℝ)) ≤ (Fintype.card (Fin d) : ℝ) / 2 := by
    rw [Fintype.card_fin, hr₂_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hd_pos : 0 < d := pos_of_notTiny hp₂1 hη hnotTiny
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hexp_eq₁ : -2 * ((1 / 2 - δ) / c * (d : ℝ) -
      (Fintype.card (Fin d) : ℝ) * ((1 - ρ₁) / 2)) ^ 2 / Fintype.card (Fin d) =
      -2 * (d : ℝ) * δ ^ 2 := by
    have hdiff : (1 / 2 - δ) / c * (d : ℝ) - (d : ℝ) * ((1 - ρ₁) / 2) = δ * (d : ℝ) := by
      dsimp only [ρ₁, q₁]
      ring
    rw [Fintype.card_fin, hdiff]
    exact neg_two_mul_sq_div_nat_eq hd_pos δ
  have hexp_eq₂ : -2 * ((Fintype.card (Fin d) : ℝ) / 2 -
      c * ((1 / 2 - δ) / c * (d : ℝ))) ^ 2 / Fintype.card (Fin d) =
      -2 * (d : ℝ) * δ ^ 2 := by
    rw [Fintype.card_fin, hr₂_eq, show (d : ℝ) / 2 - (1 / 2 - δ) * (d : ℝ) = δ * (d : ℝ) by ring]
    exact neg_two_mul_sq_div_nat_eq hd_pos δ
  have hinv1 : 1 / (2 * c - 1) ≤ 1 := ((div_lt_one (by linarith)).mpr (by linarith)).le
  refine lshExponent_hamming_of_and_rpow hη hp₁ hp₂1
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg d))
    hθ0 hθ1 hinv1 (hypercontractive_ratio_lb hc hδ_pos hδ_le2 hq₁_lt h2cq₁) hLSH hnotTiny
    fun k _ => ?_
  have hbound := isLocalitySensitive_hamming_zero_rpow_le (hLSH.and hp₁.le k) hρ₁0 hρ₁1 hr₁ hr₂
  rwa [hexp_eq₁, hexp_eq₂] at hbound

/-! ### Section 5: Euclidean `ℓ₂` LSH lower bounds (`PMF` and `Measure` seeds, arbitrary `R > 0`) -/

/-- Canonical embedding of the `d`-dimensional Boolean cube into `EuclideanSpace ℝ (Fin d)` sending
`false ↦ 0` and `true ↦ 1` coordinatewise. -/
private noncomputable def boolToEuclidean (d : ℕ) (x : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d => if x i then (1 : ℝ) else 0

/-- The squared Euclidean distance between `boolToEuclidean d x` and `boolToEuclidean d y` equals
the Hamming distance `hammingDist x y`. -/
private theorem dist_boolToEuclidean_sq (d : ℕ) (x y : Fin d → Bool) :
    dist (boolToEuclidean d x) (boolToEuclidean d y) ^ 2 = (hammingDist x y : ℝ) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [boolToEuclidean, hx, hy]

/-- Rescaled Boolean-hypercube embedding into `EuclideanSpace ℝ (Fin d)` scaling distances by
`s ≥ 0`. -/
private noncomputable def scaledBoolToEuclidean (s : ℝ) (d : ℕ) (x : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  s • boolToEuclidean d x

/-- Euclidean distance along `scaledBoolToEuclidean s d` equals `s * √(hammingDist x y)`. -/
private theorem dist_scaledBoolToEuclidean (s : ℝ) (hs : 0 ≤ s) (d : ℕ) (x y : Fin d → Bool) :
    dist (scaledBoolToEuclidean s d x) (scaledBoolToEuclidean s d y) =
      s * Real.sqrt (hammingDist x y : ℝ) := by
  rw [scaledBoolToEuclidean, scaledBoolToEuclidean, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hs, ← dist_eq_norm, ← Real.sqrt_sq dist_nonneg, dist_boolToEuclidean_sq]

/-- Pulling back any Euclidean `(R, c * R, p₁, p₂)`-LSH (`0 < R`, `0 < r`, `0 ≤ c`) along
`scaledBoolToEuclidean (R / √r) d` yields a Hamming `(r, c ^ 2 * r, p₁, p₂)`-LSH on
`Fin d → Bool`. -/
private theorem isLocalitySensitive_hamming_of_euclidean_radius
    {d : ℕ} {coll : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {R r c p₁ p₂ : ℝ} (hR : 0 < R) (hr : 0 < r) (hc : 0 ≤ c)
    (hLSH : IsLocalitySensitive coll
      (fun x y => dist x y ≤ R) (fun x y => c * R ≤ dist x y) p₁ p₂) :
    IsLocalitySensitive
      (fun x y : Fin d → Bool =>
        coll (scaledBoolToEuclidean (R / Real.sqrt r) d x)
          (scaledBoolToEuclidean (R / Real.sqrt r) d y))
      (fun x y => (hammingDist x y : ℝ) ≤ r)
      (fun x y => c ^ 2 * r ≤ (hammingDist x y : ℝ)) p₁ p₂ where
  le_of_near x y h := by
    have hR₀ : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    refine hLSH.le_of_near _ _ ?_
    rw [dist_scaledBoolToEuclidean (R / Real.sqrt r) (div_nonneg hR.le hR₀.le)]
    calc (R / Real.sqrt r) * Real.sqrt (hammingDist x y : ℝ)
        ≤ (R / Real.sqrt r) * Real.sqrt r :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (div_nonneg hR.le hR₀.le)
      _ = R := div_mul_cancel₀ R hR₀.ne'
  le_of_far x y h := by
    have hR₀ : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    refine hLSH.le_of_far _ _ ?_
    rw [dist_scaledBoolToEuclidean (R / Real.sqrt r) (div_nonneg hR.le hR₀.le)]
    have hsqrt : c * Real.sqrt r ≤ Real.sqrt (hammingDist x y : ℝ) := by
      rw [← Real.sqrt_sq (mul_nonneg hc hR₀.le), mul_pow, Real.sq_sqrt hr.le]
      exact Real.sqrt_le_sqrt h
    calc c * R
        = (R / Real.sqrt r) * (c * Real.sqrt r) := by field_simp [hR₀.ne']
      _ ≤ (R / Real.sqrt r) * Real.sqrt (hammingDist x y : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt (div_nonneg hR.le hR₀.le)

/-- Each equivalence-class partition fiber `{k | bucket k = f}` is measurable on a finite domain
`X` whenever all pairwise collision events `{k | hash k x = hash k y}` are measurable. -/
private theorem measurableSet_bucket_fiber {κ X Y : Type*} [MeasurableSpace κ] [Fintype X]
    [DecidableEq Y] (hash : κ → X → Y)
    (hmeas : ∀ x y : X, MeasurableSet {k | hash k x = hash k y}) (f : X → Finset X) :
    MeasurableSet {k : κ | (fun x => Finset.univ.filter fun z => hash k z = hash k x) = f} := by
  classical
  have heq : {k : κ | (fun x => Finset.univ.filter fun z => hash k z = hash k x) = f} =
      ⋂ x : X, ⋂ z : X,
        if z ∈ f x then {k : κ | hash k z = hash k x}
        else {k : κ | hash k z = hash k x}ᶜ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h x z
      split_ifs with hz
      · exact (h x z).mpr hz
      · intro hEq
        exact hz ((h x z).mp hEq)
    · intro h x z
      have hxz := h x z
      by_cases hz : z ∈ f x
      · simp only [hz, ↓reduceIte, Set.mem_ofPred_eq] at hxz
        exact ⟨fun _ => hz, fun _ => hxz⟩
      · simp only [hz, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at hxz
        exact ⟨fun hEq => absurd hEq hxz, fun hmem => absurd hmem hz⟩
  rw [heq]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun z => ?_
  split_ifs
  · exact hmeas z x
  · exact (hmeas z x).compl

/-- Any probability-measure hash family `(seed : Measure κ, hash : κ → X → Y)` on a finite domain
`X` with measurable pairwise collision events induces a discrete `PMF (X → Finset X)` (via the
equivalence-class partition `k ↦ fun x => {z | hash k z = hash k x}`) with identical collision
probabilities on every pair `(x, y)`. -/
private theorem exists_pmf_collisionProb_eq_measureCollisionProb
    {κ X Y : Type*} [MeasurableSpace κ] [Finite X]
    (seed : MeasureTheory.Measure κ) [MeasureTheory.IsProbabilityMeasure seed] (hash : κ → X → Y)
    (hmeas : ∀ x y : X, MeasurableSet {k | hash k x = hash k y}) :
    ∃ P : PMF (X → Finset X),
      ∀ x y : X, collisionProb P id x y = measureCollisionProb seed hash x y := by
  have : Fintype X := Fintype.ofFinite X
  classical
  let bucket : κ → (X → Finset X) := fun k x => Finset.univ.filter fun z => hash k z = hash k x
  have hbucket_eq (k : κ) (x y : X) : bucket k x = bucket k y ↔ hash k x = hash k y := by
    constructor
    · intro h
      have hx : x ∈ bucket k x := by simp [bucket]
      rw [h] at hx
      simpa [bucket] using hx
    · intro h
      ext z
      simp [bucket, h]
  have hfiber_meas (f : X → Finset X) : MeasurableSet {k : κ | bucket k = f} :=
    measurableSet_bucket_fiber hash hmeas f
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (X → Finset X))
      (fun f => {k : κ | bucket k = f}) :=
    fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ hk₁ hk₂ => hne (hk₁.symm.trans hk₂)
  have hsum : ∑ f : X → Finset X, seed {k : κ | bucket k = f} = 1 := by
    rw [← MeasureTheory.measure_biUnion_finset
      (fun _ _ _ _ hne => hdisj (Set.mem_univ _) (Set.mem_univ _) hne)
      (fun f _ => hfiber_meas f)]
    have hbi : (⋃ f ∈ (Finset.univ : Finset (X → Finset X)), {k : κ | bucket k = f}) =
        Set.univ := by
      ext k
      simp
    rw [hbi, MeasureTheory.measure_univ]
  refine ⟨PMF.ofFintype (fun f => seed {k : κ | bucket k = f}) hsum, fun x y => ?_⟩
  rw [collisionProb, measureCollisionProb, MeasureTheory.measureReal_def, PMF.toOuterMeasure_apply]
  congr 1
  rw [tsum_fintype]
  simp only [id_eq]
  have hfilt : (∑ f : X → Finset X,
      ({f : X → Finset X | f x = f y}).indicator
        (PMF.ofFintype (fun f => seed {k : κ | bucket k = f}) hsum) f) =
      ∑ f ∈ Finset.univ.filter (fun f : X → Finset X => f x = f y),
        seed {k : κ | bucket k = f} := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : f x = f y <;> simp [Set.indicator, h]
  rw [hfilt, ← MeasureTheory.measure_biUnion_finset
    (fun _ _ _ _ hne => hdisj (Set.mem_univ _) (Set.mem_univ _) hne)
    (fun f _ => hfiber_meas f)]
  congr 1
  ext k
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨f, hfx, hbk⟩ => (hbucket_eq k x y).mp (by simpa [hbk] using hfx),
    fun h => ⟨bucket k, (hbucket_eq k x y).mpr h, rfl⟩⟩

/-- Pull back a probability-measure Euclidean `(R, c * R, p₁, p₂)`-LSH along the rescaled Boolean
hypercube at target Hamming near-radius `r > 0`, producing a discrete `PMF` Hamming
`(r, c ^ 2 * r, p₁, p₂)`-LSH on `Fin d → Bool`. -/
private theorem exists_pmf_hamming_of_euclidean_measure
    {κ Y : Type*} [MeasurableSpace κ] {d : ℕ}
    {seed : MeasureTheory.Measure κ} [MeasureTheory.IsProbabilityMeasure seed]
    {hash : κ → EuclideanSpace ℝ (Fin d) → Y}
    {R r c p₁ p₂ : ℝ} (hR : 0 < R) (hr : 0 < r) (hc : 0 ≤ c)
    (hmeas : ∀ x y : EuclideanSpace ℝ (Fin d), MeasurableSet {k | hash k x = hash k y})
    (hLSH : IsLocalitySensitive (measureCollisionProb seed hash)
      (fun x y => dist x y ≤ R) (fun x y => c * R ≤ dist x y) p₁ p₂) :
    ∃ P : PMF ((Fin d → Bool) → Finset (Fin d → Bool)),
      IsLocalitySensitive (collisionProb P id)
        (fun x y => (hammingDist x y : ℝ) ≤ r)
        (fun x y => c ^ 2 * r ≤ (hammingDist x y : ℝ)) p₁ p₂ := by
  have hrest := isLocalitySensitive_hamming_of_euclidean_radius hR hr hc hLSH
  obtain ⟨P, hP⟩ := exists_pmf_collisionProb_eq_measureCollisionProb seed
    (fun k (x : Fin d → Bool) => hash k (scaledBoolToEuclidean (R / Real.sqrt r) d x))
    (fun x y => hmeas _ _)
  exact ⟨P,
    { le_of_near := fun x y h => (hP x y).symm ▸ hrest.le_of_near x y h
      le_of_far := fun x y h => (hP x y).symm ▸ hrest.le_of_far x y h }⟩

/-- View a discrete-seed `IsLocalitySensitive` family as a probability-measure family under any
discrete measurable space on `κ`. -/
private theorem isLocalitySensitive_toMeasure_of_pmf
    {κ X Y : Type*} [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {seed : PMF κ} {hash : κ → X → Y} {near far : X → X → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂) :
    IsLocalitySensitive (measureCollisionProb seed.toMeasure hash) near far p₁ p₂ where
  le_of_near x y h :=
    (measureCollisionProb_toMeasure seed hash .of_discrete).symm ▸ hLSH.le_of_near x y h
  le_of_far x y h :=
    (measureCollisionProb_toMeasure seed hash .of_discrete).symm ▸ hLSH.le_of_far x y h

/-- **O'Donnell–Wu–Zhou optimal `ρ ≥ 1 / c² - η` lower bound for probability-measure Euclidean `ℓ₂`
LSH** [ODonnellWuZhou2014]: for arbitrary positive near radius `0 < R`, approximation factor
`c > 1`, and error `η > 0`, every `(R, c * R, p₁, p₂)`-LSH on `EuclideanSpace ℝ (Fin d)` over a
probability-measure seed law `seed : Measure κ` (`measureCollisionProb`, such as Gaussian
`p`-stable LSH `p2StableHash` and `simHash`) with measurable pairwise collision events, `0 < p₁`,
`p₂ < 1`, and `exp (-2 * d * δ²) ≤ p₂ * exp (-(4 * log 2 / η))`, where
`δ = min (1 / (8 * c ^ 2)) (η / (64 * c ^ 4)) * min (1 / 4) (η / 8)`, satisfies
`1 / c ^ 2 - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂)`, matching Andoni–Indyk's `1 / c²`
[AndoniIndyk2008]. -/
theorem lshExponent_euclidean_measure_ge_inv_sq_sub
    {κ Y : Type*} [MeasurableSpace κ] {d : ℕ}
    {seed : MeasureTheory.Measure κ} [MeasureTheory.IsProbabilityMeasure seed]
    {hash : κ → EuclideanSpace ℝ (Fin d) → Y}
    {R c η p₁ p₂ : ℝ} (hR : 0 < R) (hc : 1 < c) (hη : 0 < η)
    (hp₁ : 0 < p₁) (hp₂1 : p₂ < 1)
    (hmeas : ∀ x y : EuclideanSpace ℝ (Fin d), MeasurableSet {k | hash k x = hash k y})
    (hLSH : IsLocalitySensitive (measureCollisionProb seed hash)
      (fun x y => dist x y ≤ R) (fun x y => c * R ≤ dist x y) p₁ p₂)
    (hnotTiny : Real.exp (-2 * (d : ℝ) *
      (min (1 / (8 * c ^ 2)) (η / (64 * c ^ 4)) * min (1 / 4) (η / 8)) ^ 2) ≤
      p₂ * Real.exp (-(4 * Real.log 2 / η))) :
    1 / c ^ 2 - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂) := by
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hd_pos : 0 < d := pos_of_notTiny hp₂1 hη hnotTiny
  set α : ℝ := min (1 / (8 * c ^ 2)) (η / (64 * c ^ 4))
  have hαd_pos : 0 < α * (d : ℝ) :=
    mul_pos (lt_min (by positivity) (by positivity)) (Nat.cast_pos.mpr hd_pos)
  obtain ⟨P, hLSH_pmf⟩ :=
    exists_pmf_hamming_of_euclidean_measure hR hαd_pos (by linarith) hmeas hLSH
  dsimp only [α] at hLSH_pmf hnotTiny
  have hpow4 : (c ^ 2) ^ 2 = c ^ 4 := by ring
  rw [← hpow4] at hLSH_pmf hnotTiny
  exact lshExponent_hamming_ge_inv_sub hc2 hη hp₁ hp₂1 hLSH_pmf hnotTiny

/-- **O'Donnell–Wu–Zhou optimal `ρ ≥ 1 / c² - η` lower bound for Euclidean `ℓ₂` LSH**
[ODonnellWuZhou2014]: discrete-seed (`seed : PMF κ`) specialization of
`lshExponent_euclidean_measure_ge_inv_sq_sub`, for arbitrary positive near radius `0 < R`,
approximation factor `c > 1`, and error `η > 0`, matching Andoni–Indyk's `1 / c²`
[AndoniIndyk2008]. As there, `p₂` must not be exponentially small in `d`: the theorem assumes
`exp (-2 * d * δ²) ≤ p₂ * exp (-(4 * log 2 / η))` with
`δ = min (1 / (8 * c ^ 2)) (η / (64 * c ^ 4)) * min (1 / 4) (η / 8)`, and the bound can fail
without such a condition. -/
theorem lshExponent_euclidean_ge_inv_sq_sub
    {κ Y : Type*} {d : ℕ} {seed : PMF κ} {hash : κ → EuclideanSpace ℝ (Fin d) → Y}
    {R c η p₁ p₂ : ℝ} (hR : 0 < R) (hc : 1 < c) (hη : 0 < η)
    (hp₁ : 0 < p₁) (hp₂1 : p₂ < 1)
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => dist x y ≤ R) (fun x y => c * R ≤ dist x y) p₁ p₂)
    (hnotTiny : Real.exp (-2 * (d : ℝ) *
      (min (1 / (8 * c ^ 2)) (η / (64 * c ^ 4)) * min (1 / 4) (η / 8)) ^ 2) ≤
      p₂ * Real.exp (-(4 * Real.log 2 / η))) :
    1 / c ^ 2 - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂) := by
  let _ : MeasurableSpace κ := ⊤
  exact lshExponent_euclidean_measure_ge_inv_sq_sub hR hc hη hp₁ hp₂1
    (fun _ _ => .of_discrete) (isLocalitySensitive_toMeasure_of_pmf hLSH) hnotTiny

/-- **Hypercontractive `ρ ≥ 1 / (2 c² - 1) - η` lower bound for probability-measure Euclidean `ℓ₂`
LSH at arbitrary radius `0 < R`** [ODonnellWuZhou2014] [MotwaniNaorPanigrahy2007]: for every
`0 < R`, `c > 1`, and `η > 0`, with `δ = min (1 / (8 * c ^ 2)) (η / 16)`, every
`(R, c * R, p₁, p₂)`-LSH on `EuclideanSpace ℝ (Fin d)` over a probability-measure seed law
`seed : Measure κ` (`measureCollisionProb`) with measurable pairwise collision events, `0 < p₁`,
`p₂ < 1`, and `exp (-2 * d * δ²) ≤ p₂ * exp (-(4 * log 2 / η))` satisfies
`1 / (2 * c ^ 2 - 1) - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂)`. -/
theorem lshExponent_euclidean_measure_ge_hypercontractive
    {κ Y : Type*} [MeasurableSpace κ] {d : ℕ}
    {seed : MeasureTheory.Measure κ} [MeasureTheory.IsProbabilityMeasure seed]
    {hash : κ → EuclideanSpace ℝ (Fin d) → Y}
    {R c η p₁ p₂ : ℝ} (hR : 0 < R) (hc : 1 < c) (hη : 0 < η)
    (hp₁ : 0 < p₁) (hp₂1 : p₂ < 1)
    (hmeas : ∀ x y : EuclideanSpace ℝ (Fin d), MeasurableSet {k | hash k x = hash k y})
    (hLSH : IsLocalitySensitive (measureCollisionProb seed hash)
      (fun x y => dist x y ≤ R) (fun x y => c * R ≤ dist x y) p₁ p₂)
    (hnotTiny : Real.exp (-2 * (d : ℝ) * (min (1 / (8 * c ^ 2)) (η / 16)) ^ 2) ≤
      p₂ * Real.exp (-(4 * Real.log 2 / η))) :
    1 / (2 * c ^ 2 - 1) - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂) := by
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hd_pos : 0 < d := pos_of_notTiny hp₂1 hη hnotTiny
  have hle : min (1 / (8 * c ^ 2)) (η / 16) ≤ 1 / (8 * c ^ 2) := min_le_left _ _
  have h8 : 1 / (8 * c ^ 2) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hr_pos : 0 < (1 / 2 - min (1 / (8 * c ^ 2)) (η / 16)) / c ^ 2 * (d : ℝ) :=
    mul_pos (div_pos (by linarith) (by positivity)) (Nat.cast_pos.mpr hd_pos)
  obtain ⟨P, hLSH_pmf⟩ :=
    exists_pmf_hamming_of_euclidean_measure hR hr_pos (by linarith) hmeas hLSH
  exact lshExponent_hamming_ge_hypercontractive hc2 hη hp₁ hp₂1 hLSH_pmf hnotTiny

/-- **Hypercontractive `ρ ≥ 1 / (2 c² - 1) - η` lower bound for Euclidean `ℓ₂` LSH at arbitrary
radius `0 < R`** [ODonnellWuZhou2014] [MotwaniNaorPanigrahy2007]: discrete-seed (`seed : PMF κ`)
specialization of `lshExponent_euclidean_measure_ge_hypercontractive`. As there, `p₂` must not be
exponentially small in `d`: the theorem assumes `exp (-2 * d * δ²) ≤ p₂ * exp (-(4 * log 2 / η))`
with `δ = min (1 / (8 * c ^ 2)) (η / 16)`, and the bound can fail without such a condition. -/
theorem lshExponent_euclidean_ge_hypercontractive
    {κ Y : Type*} {d : ℕ} {seed : PMF κ} {hash : κ → EuclideanSpace ℝ (Fin d) → Y}
    {R c η p₁ p₂ : ℝ} (hR : 0 < R) (hc : 1 < c) (hη : 0 < η)
    (hp₁ : 0 < p₁) (hp₂1 : p₂ < 1)
    (hLSH : IsLocalitySensitive (collisionProb seed hash)
      (fun x y => dist x y ≤ R) (fun x y => c * R ≤ dist x y) p₁ p₂)
    (hnotTiny : Real.exp (-2 * (d : ℝ) * (min (1 / (8 * c ^ 2)) (η / 16)) ^ 2) ≤
      p₂ * Real.exp (-(4 * Real.log 2 / η))) :
    1 / (2 * c ^ 2 - 1) - η ≤ Real.log (1 / p₁) / Real.log (1 / p₂) := by
  let _ : MeasurableSpace κ := ⊤
  exact lshExponent_euclidean_measure_ge_hypercontractive hR hc hη hp₁ hp₂1
    (fun _ _ => .of_discrete) (isLocalitySensitive_toMeasure_of_pmf hLSH) hnotTiny

end Cslib.Probability
