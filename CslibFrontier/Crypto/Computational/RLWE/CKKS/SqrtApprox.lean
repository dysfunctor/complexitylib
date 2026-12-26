/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphic CKKS Square Root and Inverse Square Root (Wilkes--Goldschmidt)

Defines and analyzes the quadratically convergent Wilkes--Goldschmidt iteration for square root
and inverse square root on real inputs, together with its depth-`2 * r` leveled homomorphic CKKS
evaluation reusing `ckksScalar`, `ckksLinCombRescale`, and `ckksDropLevel` from
`CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev` (background:
[CheonKimKimSong2017, CheonHanKimKimSong2018]):

1. **Algebraic and analytic iteration** (`wilkesB`, `wilkesPair`, `sqrtApprox`, `invSqrtApprox`,
   `sqrtApprox_sq`, `mul_invSqrtApprox_sq`, `sqrtApprox_eq_mul_invSqrtApprox`, `abs_wilkesB_le`,
   `wilkesB_nonpos_of_pos`, `abs_sqrtApprox_le`, `abs_invSqrtApprox_le`,
   `abs_sqrtApprox_sub_sqrt_le`, `abs_invSqrtApprox_sub_inv_sqrt_le`): starting from
   `(a₀, b₀) = (x, x - 1)` for `√x` or `(1, x - 1)` for `1 / √x`, each step maps
   `(a, b) ↦ (a * (1 - b / 2), b ^ 2 * (b - 3) / 4)`. For `|x - 1| ≤ 1` (all `x ∈ [0, 2]`),
   `|sqrtApprox r x - √x| ≤ √x * |x - 1| ^ (2 ^ r)`, and for `0 < x ≤ 2`,
   `|invSqrtApprox r x - (√x)⁻¹| ≤ (√x)⁻¹ * |x - 1| ^ (2 ^ r)`.
2. **Depth-`2 * r` leveled CKKS evaluators** (`ckksSqrt`, `ckksInvSqrt`, `ckksWilkesLoopErr`,
   `ckksSqrtErr`, `ckksInvSqrtErr`, `ckksSqrt_phase_and_error_le`, `decrypt_ckksSqrt_error_le`,
   `ckksInvSqrt_phase_and_error_le`, `decrypt_ckksInvSqrt_error_le`): consume `2 * r` rescaling
   levels (from `ℓ + 2 * r` to `ℓ`), materializing every intermediate and output ciphertext via
   `RLWE.materializeCiphertext` and skipping the unused residual update `b'` on the final step.

## Scope

* All homomorphic bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on real
  slots `Fin (2 ^ m / 2) → ℝ`, built on `mulRescale_phase_and_error_le_of_validRelinKeys`,
  `ckksScalar_phase_and_error_le`, `ckksLinCombRescale_phase_and_error_le`, and
  `ckksDropLevel_phase_and_error_le`.
* Only relinearization keys (`LeveledParams.ValidRelinKeys`) are used; no rotation keys are needed.
  Since `ValidRelinKeys` already supplies `secret_le`, no separate secret-key bound is taken. On
  `ckksSqrt_phase_and_error_le`, `hrlk` and the radius bound `hM_b` are guarded by `r ≠ 0 →`
  (at `r = 0`, `ckksSqrt` returns `ct_x` directly). On `ckksInvSqrt_phase_and_error_le`, `hrlk`,
  `hM_b`, `hph`, and `hE` are all guarded by `r ≠ 0 →` (at `r = 0`, `ckksInvSqrt` returns
  `ckksScalar P ℓ 1` directly). The phase theorems require no `1 ≤ m` premise, and the decryption
  theorems derive `1 ≤ m` internally from `j : Fin (2 ^ m / 2)`.
* `ckksSqrt` and `ckksInvSqrt` are kept unexposed (matching `ckksChebBSGS`), and their shared loop
  helpers are `private`. The analytic functions and error recurrences `ckksWilkesLoopErr`,
  `ckksSqrtErr`, and `ckksInvSqrtErr` are marked `@[expose]` so ordinary `module` clients can
  unfold them to discharge concrete no-wrap-around budgets.
* Initial range reduction to `[0, 2]` (or `(0, 2]`), probabilistic RLWE error distributions, RNS
  decomposition, and lazy rescaling are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.wilkesB`, `Cslib.Crypto.RLWE.CKKS.wilkesPair`,
  `Cslib.Crypto.RLWE.CKKS.sqrtApprox`, `Cslib.Crypto.RLWE.CKKS.invSqrtApprox`: `@[expose]`
  Wilkes--Goldschmidt residual, state pair, square-root, and inverse-square-root approximations.
* `Cslib.Crypto.RLWE.CKKS.ckksWilkesLoopErr`, `Cslib.Crypto.RLWE.CKKS.ckksSqrtErr`,
  `Cslib.Crypto.RLWE.CKKS.ckksInvSqrtErr`: `@[expose]` canonical-embedding `ℓ_∞` error bounds.
* `Cslib.Crypto.RLWE.CKKS.ckksSqrt`, `Cslib.Crypto.RLWE.CKKS.ckksInvSqrt`: depth-`2 * r` leveled
  homomorphic CKKS square root and inverse square root from level `ℓ + 2 * r` to level `ℓ`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.sqrtApprox_eq_mul_invSqrtApprox`,
  `Cslib.Crypto.RLWE.CKKS.sqrtApprox_sq`, `Cslib.Crypto.RLWE.CKKS.mul_invSqrtApprox_sq`: exact
  hypothesis-free algebraic identities for `sqrtApprox` and `invSqrtApprox`.
* `Cslib.Crypto.RLWE.CKKS.abs_wilkesB_le`, `Cslib.Crypto.RLWE.CKKS.wilkesB_nonpos_of_pos`,
  `Cslib.Crypto.RLWE.CKKS.abs_sqrtApprox_le`, `Cslib.Crypto.RLWE.CKKS.abs_invSqrtApprox_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_sqrtApprox_sub_sqrt_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_invSqrtApprox_sub_inv_sqrt_le`: sign, magnitude, and quadratic
  convergence bounds.
* `Cslib.Crypto.RLWE.CKKS.ckksSqrt_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSqrt_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksInvSqrt_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksInvSqrt_error_le`: phase, canonical-embedding, and decryption
  error bounds for `ckksSqrt` and `ckksInvSqrt`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  pp. 409--437, Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology -- EUROCRYPT 2018, LNCS,
  pp. 360--384, Springer, 2018 (background on approximate nonlinear evaluation in leveled CKKS).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Algebraic and Analytic Wilkes--Goldschmidt Iteration -/

/-- Residual sequence `b_r` of the Wilkes--Goldschmidt iteration:
`b₀ = b` and `b_{r + 1} = b_r ^ 2 * (b_r - 3) / 4`. -/
@[expose] noncomputable def wilkesB : ℕ → ℝ → ℝ
  | 0, b => b
  | r + 1, b =>
      let c := wilkesB r b
      c ^ 2 * (c - 3) / 4

@[simp] theorem wilkesB_zero (b : ℝ) : wilkesB 0 b = b := rfl

@[simp] theorem wilkesB_succ (r : ℕ) (b : ℝ) :
    wilkesB (r + 1) b = wilkesB r b ^ 2 * (wilkesB r b - 3) / 4 := rfl

/-- Tail-recursive `r`-step Wilkes--Goldschmidt state transition mapping
`(a, b) ↦ (a * (1 - b / 2), b ^ 2 * (b - 3) / 4)` repeatedly `r` times. -/
@[expose] noncomputable def wilkesPair : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, a, b => (a, b)
  | r + 1, a, b => wilkesPair r (a * (1 - b / 2)) (b ^ 2 * (b - 3) / 4)

@[simp] theorem wilkesPair_zero (a b : ℝ) : wilkesPair 0 a b = (a, b) := rfl

@[simp] theorem wilkesPair_succ (r : ℕ) (a b : ℝ) :
    wilkesPair (r + 1) a b = wilkesPair r (a * (1 - b / 2)) (b ^ 2 * (b - 3) / 4) := rfl

/-- `r`-step Wilkes--Goldschmidt approximation to `Real.sqrt x`, initialized at `(x, x - 1)`. -/
@[expose] noncomputable def sqrtApprox (r : ℕ) (x : ℝ) : ℝ :=
  (wilkesPair r x (x - 1)).1

@[simp] theorem sqrtApprox_zero (x : ℝ) : sqrtApprox 0 x = x := rfl

/-- `r`-step Wilkes--Goldschmidt approximation to `(Real.sqrt x)⁻¹`, initialized at `(1, x - 1)`. -/
@[expose] noncomputable def invSqrtApprox (r : ℕ) (x : ℝ) : ℝ :=
  (wilkesPair r 1 (x - 1)).1

@[simp] theorem invSqrtApprox_zero (x : ℝ) : invSqrtApprox 0 x = 1 := rfl

private theorem wilkesB_succ_left (r : ℕ) (b : ℝ) :
    wilkesB (r + 1) b = wilkesB r (b ^ 2 * (b - 3) / 4) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [wilkesB_succ (r + 1), ih, ← wilkesB_succ]

private theorem wilkesPair_fst_mul_left (r : ℕ) (k a b : ℝ) :
    (wilkesPair r (k * a) b).1 = k * (wilkesPair r a b).1 := by
  induction r generalizing a b with
  | zero => rfl
  | succ r ih => simp only [wilkesPair_succ, mul_assoc, ih]

private theorem wilkesPair_quad_invariant (r : ℕ) (p q a b : ℝ) (h : p * a ^ 2 = q * (1 + b)) :
    p * (wilkesPair r a b).1 ^ 2 = q * (1 + wilkesB r b) := by
  induction r generalizing a b with
  | zero => exact h
  | succ r ih =>
    rw [wilkesPair_succ, wilkesB_succ_left]
    refine ih _ _ ?_
    calc p * (a * (1 - b / 2)) ^ 2
        = (p * a ^ 2) * (1 - b / 2) ^ 2 := by ring
      _ = q * (1 + b) * (1 - b / 2) ^ 2 := by rw [h]
      _ = q * (1 + b ^ 2 * (b - 3) / 4) := by ring

private theorem abs_wilkesStep_le {b : ℝ} (hb : |b| ≤ 1) :
    |b ^ 2 * (b - 3) / 4| ≤ |b| ^ 2 := by
  have hb' := abs_le.mp hb
  rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have h3 : |b - 3| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [sq_nonneg |b|]

/-- Exact scaling relation between `sqrtApprox` and `invSqrtApprox` (hypothesis-free). -/
theorem sqrtApprox_eq_mul_invSqrtApprox (r : ℕ) (x : ℝ) :
    sqrtApprox r x = x * invSqrtApprox r x := by
  simpa only [sqrtApprox, invSqrtApprox, mul_one] using wilkesPair_fst_mul_left r x 1 (x - 1)

/-- Exact residual identity for `sqrtApprox`:
`sqrtApprox r x ^ 2 = x * (1 + wilkesB r (x - 1))` (hypothesis-free). -/
theorem sqrtApprox_sq (r : ℕ) (x : ℝ) :
    sqrtApprox r x ^ 2 = x * (1 + wilkesB r (x - 1)) := by
  simpa only [sqrtApprox, one_mul] using wilkesPair_quad_invariant r 1 x x (x - 1) (by ring)

/-- Exact residual identity for `invSqrtApprox`:
`x * invSqrtApprox r x ^ 2 = 1 + wilkesB r (x - 1)` (hypothesis-free). -/
theorem mul_invSqrtApprox_sq (r : ℕ) (x : ℝ) :
    x * invSqrtApprox r x ^ 2 = 1 + wilkesB r (x - 1) := by
  simpa only [invSqrtApprox, one_mul] using wilkesPair_quad_invariant r x 1 1 (x - 1) (by ring)

/-- Quadratic decay of the Wilkes--Goldschmidt residual; `|b| ≤ 1` is only required when `r ≠ 0`. -/
theorem abs_wilkesB_le (r : ℕ) {b : ℝ} (hb : r ≠ 0 → |b| ≤ 1) :
    |wilkesB r b| ≤ |b| ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb1 : |b| ≤ 1 := hb r.succ_ne_zero
    have ihr := ih (fun _ => hb1)
    have hc : |wilkesB r b| ≤ 1 := ihr.trans (pow_le_one₀ (abs_nonneg b) hb1)
    calc |wilkesB (r + 1) b|
        ≤ |wilkesB r b| ^ 2 := abs_wilkesStep_le hc
      _ ≤ (|b| ^ (2 ^ r)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ihr 2
      _ = |b| ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

/-- For `0 < r`, the residual `wilkesB r b` is nonpositive whenever `b ≤ 3`. -/
theorem wilkesB_nonpos_of_pos {r : ℕ} (hr : 0 < r) {b : ℝ} (hb : b ≤ 3) :
    wilkesB r b ≤ 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  induction s with
  | zero =>
    rw [wilkesB_succ, wilkesB_zero]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (by linarith)) (by norm_num)
  | succ s ih =>
    rw [wilkesB_succ]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (by linarith [ih s.succ_pos])) (by norm_num)

private theorem wilkesPair_fst_nonneg (r : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ 1) :
    0 ≤ (wilkesPair r a b).1 := by
  induction r generalizing a b with
  | zero => exact ha
  | succ r ih =>
    rw [wilkesPair_succ]
    refine ih (mul_nonneg ha (by linarith [(abs_le.mp hb).2])) ?_
    exact (abs_wilkesStep_le hb).trans (pow_le_one₀ (abs_nonneg b) hb)

/-- Magnitude bound for `sqrtApprox r x`: exact `|x|` at `r = 0`, and `≤ Real.sqrt x` for `r ≠ 0`
whenever `0 ≤ x ≤ 4`. -/
theorem abs_sqrtApprox_le (r : ℕ) {x : ℝ} (hx0 : r ≠ 0 → 0 ≤ x) (hx4 : r ≠ 0 → x ≤ 4) :
    |sqrtApprox r x| ≤ if r = 0 then |x| else Real.sqrt x := by
  cases r with
  | zero => simp
  | succ s =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine Real.abs_le_sqrt ?_
    rw [sqrtApprox_sq]
    nlinarith [hx0 s.succ_ne_zero, wilkesB_nonpos_of_pos s.succ_pos (b := x - 1)
      (by linarith [hx4 s.succ_ne_zero])]

/-- Magnitude bound for `invSqrtApprox r x`: exact `1` at `r = 0`, and `≤ (Real.sqrt x)⁻¹` for
`r ≠ 0` whenever `0 < x ≤ 4`. -/
theorem abs_invSqrtApprox_le (r : ℕ) {x : ℝ} (hx0 : r ≠ 0 → 0 < x) (hx4 : r ≠ 0 → x ≤ 4) :
    |invSqrtApprox r x| ≤ if r = 0 then 1 else (Real.sqrt x)⁻¹ := by
  cases r with
  | zero => simp
  | succ s =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, ← Real.sqrt_inv]
    refine Real.abs_le_sqrt ?_
    rw [inv_eq_one_div, le_div_iff₀' (hx0 s.succ_ne_zero), mul_invSqrtApprox_sq]
    linarith [wilkesB_nonpos_of_pos s.succ_pos (b := x - 1) (by linarith [hx4 s.succ_ne_zero])]

/-- Quadratic convergence of `sqrtApprox r x` to `Real.sqrt x`: holds for all `0 ≤ x` at `r = 0`,
and on all of `[0, 2]` (including `x = 0` and `x = 2`) for `r ≠ 0`. -/
theorem abs_sqrtApprox_sub_sqrt_le (r : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx2 : r ≠ 0 → x ≤ 2) :
    |sqrtApprox r x - Real.sqrt x| ≤ Real.sqrt x * |x - 1| ^ (2 ^ r) := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp [sqrtApprox_eq_mul_invSqrtApprox]
  · set y := sqrtApprox r x
    set s := Real.sqrt x
    have hy0 : 0 ≤ y := by
      cases r with
      | zero => exact hxpos.le
      | succ k =>
        exact wilkesPair_fst_nonneg (k + 1) hxpos.le
          (abs_le.mpr ⟨by linarith, by linarith [hx2 k.succ_ne_zero]⟩)
    have hspos : 0 < s := Real.sqrt_pos.mpr hxpos
    have hdiff : (y - s) * (y + s) = x * wilkesB r (x - 1) := by
      have hysq : y ^ 2 = x * (1 + wilkesB r (x - 1)) := sqrtApprox_sq r x
      have hssq : s ^ 2 = x := Real.sq_sqrt hxpos.le
      nlinarith
    have hsum : s ≤ y + s := by linarith
    have habs : |y - s| * (y + s) = x * |wilkesB r (x - 1)| := by
      rw [← abs_of_pos (hspos.trans_le hsum), ← abs_mul, hdiff, abs_mul, abs_of_pos hxpos]
    have hwb : |wilkesB r (x - 1)| ≤ |x - 1| ^ (2 ^ r) :=
      abs_wilkesB_le r fun hr => abs_le.mpr ⟨by linarith, by linarith [hx2 hr]⟩
    rw [← mul_le_mul_iff_of_pos_right (hspos.trans_le hsum), habs]
    calc x * |wilkesB r (x - 1)|
        = s * |wilkesB r (x - 1)| * s := by
          rw [mul_right_comm, ← sq, Real.sq_sqrt hxpos.le]
      _ ≤ s * |x - 1| ^ (2 ^ r) * (y + s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwb hspos.le) hsum hspos.le (by positivity)

/-- Quadratic convergence of `invSqrtApprox r x` to `(Real.sqrt x)⁻¹`: holds for all `0 < x` at
`r = 0`, and on all of `(0, 2]` for `r ≠ 0`. -/
theorem abs_invSqrtApprox_sub_inv_sqrt_le (r : ℕ) {x : ℝ} (hx0 : 0 < x) (hx2 : r ≠ 0 → x ≤ 2) :
    |invSqrtApprox r x - (Real.sqrt x)⁻¹| ≤ (Real.sqrt x)⁻¹ * |x - 1| ^ (2 ^ r) := by
  have hsqrt := abs_sqrtApprox_sub_sqrt_le r hx0.le hx2
  have hsne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  have hinv : x * (Real.sqrt x)⁻¹ = Real.sqrt x :=
    (mul_inv_eq_iff_eq_mul₀ hsne).mpr (Real.mul_self_sqrt hx0.le).symm
  rw [← mul_le_mul_iff_of_pos_left hx0]
  calc x * |invSqrtApprox r x - (Real.sqrt x)⁻¹|
      = |x| * |invSqrtApprox r x - (Real.sqrt x)⁻¹| := by rw [abs_of_pos hx0]
    _ = |sqrtApprox r x - Real.sqrt x| := by
        rw [← abs_mul, mul_sub, ← sqrtApprox_eq_mul_invSqrtApprox, hinv]
    _ ≤ Real.sqrt x * |x - 1| ^ (2 ^ r) := hsqrt
    _ = x * ((Real.sqrt x)⁻¹ * |x - 1| ^ (2 ^ r)) := by rw [← mul_assoc, hinv]

/-! ### 2. Depth-`2 * r` Leveled CKKS Evaluators -/

/-- One materialized accumulator update `a ↦ a * (1 - b / 2)` dropping two levels
(`next + 2 → next`). -/
private noncomputable def ckksWilkesStepA {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (next : ℕ)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (next + 2))) : Ciphertext (2 ^ m) (P.q next) :=
  let mid := next + 1
  let ct_a_drop := RLWE.materializeCiphertext (ckksDropLevel P mid ct_a)
  let ct_factor := RLWE.materializeCiphertext
    (ckksScalar P mid 1 + ckksLinCombRescale P mid ![-(1 / 2 : ℝ)] ![ct_b])
  RLWE.materializeCiphertext (mulRescale P rlk next ct_a_drop ct_factor)

/-- Synchronized `s + 1`-step Wilkes--Goldschmidt loop from level `ℓ + 2 * (s + 1)` to level `ℓ`.
Materializes every intermediate and output ciphertext and skips the residual update `b'` on the
final step `s = 0`. -/
private noncomputable def ckksWilkesLoop {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    (s ℓ : ℕ) → Ciphertext (2 ^ m) (P.q (ℓ + 2 * (s + 1))) →
    Ciphertext (2 ^ m) (P.q (ℓ + 2 * (s + 1))) → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, ℓ, ct_a, ct_b => ckksWilkesStepA P rlk ℓ ct_a ct_b
  | s + 1, ℓ, ct_a, ct_b =>
      let next := ℓ + 2 * (s + 1)
      let mid := next + 1
      let ct_a' := ckksWilkesStepA P rlk next ct_a ct_b
      let ct_b2 := RLWE.materializeCiphertext (mulRescale P rlk mid ct_b ct_b)
      let ct_b3 := RLWE.materializeCiphertext
        (ckksLinCombRescale P mid ![(1 / 4 : ℝ)] ![ct_b] - ckksScalar P mid (3 / 4 : ℝ))
      let ct_b' := RLWE.materializeCiphertext (mulRescale P rlk next ct_b2 ct_b3)
      ckksWilkesLoop P rlk s ℓ ct_a' ct_b'

/-- Depth-`2 * r` leveled homomorphic CKKS square root (`sqrtApprox r`) from level `ℓ + 2 * r` to
level `ℓ`. Returns `ct_x` unchanged at `r = 0`. -/
noncomputable def ckksSqrt {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r ℓ : ℕ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  match r with
  | 0 => ct_x
  | s + 1 =>
      let ct_b₀ := RLWE.materializeCiphertext (ct_x - ckksScalar P (ℓ + 2 * (s + 1)) 1)
      ckksWilkesLoop P rlk s ℓ ct_x ct_b₀

/-- Depth-`2 * r` leveled homomorphic CKKS inverse square root (`invSqrtApprox r`) from level
`ℓ + 2 * r` to level `ℓ`. Returns `ckksScalar P ℓ 1` at `r = 0`. -/
noncomputable def ckksInvSqrt {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r ℓ : ℕ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  match r with
  | 0 => ckksScalar P ℓ 1
  | s + 1 =>
      let c1 := ckksScalar P (ℓ + 2 * (s + 1)) 1
      let ct_b₀ := RLWE.materializeCiphertext (ct_x - c1)
      ckksWilkesLoop P rlk s ℓ c1 ct_b₀

/-- Canonical-embedding `ℓ_∞` error bound tracked along the `s + 1` remaining rounds of the
Wilkes--Goldschmidt loop from level `ℓ + 2 * (s + 1)` to level `ℓ`. -/
@[expose] noncomputable def ckksWilkesLoopErr {m : ℕ} (P : LeveledParams m) :
    (s ℓ : ℕ) → (M_a M_b E_a E_b : ℝ) → ℝ
  | 0, ℓ, M_a, M_b, E_a, E_b =>
      let E_drop := dropErr P (ℓ + 1) M_a E_a
      let E_fac := 1 / 2 + linCombErr P (ℓ + 1) ![-(1 / 2 : ℝ)] M_b E_b
      mulRescaleErr P ℓ M_a (1 + M_b / 2) E_drop E_fac
  | s + 1, ℓ, M_a, M_b, E_a, E_b =>
      let next := ℓ + 2 * (s + 1)
      let mid := next + 1
      let E_drop := dropErr P mid M_a E_a
      let E_fac := 1 / 2 + linCombErr P mid ![-(1 / 2 : ℝ)] M_b E_b
      let E_a' := mulRescaleErr P next M_a (1 + M_b / 2) E_drop E_fac
      let E_b2 := mulRescaleErr P mid M_b M_b E_b E_b
      let E_b3 := linCombErr P mid ![(1 / 4 : ℝ)] M_b E_b + 1 / 2
      let E_b' := mulRescaleErr P next (M_b ^ 2) (M_b / 4 + 3 / 4) E_b2 E_b3
      ckksWilkesLoopErr P s ℓ (M_a * (1 + M_b / 2)) (M_b ^ 2 * (M_b + 3) / 4) E_a' E_b'

/-- Canonical-embedding `ℓ_∞` error bound for `ckksSqrt P rlk r ℓ ct_x`. -/
@[expose] noncomputable def ckksSqrtErr {m : ℕ} (P : LeveledParams m) (M_b : ℝ) :
    ℕ → ℕ → ℝ → ℝ
  | 0, _, E_in => E_in
  | s + 1, ℓ, E_in => ckksWilkesLoopErr P s ℓ (1 + M_b) M_b E_in (E_in + 1 / 2)

/-- Canonical-embedding `ℓ_∞` error bound for `ckksInvSqrt P rlk r ℓ ct_x`. -/
@[expose] noncomputable def ckksInvSqrtErr {m : ℕ} (P : LeveledParams m) (M_b : ℝ) :
    ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1 / 2
  | s + 1, ℓ, E_in => ckksWilkesLoopErr P s ℓ 1 M_b (1 / 2) (E_in + 1 / 2)

/-! ### 3. Phase and Decryption Error-Propagation Proofs -/

private theorem phase_add_err {m ℓ : ℕ} (P : LeveledParams m) {s_key : Negacyclic ℤ (2 ^ m)}
    {ct₁ ct₂ : Ciphertext (2 ^ m) (P.q ℓ)} {v₁ v₂ : Negacyclic ℤ (2 ^ m)}
    {t₁ t₂ : Fin (2 ^ m / 2) → ℝ} {E₁ E₂ : ℝ}
    (hp₁ : ct₁.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v₁)
    (hp₂ : ct₂.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v₂)
    (he₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ ℓ : ℂ) * (t₁ j : ℂ)‖ ≤ E₁)
    (he₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j - (P.Δ ℓ : ℂ) * (t₂ j : ℂ)‖ ≤ E₂) :
    (ct₁ + ct₂).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) (v₁ + v₂) ∧
    ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ + v₂) j -
      (P.Δ ℓ : ℂ) * ((t₁ j + t₂ j : ℝ) : ℂ)‖ ≤ E₁ + E₂ := by
  refine ⟨by rw [Ciphertext.phase_add, hp₁, hp₂, map_add], fun j => ?_⟩
  rw [map_add, Pi.add_apply, Complex.ofReal_add, mul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (he₁ j) (he₂ j))

private theorem phase_sub_err {m ℓ : ℕ} (P : LeveledParams m) {s_key : Negacyclic ℤ (2 ^ m)}
    {ct₁ ct₂ : Ciphertext (2 ^ m) (P.q ℓ)} {v₁ v₂ : Negacyclic ℤ (2 ^ m)}
    {t₁ t₂ : Fin (2 ^ m / 2) → ℝ} {E₁ E₂ : ℝ}
    (hp₁ : ct₁.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v₁)
    (hp₂ : ct₂.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v₂)
    (he₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ ℓ : ℂ) * (t₁ j : ℂ)‖ ≤ E₁)
    (he₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j - (P.Δ ℓ : ℂ) * (t₂ j : ℂ)‖ ≤ E₂) :
    (ct₁ - ct₂).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) (v₁ - v₂) ∧
    ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ - v₂) j -
      (P.Δ ℓ : ℂ) * ((t₁ j - t₂ j : ℝ) : ℂ)‖ ≤ E₁ + E₂ := by
  refine ⟨by rw [Ciphertext.phase_sub, hp₁, hp₂, map_sub], fun j => ?_⟩
  rw [map_sub, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add (he₁ j) (he₂ j))

private theorem phase_mulReal {m ℓ : ℕ} (P : LeveledParams m) {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    {ct₁ ct₂ : Ciphertext (2 ^ m) (P.q (ℓ + 1))} {v₁ v₂ : Negacyclic ℤ (2 ^ m)}
    {t₁ t₂ : Fin (2 ^ m / 2) → ℝ} {M₁ M₂ E₁ E₂ : ℝ}
    (hM₁ : ∀ j, |t₁ j| ≤ M₁) (hM₂ : ∀ j, |t₂ j| ≤ M₂)
    (hp₁ : ct₁.phase (castPoly (q := P.q (ℓ + 1)) s_key) = castPoly (q := P.q (ℓ + 1)) v₁)
    (hp₂ : ct₂.phase (castPoly (q := P.q (ℓ + 1)) s_key) = castPoly (q := P.q (ℓ + 1)) v₂)
    (he₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j -
      (P.Δ (ℓ + 1) : ℂ) * (t₁ j : ℂ)‖ ≤ E₁)
    (he₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j -
      (P.Δ (ℓ + 1) : ℂ) * (t₂ j : ℂ)‖ ≤ E₂) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (mulRescale P rlk ℓ ct₁ ct₂).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * ((t₁ j * t₂ j : ℝ) : ℂ)‖ ≤ mulRescaleErr P ℓ M₁ M₂ E₁ E₂ := by
  obtain ⟨v', hp, he⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk ct₁ ct₂ v₁ v₂
    (fun j => (t₁ j : ℂ)) (fun j => (t₂ j : ℂ))
    (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₁ j)
    (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₂ j)
    hp₁ hp₂ he₁ he₂
  exact ⟨v', hp, fun j => by simpa only [Complex.ofReal_mul] using he j⟩

private theorem ckksWilkesStepA_phase_and_error_le {m next : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (next + 2)))
    (v_a v_b : Negacyclic ℤ (2 ^ m)) (t_a t_b : Fin (2 ^ m / 2) → ℝ) {M_a M_b E_a E_b : ℝ}
    (hM_a : ∀ j, |t_a j| ≤ M_a) (hM_b : ∀ j, |t_b j| ≤ M_b)
    (hph_a : ct_a.phase (castPoly (q := P.q (next + 2)) s_key) = castPoly (q := P.q (next + 2)) v_a)
    (hph_b : ct_b.phase (castPoly (q := P.q (next + 2)) s_key) = castPoly (q := P.q (next + 2)) v_b)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_a j -
      (P.Δ (next + 2) : ℂ) * (t_a j : ℂ)‖ ≤ E_a)
    (hE_b : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
      (P.Δ (next + 2) : ℂ) * (t_b j : ℂ)‖ ≤ E_b) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksWilkesStepA P rlk next ct_a ct_b).phase (castPoly (q := P.q next) s_key) =
        castPoly (q := P.q next) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ next : ℂ) * ((t_a j * (1 - t_b j / 2) : ℝ) : ℂ)‖ ≤
        mulRescaleErr P next M_a (1 + M_b / 2) (dropErr P (next + 1) M_a E_a)
          (1 / 2 + linCombErr P (next + 1) ![-(1 / 2 : ℝ)] M_b E_b) := by
  obtain ⟨v_d, hp_d, he_d⟩ := ckksDropLevel_phase_and_error_le P hrlk.secret_le ct_a v_a t_a
    hM_a hph_a hE_a
  obtain ⟨v_1, hp_1, he_1⟩ := ckksScalar_phase_and_error_le P (ℓ := next + 1) s_key 1
  obtain ⟨v_h, hp_h, he_h⟩ := ckksLinCombRescale_singleton_phase_and_error_le P hrlk.secret_le
    (-(1 / 2 : ℝ)) ct_b v_b t_b hM_b hph_b hE_b
  obtain ⟨hp_f, he_f⟩ := phase_add_err P hp_1 hp_h he_1 he_h
  rw [← RLWE.materializeCiphertext_eq (ckksDropLevel P (next + 1) ct_a)] at hp_d
  rw [← RLWE.materializeCiphertext_eq
    (ckksScalar P (next + 1) 1 + ckksLinCombRescale P (next + 1) ![-(1 / 2 : ℝ)] ![ct_b])] at hp_f
  have hMf j : |(1 : ℝ) + -(1 / 2) * t_b j| ≤ 1 + M_b / 2 := by
    have hb := abs_le.mp (hM_b j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨v', hp', he'⟩ := phase_mulReal P hrlk hM_a hMf hp_d hp_f he_d he_f
  refine ⟨v', by simpa only [ckksWilkesStepA, RLWE.materializeCiphertext_eq] using hp',
    fun j => ?_⟩
  simpa only [show t_a j * (1 + -(1 / 2) * t_b j) = t_a j * (1 - t_b j / 2) by ring] using he' j

private theorem ckksWilkesLoop_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk) :
    ∀ (s ℓ : ℕ) (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 2 * (s + 1))))
      (v_a v_b : Negacyclic ℤ (2 ^ m)) (t_a t_b : Fin (2 ^ m / 2) → ℝ) {M_a M_b E_a E_b : ℝ},
      (∀ j, |t_a j| ≤ M_a) → (∀ j, |t_b j| ≤ M_b) →
      ct_a.phase (castPoly (q := P.q (ℓ + 2 * (s + 1))) s_key) =
        castPoly (q := P.q (ℓ + 2 * (s + 1))) v_a →
      ct_b.phase (castPoly (q := P.q (ℓ + 2 * (s + 1))) s_key) =
        castPoly (q := P.q (ℓ + 2 * (s + 1))) v_b →
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_a j -
        (P.Δ (ℓ + 2 * (s + 1)) : ℂ) * (t_a j : ℂ)‖ ≤ E_a) →
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
        (P.Δ (ℓ + 2 * (s + 1)) : ℂ) * (t_b j : ℂ)‖ ≤ E_b) →
      ∃ v' : Negacyclic ℤ (2 ^ m),
        (ckksWilkesLoop P rlk s ℓ ct_a ct_b).phase (castPoly (q := P.q ℓ) s_key) =
          castPoly (q := P.q ℓ) v' ∧
        ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ ℓ : ℂ) * ((wilkesPair (s + 1) (t_a j) (t_b j)).1 : ℂ)‖ ≤
          ckksWilkesLoopErr P s ℓ M_a M_b E_a E_b
  | 0, ℓ, ct_a, ct_b, v_a, v_b, t_a, t_b, M_a, M_b, E_a, E_b,
      hM_a, hM_b, hph_a, hph_b, hE_a, hE_b =>
    ckksWilkesStepA_phase_and_error_le P hrlk ct_a ct_b v_a v_b t_a t_b
      hM_a hM_b hph_a hph_b hE_a hE_b
  | s + 1, ℓ, ct_a, ct_b, v_a, v_b, t_a, t_b, M_a, M_b, E_a, E_b,
      hM_a, hM_b, hph_a, hph_b, hE_a, hE_b => by
    let next := ℓ + 2 * (s + 1)
    let mid := next + 1
    obtain ⟨v_a', hp_a', he_a'⟩ := ckksWilkesStepA_phase_and_error_le P (next := next) hrlk
      ct_a ct_b v_a v_b t_a t_b hM_a hM_b hph_a hph_b hE_a hE_b
    obtain ⟨v_b2, hp_b2, he_b2⟩ := phase_mulReal P (ℓ := mid) hrlk hM_b hM_b hph_b hph_b hE_b hE_b
    obtain ⟨v_q, hp_q, he_q⟩ := ckksLinCombRescale_singleton_phase_and_error_le P (ℓ := mid)
      hrlk.secret_le (1 / 4 : ℝ) ct_b v_b t_b hM_b hph_b hE_b
    obtain ⟨v_c, hp_c, he_c⟩ := ckksScalar_phase_and_error_le P (ℓ := mid) s_key (3 / 4 : ℝ)
    obtain ⟨hp_b3, he_b3⟩ := phase_sub_err P hp_q hp_c he_q he_c
    rw [← RLWE.materializeCiphertext_eq (mulRescale P rlk mid ct_b ct_b)] at hp_b2
    rw [← RLWE.materializeCiphertext_eq
      (ckksLinCombRescale P mid ![(1 / 4 : ℝ)] ![ct_b] - ckksScalar P mid (3 / 4 : ℝ))] at hp_b3
    have hM_b2 j : |t_b j * t_b j| ≤ M_b ^ 2 := by
      rw [abs_mul, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM_b j) 2
    have hM_b3 j : |(1 / 4 : ℝ) * t_b j - 3 / 4| ≤ M_b / 4 + 3 / 4 := by
      have hb := abs_le.mp (hM_b j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨v_b', hp_b', he_b'⟩ := phase_mulReal P (ℓ := next) hrlk hM_b2 hM_b3 hp_b2 hp_b3
      he_b2 he_b3
    rw [← RLWE.materializeCiphertext_eq (mulRescale P rlk next _ _)] at hp_b'
    have hM_a' j : |t_a j * (1 - t_b j / 2)| ≤ M_a * (1 + M_b / 2) := by
      rw [abs_mul]
      have hb := abs_le.mp (hM_b j)
      exact mul_le_mul (hM_a j) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
        ((abs_nonneg _).trans (hM_a j))
    have hM_b' j : |t_b j ^ 2 * (t_b j - 3) / 4| ≤ M_b ^ 2 * (M_b + 3) / 4 := by
      rw [show t_b j ^ 2 * (t_b j - 3) / 4 = t_b j * t_b j * (1 / 4 * t_b j - 3 / 4) by ring,
        abs_mul]
      refine (mul_le_mul (hM_b2 j) (hM_b3 j) (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
      ring
    exact ckksWilkesLoop_phase_and_error_le P hrlk s ℓ _ _ v_a' v_b'
      (fun j => t_a j * (1 - t_b j / 2)) (fun j => t_b j ^ 2 * (t_b j - 3) / 4)
      hM_a' hM_b' hp_a' hp_b' he_a' (fun j => by
        simpa only [show t_b j * t_b j * (1 / 4 * t_b j - 3 / 4) =
          t_b j ^ 2 * (t_b j - 3) / 4 by ring] using he_b' j)

private theorem phase_sub_one {m ℓ : ℕ} (P : LeveledParams m) {s_key : Negacyclic ℤ (2 ^ m)}
    (ct_x : Ciphertext (2 ^ m) (P.q ℓ)) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ct_x.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v_in)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ ℓ : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    ∃ v₁ v_b : Negacyclic ℤ (2 ^ m),
      (ckksScalar P ℓ 1).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v₁ ∧
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ ℓ : ℂ) * (1 : ℂ)‖ ≤ 1 / 2) ∧
      (RLWE.materializeCiphertext (ct_x - ckksScalar P ℓ 1)).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_b ∧
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
        (P.Δ ℓ : ℂ) * ((x j - 1 : ℝ) : ℂ)‖ ≤ E_in + 1 / 2) := by
  obtain ⟨v₁, hp₁, he₁⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ) s_key 1
  obtain ⟨hp_b, he_b⟩ := phase_sub_err P hph hp₁ hE he₁
  rw [← RLWE.materializeCiphertext_eq (ct_x - ckksScalar P ℓ 1)] at hp_b
  exact ⟨v₁, v_in - v₁, hp₁, by simpa only [Complex.ofReal_one] using he₁, hp_b, he_b⟩

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksSqrt`. Both `hrlk` and the
radius bound `hM_b` are guarded by `r ≠ 0 →` (at `r = 0`, `ckksSqrt` returns `ct_x` directly). -/
theorem ckksSqrt_phase_and_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {M_b E_in : ℝ}
    (hM_b : r ≠ 0 → ∀ j, |x j - 1| ≤ M_b)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 2 * r)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r)) v_in)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + 2 * r) : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksSqrt P rlk r ℓ ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (sqrtApprox r (x j) : ℂ)‖ ≤ ckksSqrtErr P M_b r ℓ E_in := by
  cases r with
  | zero => exact ⟨v_in, hph, hE⟩
  | succ s =>
    have hM := hM_b s.succ_ne_zero
    obtain ⟨_, v_b, _, _, hp_b, he_b⟩ := phase_sub_one P ct_x v_in x hph hE
    have hMx j : |x j| ≤ 1 + M_b := by
      have hb := abs_le.mp (hM j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ckksWilkesLoop_phase_and_error_le P (hrlk s.succ_ne_zero) s ℓ ct_x _ v_in v_b x
      (fun j => x j - 1) hMx hM hph hp_b hE he_b

/-- Slotwise decryption error bound for `ckksSqrt` against `Real.sqrt (x j)` on `[0, 2]`.
Derives `1 ≤ m` internally from `j`. `hrlk` is guarded by `r ≠ 0 →`. -/
theorem decrypt_ckksSqrt_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {M_b E_in : ℝ}
    (hM_b : ∀ j', |x j' - 1| ≤ M_b) (hM_le : M_b ≤ 1)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 2 * r)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r)) v_in)
    (hE : ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_in j' -
      (P.Δ (ℓ + 2 * r) : ℂ) * (x j' : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (1 + M_b) + ckksSqrtErr P M_b r ℓ E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksSqrt P rlk r ℓ ct_x) j - (Real.sqrt (x j) : ℂ)‖ ≤
      ckksSqrtErr P M_b r ℓ E_in / P.Δ ℓ + Real.sqrt (x j) * |x j - 1| ^ (2 ^ r) := by
  refine decrypt_real_approx_le P
    (ckksSqrt_phase_and_error_le P hrlk ct_x v_in x (fun _ => hM_b) hph hE)
    (fun j' => ?_) hnowrap j ?_
  · have hxj := hM_b j'
    have hM0 : 0 ≤ M_b := (abs_nonneg _).trans hxj
    have hxb := abs_le.mp hxj
    refine (abs_sqrtApprox_le r (fun _ => by linarith) (fun _ => by linarith)).trans ?_
    split_ifs
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact (Real.sqrt_le_sqrt (by linarith)).trans
        (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  · have hxb := abs_le.mp (hM_b j)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sqrtApprox_sub_sqrt_le r (by linarith) (fun _ => by linarith)

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksInvSqrt`. All four
hypotheses `hrlk`, `hM_b`, `hph`, and `hE` are guarded by `r ≠ 0 →` (at `r = 0`, `ckksInvSqrt`
returns `ckksScalar P ℓ 1` directly). -/
theorem ckksInvSqrt_phase_and_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {M_b E_in : ℝ}
    (hM_b : r ≠ 0 → ∀ j, |x j - 1| ≤ M_b)
    (hph : r ≠ 0 → ct_x.phase (castPoly (q := P.q (ℓ + 2 * r)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r)) v_in)
    (hE : r ≠ 0 → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + 2 * r) : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksInvSqrt P rlk r ℓ ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (invSqrtApprox r (x j) : ℂ)‖ ≤ ckksInvSqrtErr P M_b r ℓ E_in := by
  cases r with
  | zero => exact ckksScalar_phase_and_error_le P (ℓ := ℓ) s_key 1
  | succ s =>
    have hr := s.succ_ne_zero
    obtain ⟨v₁, v_b, hp₁, he₁, hp_b, he_b⟩ := phase_sub_one P ct_x v_in x (hph hr) (hE hr)
    exact ckksWilkesLoop_phase_and_error_le P (hrlk hr) s ℓ _ _ v₁ v_b (fun _ => 1)
      (fun j => x j - 1) (fun _ => by norm_num) (hM_b hr) hp₁ hp_b
      (by simpa only [Complex.ofReal_one] using he₁) he_b

/-- Slotwise decryption error bound for `ckksInvSqrt` against `(Real.sqrt (x j))⁻¹` on `(0, 2]`
(and for all `0 < x j` at `r = 0`). Derives `1 ≤ m` internally from `j`. At `r = 0`, only
`hnowrap` and the target-slot positivity `hx0` are used; for `r ≠ 0`, `hx0` and the upper bound
`x j ≤ 2` follow from the uniform slot bounds. -/
theorem decrypt_ckksInvSqrt_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {c_lo M_b E_in : ℝ}
    (hc_lo : r ≠ 0 → 0 < c_lo) (hx_lo : r ≠ 0 → ∀ j', c_lo ≤ x j')
    (hM_b : r ≠ 0 → ∀ j', |x j' - 1| ≤ M_b) (hM_le : r ≠ 0 → M_b ≤ 1)
    (hph : r ≠ 0 → ct_x.phase (castPoly (q := P.q (ℓ + 2 * r)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r)) v_in)
    (hE : r ≠ 0 → ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_in j' -
      (P.Δ (ℓ + 2 * r) : ℂ) * (x j' : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹) +
      ckksInvSqrtErr P M_b r ℓ E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hx0 : r = 0 → 0 < x j) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksInvSqrt P rlk r ℓ ct_x) j - ((Real.sqrt (x j))⁻¹ : ℂ)‖ ≤
      ckksInvSqrtErr P M_b r ℓ E_in / P.Δ ℓ + (Real.sqrt (x j))⁻¹ * |x j - 1| ^ (2 ^ r) := by
  refine decrypt_real_approx_le P
    (ckksInvSqrt_phase_and_error_le P hrlk ct_x v_in x hM_b hph hE)
    (fun j' => ?_) hnowrap j ?_
  · split_ifs with hr
    · subst hr
      norm_num
    · have hxj0 : 0 < x j' := (hc_lo hr).trans_le (hx_lo hr j')
      have hxj2 : x j' ≤ 2 := by linarith [(abs_le.mp ((hM_b hr j').trans (hM_le hr))).2]
      have hbd := abs_invSqrtApprox_le r (fun _ => hxj0) (fun _ => by linarith)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hr)] at hbd
      exact hbd.trans (inv_anti₀ (Real.sqrt_pos.mpr (hc_lo hr)) (Real.sqrt_le_sqrt (hx_lo hr j')))
  · have hj0 : 0 < x j := if hr : r = 0 then hx0 hr else (hc_lo hr).trans_le (hx_lo hr j)
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_invSqrtApprox_sub_inv_sqrt_le r hj0 fun hr => by
      linarith [(abs_le.mp ((hM_b hr j).trans (hM_le hr))).2]

/-! ### 4. Witnesses -/

-- Witness 1 (Endpoint, residual-sign, and `x = 4` sharpness witness): `sqrtApprox` and
-- `invSqrtApprox` at `x = 0, 2, 4`, `wilkesB 1 3 = 0`, and `wilkesB 1 1 = -1 / 2 ≤ 0`.
-- Encrypted `m = 1` witnesses live in `CslibFrontierTests/Crypto/CKKS.lean`.
private example :
    sqrtApprox 1 0 = 0 ∧ sqrtApprox 1 2 = 1 ∧ invSqrtApprox 1 2 = 1 / 2 ∧
      sqrtApprox 1 4 = -2 ∧ wilkesB 1 3 = 0 ∧ wilkesB 1 1 = -(1 / 2) ∧ wilkesB 1 1 ≤ 0 := by
  refine ⟨by norm_num [sqrtApprox], by norm_num [sqrtApprox], by norm_num [invSqrtApprox],
    by norm_num [sqrtApprox], by norm_num [wilkesB], by norm_num [wilkesB],
    wilkesB_nonpos_of_pos one_pos (by norm_num)⟩

end Cslib.Crypto.RLWE.CKKS
