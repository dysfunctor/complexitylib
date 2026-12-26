/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphic CKKS Product-Form Multiplicative Inverse and Division

Defines and analyzes the quadratic-convergence product-form reciprocal approximation
`invApprox r x = ∏ i : Fin r, (1 + (1 - x) ^ (2 ^ i.val))` (background: [CheonKimKimSong2017]),
its depth-`r` leveled homomorphic CKKS evaluation (`ckksInv`), and leveled homomorphic CKKS
division (`ckksDiv`):

1. **Exact algebraic and normed-field identities** (`invApprox`, `mul_invApprox_eq_one_sub_pow`,
   `invApprox_sub_inv`, `norm_invApprox_sub_inv_eq`, `norm_invApprox_le`): over any commutative
   ring `R`, `x * invApprox r x = 1 - (1 - x) ^ (2 ^ r)`. Over any field `K` and any `z ≠ 0`,
   `invApprox r z - z⁻¹ = -((1 - z) ^ (2 ^ r)) / z`, giving the exact normed-field error
   `‖1 - z‖ ^ (2 ^ r) / ‖z‖` (no artificial `‖1 - z‖ ≤ 1 / 2` cap).
2. **Depth-`r` leveled CKKS reciprocal** (`ckksInv`, `ckksInvErr`, `ckksInv_phase_and_error_le`,
   `decrypt_ckksInv_error_le`): consumes `r` rescaling levels (from `ℓ + r` to `ℓ`). At `r = 0`,
   returns the trivial encryption of `1` immediately with zero `mulRescale` calls and no use of
   `rlk`, `s`, or `ct_x`. At `r ≥ 1`, runs a synchronized `(acc, y)` loop that materializes
   intermediate ciphertexts via `RLWE.materializeCiphertext` and skips the unused final squaring
   of `y`, performing `2 * r - 1` `mulRescale` calls.
3. **Leveled CKKS division** (`ckksDiv`, `ckksDivErr`, `ckksDiv_phase_and_error_le`,
   `decrypt_ckksDiv_error_le`): multiplies a level-`ℓ + 1` ciphertext encrypting `a` by
   `ckksInv P rlk r (ℓ + 1) ct_b` and rescales to level `ℓ`, approximating `a j / b j`.

## Scope

* All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on complex slots
  `Fin (2 ^ m / 2) → ℂ`, built directly on `CKKS.mulRescale_phase_and_error_le_of_validRelinKeys`.
* Constant `1` is encoded directly as `round (P.Δ ℓ) • 1` (slotwise error `≤ 1 / 2`, matching
  `CKKS.Chebyshev`'s scalar encoding) rather than general `encode`, avoiding an unneeded `1 ≤ m`
  premise on `ckksInv`, `ckksDiv`, and their phase theorems. The decryption theorems derive
  `1 ≤ m` internally from `j : Fin (2 ^ m / 2)`.
* On `ckksInv_phase_and_error_le` and `decrypt_ckksInv_error_le`, the relinearization-key,
  `‖1 - z j‖ ≤ M_y`, input-phase, and input-error hypotheses are guarded by `r ≠ 0 →` (unused at
  `r = 0`). On `ckksDiv_phase_and_error_le` and `decrypt_ckksDiv_error_le`, the denominator
  hypotheses remain guarded by `r ≠ 0 →`, while `hrlk` and numerator hypotheses are always used
  by the outer multiplication.
* `ckksInv` and `ckksDiv` are kept unexposed (matching `ckksChebBSGS`), their internal loop helper
  is `private`, and `ckksInvLoopErr`, `ckksInvErr`, and `ckksDivErr` are `@[expose]` so ordinary
  `module` clients can evaluate concrete budgets.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.invApprox`: depth-`r` product-form reciprocal polynomial
  `∏ i : Fin r, (1 + (1 - x) ^ (2 ^ i.val))`.
* `Cslib.Crypto.RLWE.CKKS.ckksInvLoopErr`, `Cslib.Crypto.RLWE.CKKS.ckksInvErr`,
  `Cslib.Crypto.RLWE.CKKS.ckksDivErr`: `@[expose]` canonical-embedding `ℓ_∞` error bounds.
* `Cslib.Crypto.RLWE.CKKS.ckksInv`: depth-`r` leveled CKKS reciprocal from level `ℓ + r` to `ℓ`.
* `Cslib.Crypto.RLWE.CKKS.ckksDiv`: leveled CKKS division from levels `(ℓ + 1, ℓ + 1 + r)` to `ℓ`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.mul_invApprox_eq_one_sub_pow`,
  `Cslib.Crypto.RLWE.CKKS.invApprox_sub_inv`,
  `Cslib.Crypto.RLWE.CKKS.norm_invApprox_sub_inv_eq`,
  `Cslib.Crypto.RLWE.CKKS.norm_invApprox_le`: algebraic and normed-field product-form identities.
* `Cslib.Crypto.RLWE.CKKS.ckksInv_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksInv_error_le`: phase, canonical-embedding, and decryption
  error bounds for `ckksInv`.
* `Cslib.Crypto.RLWE.CKKS.ckksDiv_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksDiv_error_le`: phase, canonical-embedding, and decryption
  error bounds for `ckksDiv`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  pp. 409--437, Springer, 2017 (background on CKKS arithmetic and product-form reciprocal
  approximation).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Product-Form Reciprocal Approximation -/

/-- Depth-`r` product-form reciprocal approximation
`∏ i : Fin r, (1 + (1 - x) ^ (2 ^ i.val))` over any commutative ring `R`. -/
@[expose] def invApprox {R : Type*} [CommRing R] (r : ℕ) (x : R) : R :=
  ∏ i : Fin r, (1 + (1 - x) ^ (2 ^ i.val))

@[simp] theorem invApprox_zero {R : Type*} [CommRing R] (x : R) : invApprox 0 x = 1 := by
  simp [invApprox]

theorem invApprox_succ {R : Type*} [CommRing R] (r : ℕ) (x : R) :
    invApprox (r + 1) x = invApprox r x * (1 + (1 - x) ^ (2 ^ r)) := by
  simp [invApprox, Fin.prod_univ_castSucc]

private theorem invApprox_one_sub_succ {R : Type*} [CommRing R] (r : ℕ) (y : R) :
    invApprox (r + 1) (1 - y) = (1 + y) * invApprox r (1 - y ^ 2) := by
  rw [invApprox, Fin.prod_univ_succ, invApprox]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [pow_succ', pow_mul]

/-- Exact telescoping identity over any commutative ring:
`x * invApprox r x = 1 - (1 - x) ^ (2 ^ r)`. -/
theorem mul_invApprox_eq_one_sub_pow {R : Type*} [CommRing R] (r : ℕ) (x : R) :
    x * invApprox r x = 1 - (1 - x) ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [invApprox_succ, ← mul_assoc, ih, pow_succ, pow_mul]
    ring

/-- Exact reciprocal approximation residual over any field for `z ≠ 0`. -/
theorem invApprox_sub_inv {K : Type*} [Field K] (r : ℕ) {z : K} (hz : z ≠ 0) :
    invApprox r z - z⁻¹ = -((1 - z) ^ (2 ^ r)) / z := by
  have h := mul_invApprox_eq_one_sub_pow r z
  field_simp [hz]
  rw [mul_comm (invApprox r z) z, h]
  ring

/-- Exact normed-field reciprocal approximation error for all `z ≠ 0`. -/
theorem norm_invApprox_sub_inv_eq {K : Type*} [NormedField K] (r : ℕ) {z : K} (hz : z ≠ 0) :
    ‖invApprox r z - z⁻¹‖ = ‖1 - z‖ ^ (2 ^ r) / ‖z‖ := by
  rw [invApprox_sub_inv r hz, norm_div, norm_neg, norm_pow]

/-- Product-form magnitude bound for `invApprox r z` in any normed field. -/
theorem norm_invApprox_le {K : Type*} [NormedField K] (r : ℕ) (z : K) :
    ‖invApprox r z‖ ≤ ∏ i : Fin r, (1 + ‖1 - z‖ ^ (2 ^ i.val)) := by
  rw [invApprox, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  calc ‖1 + (1 - z) ^ (2 ^ i.val)‖
      ≤ ‖(1 : K)‖ + ‖(1 - z) ^ (2 ^ i.val)‖ := norm_add_le _ _
    _ = 1 + ‖1 - z‖ ^ (2 ^ i.val) := by rw [norm_one, norm_pow]

private theorem norm_invApprox_le_of_le {K : Type*} [NormedField K] {r : ℕ} {z : K} {M_y : ℝ}
    (hM : r ≠ 0 → ‖1 - z‖ ≤ M_y) :
    ‖invApprox r z‖ ≤ ∏ i : Fin r, (1 + M_y ^ (2 ^ i.val)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · refine (norm_invApprox_le r z).trans (Finset.prod_le_prod₀
      (fun _ _ => by positivity) fun i _ => ?_)
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hM hr) _) 1

/-! ### 2. Depth-`r` Leveled CKKS Reciprocal -/

private theorem one_le_of_fin_half {m : ℕ} (j : Fin (2 ^ m / 2)) : 1 ≤ m := by
  have hj := j.isLt
  by_contra h
  have : m = 0 := by omega
  subst this
  norm_num at hj

/-- Trivial noiseless-mask encryption of the constant `1` at level `ℓ`. -/
private noncomputable def ckksOne {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  ⟨0, (round (P.Δ ℓ) : ZMod (P.q ℓ)) • (1 : Negacyclic (ZMod (P.q ℓ)) (2 ^ m))⟩

private theorem ckksOne_phase_and_error_le {m : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (s : Negacyclic ℤ (2 ^ m)) :
    (ckksOne P ℓ).phase (castPoly (q := P.q ℓ) s) =
      castPoly (q := P.q ℓ) (round (P.Δ ℓ) • (1 : Negacyclic ℤ (2 ^ m))) ∧
    ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (round (P.Δ ℓ) • (1 : Negacyclic ℤ (2 ^ m))) j -
        (P.Δ ℓ : ℂ) * 1‖ ≤ 1 / 2 := by
  refine ⟨by simp [ckksOne, Ciphertext.phase, Int.cast_smul_eq_zsmul], fun j => ?_⟩
  rw [map_zsmul, map_one, Pi.smul_apply, Pi.one_apply, zsmul_eq_mul, mul_one, mul_one,
    show (round (P.Δ ℓ) : ℂ) - (P.Δ ℓ : ℂ) = (((round (P.Δ ℓ) : ℝ) - P.Δ ℓ : ℝ) : ℂ) by
      push_cast
      ring,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact abs_sub_round (P.Δ ℓ)

/-- Synchronized `(acc, y)` product-form reciprocal loop performing `2 * s + 1` `mulRescale`
calls, skipping the unused final squaring of `y` when `s = 0`. -/
private noncomputable def ckksInvLoop {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    (s ℓ : ℕ) → Ciphertext (2 ^ m) (P.q (ℓ + s + 1)) →
    Ciphertext (2 ^ m) (P.q (ℓ + s + 1)) → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, ℓ, acc, y =>
      RLWE.materializeCiphertext (mulRescale P rlk ℓ acc (ckksOne P (ℓ + 1) + y))
  | s + 1, ℓ, acc, y =>
      let lvl := ℓ + s + 1
      let acc' := RLWE.materializeCiphertext (mulRescale P rlk lvl acc (ckksOne P (lvl + 1) + y))
      let y' := RLWE.materializeCiphertext (mulRescale P rlk lvl y y)
      ckksInvLoop P rlk s ℓ acc' y'

/-- Canonical-embedding `ℓ_∞` error bound tracked along the `s + 1` remaining rounds of the
synchronized `(acc, y)` reciprocal loop. -/
@[expose] noncomputable def ckksInvLoopErr {m : ℕ} (P : LeveledParams m) :
    (s ℓ : ℕ) → (M_acc M_y E_acc E_y : ℝ) → ℝ
  | 0, ℓ, M_acc, M_y, E_acc, E_y =>
      mulRescaleErr P ℓ M_acc (1 + M_y) E_acc (1 / 2 + E_y)
  | s + 1, ℓ, M_acc, M_y, E_acc, E_y =>
      let lvl := ℓ + s + 1
      let E_acc' := mulRescaleErr P lvl M_acc (1 + M_y) E_acc (1 / 2 + E_y)
      let E_y' := mulRescaleErr P lvl M_y M_y E_y E_y
      ckksInvLoopErr P s ℓ (M_acc * (1 + M_y)) (M_y * M_y) E_acc' E_y'

/-- Depth-`r` leveled homomorphic CKKS reciprocal from level `ℓ + r` to level `ℓ`. Returns the
trivial encryption of `1` at `r = 0` and uses `2 * r - 1` `mulRescale` calls for `r ≥ 1`. -/
noncomputable def ckksInv {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r ℓ : ℕ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  match r with
  | 0 => ckksOne P ℓ
  | s + 1 =>
      let acc₀ := ckksOne P (ℓ + s + 1)
      ckksInvLoop P rlk s ℓ acc₀ (acc₀ - ct_x)

/-- Canonical-embedding `ℓ_∞` error bound for `ckksInv P rlk r ℓ ct_x`. -/
@[expose] noncomputable def ckksInvErr {m : ℕ} (P : LeveledParams m) (M_y : ℝ) :
    ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1 / 2
  | s + 1, ℓ, E_in => ckksInvLoopErr P s ℓ 1 M_y (1 / 2) (1 / 2 + E_in)

private theorem mulRescale_one_add_phase_and_error_le {m lvl : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (acc y : Ciphertext (2 ^ m) (P.q (lvl + 1)))
    (v_acc v_y : Negacyclic ℤ (2 ^ m)) (t_acc t_y : Fin (2 ^ m / 2) → ℂ)
    {M_acc M_y E_acc E_y : ℝ}
    (hM_acc : ∀ j, ‖t_acc j‖ ≤ M_acc) (hM_y : ∀ j, ‖t_y j‖ ≤ M_y)
    (hph_acc : acc.phase (castPoly (q := P.q (lvl + 1)) s_key) =
      castPoly (q := P.q (lvl + 1)) v_acc)
    (hph_y : y.phase (castPoly (q := P.q (lvl + 1)) s_key) = castPoly (q := P.q (lvl + 1)) v_y)
    (hE_acc : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_acc j -
      (P.Δ (lvl + 1) : ℂ) * t_acc j‖ ≤ E_acc)
    (hE_y : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_y j -
      (P.Δ (lvl + 1) : ℂ) * t_y j‖ ≤ E_y) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (mulRescale P rlk lvl acc (ckksOne P (lvl + 1) + y)).phase
        (castPoly (q := P.q lvl) s_key) = castPoly (q := P.q lvl) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ lvl : ℂ) * (t_acc j * (1 + t_y j))‖ ≤
        mulRescaleErr P lvl M_acc (1 + M_y) E_acc (1 / 2 + E_y) := by
  obtain ⟨h1_ph, h1_err⟩ := ckksOne_phase_and_error_le P (lvl + 1) s_key
  have hf_ph : (ckksOne P (lvl + 1) + y).phase (castPoly (q := P.q (lvl + 1)) s_key) =
      castPoly (q := P.q (lvl + 1)) (round (P.Δ (lvl + 1)) • 1 + v_y) := by
    rw [Ciphertext.phase_add, h1_ph, hph_y, map_add]
  have hf_err j : ‖embedInt (pow_ne_zero m two_ne_zero) (round (P.Δ (lvl + 1)) • 1 + v_y) j -
      (P.Δ (lvl + 1) : ℂ) * (1 + t_y j)‖ ≤ 1 / 2 + E_y := by
    rw [map_add, Pi.add_apply, mul_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (h1_err j) (hE_y j))
  have hMf j : ‖1 + t_y j‖ ≤ 1 + M_y :=
    (norm_add_le 1 (t_y j)).trans (by rw [norm_one]
                                      exact add_le_add_right (hM_y j) 1)
  exact mulRescale_phase_and_error_le_of_validRelinKeys P hrlk
    acc (ckksOne P (lvl + 1) + y) v_acc _ t_acc (fun j => 1 + t_y j)
    hM_acc hMf hph_acc hf_ph hE_acc hf_err

private theorem ckksInvLoop_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk) :
    ∀ (s ℓ : ℕ) (acc y : Ciphertext (2 ^ m) (P.q (ℓ + s + 1)))
      (v_acc v_y : Negacyclic ℤ (2 ^ m)) (t_acc t_y : Fin (2 ^ m / 2) → ℂ)
      {M_acc M_y E_acc E_y : ℝ},
      (∀ j, ‖t_acc j‖ ≤ M_acc) → (∀ j, ‖t_y j‖ ≤ M_y) →
      acc.phase (castPoly (q := P.q (ℓ + s + 1)) s_key) =
        castPoly (q := P.q (ℓ + s + 1)) v_acc →
      y.phase (castPoly (q := P.q (ℓ + s + 1)) s_key) =
        castPoly (q := P.q (ℓ + s + 1)) v_y →
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_acc j -
        (P.Δ (ℓ + s + 1) : ℂ) * t_acc j‖ ≤ E_acc) →
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_y j -
        (P.Δ (ℓ + s + 1) : ℂ) * t_y j‖ ≤ E_y) →
      ∃ v' : Negacyclic ℤ (2 ^ m),
        (ckksInvLoop P rlk s ℓ acc y).phase (castPoly (q := P.q ℓ) s_key) =
          castPoly (q := P.q ℓ) v' ∧
        ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ ℓ : ℂ) * (t_acc j * invApprox (s + 1) (1 - t_y j))‖ ≤
          ckksInvLoopErr P s ℓ M_acc M_y E_acc E_y
  | 0, ℓ, acc, y, v_acc, v_y, t_acc, t_y, M_acc, M_y, E_acc, E_y,
      hM_acc, hM_y, hph_acc, hph_y, hE_acc, hE_y => by
    obtain ⟨v', hv'_ph, hv'_err⟩ := mulRescale_one_add_phase_and_error_le P hrlk acc y v_acc v_y
      t_acc t_y hM_acc hM_y hph_acc hph_y hE_acc hE_y
    refine ⟨v', ?_, fun j => ?_⟩
    · simpa only [ckksInvLoop, RLWE.materializeCiphertext_eq] using hv'_ph
    · simpa only [ckksInvLoopErr, invApprox_succ, invApprox_zero, one_mul, pow_zero, pow_one,
        sub_sub_cancel] using hv'_err j
  | s + 1, ℓ, acc, y, v_acc, v_y, t_acc, t_y, M_acc, M_y, E_acc, E_y,
      hM_acc, hM_y, hph_acc, hph_y, hE_acc, hE_y => by
    obtain ⟨v_acc', hv_acc'_ph, hv_acc'_err⟩ := mulRescale_one_add_phase_and_error_le P hrlk
      (lvl := ℓ + s + 1) acc y v_acc v_y t_acc t_y hM_acc hM_y hph_acc hph_y hE_acc hE_y
    obtain ⟨v_y', hv_y'_ph, hv_y'_err⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk
      (ℓ := ℓ + s + 1) y y v_y v_y t_y t_y hM_y hM_y hph_y hph_y hE_y hE_y
    have hM_acc' j : ‖t_acc j * (1 + t_y j)‖ ≤ M_acc * (1 + M_y) := by
      have hMf : ‖1 + t_y j‖ ≤ 1 + M_y :=
        (norm_add_le 1 (t_y j)).trans (by rw [norm_one]
                                          exact add_le_add_right (hM_y j) 1)
      rw [norm_mul]
      exact mul_le_mul (hM_acc j) hMf (norm_nonneg _) ((norm_nonneg _).trans (hM_acc j))
    have hM_y' j : ‖t_y j * t_y j‖ ≤ M_y * M_y := by
      rw [norm_mul]
      exact mul_le_mul (hM_y j) (hM_y j) (norm_nonneg _) ((norm_nonneg _).trans (hM_y j))
    obtain ⟨v', hv'_ph, hv'_err⟩ := ckksInvLoop_phase_and_error_le P hrlk s ℓ
      (RLWE.materializeCiphertext (mulRescale P rlk (ℓ + s + 1) acc (ckksOne P (ℓ + s + 2) + y)))
      (RLWE.materializeCiphertext (mulRescale P rlk (ℓ + s + 1) y y))
      v_acc' v_y' (fun j => t_acc j * (1 + t_y j)) (fun j => t_y j * t_y j)
      hM_acc' hM_y'
      (by simpa only [RLWE.materializeCiphertext_eq] using hv_acc'_ph)
      (by simpa only [RLWE.materializeCiphertext_eq] using hv_y'_ph)
      hv_acc'_err hv_y'_err
    refine ⟨v', hv'_ph, fun j => ?_⟩
    have h := hv'_err j
    rw [invApprox_one_sub_succ (s + 1) (t_y j), sq]
    simpa only [mul_assoc, ckksInvLoopErr] using h

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksInv`. At `r = 0`, all key,
domain-radius, input-phase, and input-error hypotheses are dropped. -/
theorem ckksInv_phase_and_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r ≠ 0 → P.ValidRelinKeys s rlk)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r)))
    (v_x : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ) {M_y E_in : ℝ}
    (hM_y : r ≠ 0 → ∀ j, ‖1 - z j‖ ≤ M_y)
    (hph : r ≠ 0 → ct_x.phase (castPoly (q := P.q (ℓ + r)) s) = castPoly (q := P.q (ℓ + r)) v_x)
    (hE_in : r ≠ 0 → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ (ℓ + r) : ℂ) * z j‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksInv P rlk r ℓ ct_x).phase (castPoly (q := P.q ℓ) s) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (P.Δ ℓ : ℂ) * invApprox r (z j)‖ ≤
        ckksInvErr P M_y r ℓ E_in := by
  cases r with
  | zero =>
    obtain ⟨h1_ph, h1_err⟩ := ckksOne_phase_and_error_le P ℓ s
    exact ⟨round (P.Δ ℓ) • 1, h1_ph, fun j => by
      simpa only [ckksInv, ckksInvErr, invApprox_zero] using h1_err j⟩
  | succ k =>
    have hr : k + 1 ≠ 0 := Nat.succ_ne_zero k
    obtain ⟨h1_ph, h1_err⟩ := ckksOne_phase_and_error_le P (ℓ + k + 1) s
    have hy_ph : (ckksOne P (ℓ + k + 1) - ct_x).phase (castPoly (q := P.q (ℓ + k + 1)) s) =
        castPoly (q := P.q (ℓ + k + 1)) (round (P.Δ (ℓ + k + 1)) • 1 - v_x) := by
      have hct : ct_x.phase (castPoly (q := P.q (ℓ + k + 1)) s) =
          castPoly (q := P.q (ℓ + k + 1)) v_x := hph hr
      rw [Ciphertext.phase_sub, h1_ph, hct, map_sub]
    have hy_err j : ‖embedInt (pow_ne_zero m two_ne_zero) (round (P.Δ (ℓ + k + 1)) • 1 - v_x) j -
        (P.Δ (ℓ + k + 1) : ℂ) * (1 - z j)‖ ≤ 1 / 2 + E_in := by
      rw [map_sub, Pi.sub_apply, mul_sub, sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (add_le_add (h1_err j) (hE_in hr j))
    obtain ⟨v', hv'_ph, hv'_err⟩ := ckksInvLoop_phase_and_error_le P (hrlk hr) k ℓ
      (ckksOne P (ℓ + k + 1)) (ckksOne P (ℓ + k + 1) - ct_x)
      (round (P.Δ (ℓ + k + 1)) • 1) (round (P.Δ (ℓ + k + 1)) • 1 - v_x)
      (fun _ => 1) (fun j => 1 - z j)
      (fun _ => by rw [norm_one]) (hM_y hr) h1_ph hy_ph h1_err hy_err
    refine ⟨v', hv'_ph, fun j => ?_⟩
    simpa only [one_mul, sub_sub_cancel, ckksInvErr] using hv'_err j

/-- Slotwise decryption error bound for `ckksInv` against `(z j)⁻¹`, combining tracked
canonical-embedding noise with the exact normed-field approximation error
`‖1 - z j‖ ^ (2 ^ r) / ‖z j‖`. Derives `1 ≤ m` internally from `j`. -/
theorem decrypt_ckksInv_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r ≠ 0 → P.ValidRelinKeys s rlk)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r)))
    (v_x : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ) {M_y E_in : ℝ}
    (hM_y : r ≠ 0 → ∀ j', ‖1 - z j'‖ ≤ M_y)
    (hph : r ≠ 0 → ct_x.phase (castPoly (q := P.q (ℓ + r)) s) = castPoly (q := P.q (ℓ + r)) v_x)
    (hE_in : r ≠ 0 → ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_x j' -
      (P.Δ (ℓ + r) : ℂ) * z j'‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) + ckksInvErr P M_y r ℓ E_in <
      (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hz : z j ≠ 0) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s)
        (ckksInv P rlk r ℓ ct_x) j - (z j)⁻¹‖ ≤
      ckksInvErr P M_y r ℓ E_in / P.Δ ℓ + ‖1 - z j‖ ^ (2 ^ r) / ‖z j‖ := by
  have hm := one_le_of_fin_half j
  obtain ⟨v', hv'_ph, hv'_err⟩ := ckksInv_phase_and_error_le P hrlk ct_x v_x z hM_y hph hE_in
  have hnw i : |(v'.coeffs i : ℝ)| < (P.q ℓ : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v' (fun j' => invApprox r (z j'))
      (fun j' => norm_invApprox_le_of_le (fun hr => hM_y hr j')) hv'_err i).trans_lt hnowrap
  have hdec := decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ)
    (castPoly (q := P.q ℓ) s) (ckksInv P rlk r ℓ ct_x) v' (fun j' => invApprox r (z j'))
    hv'_ph hnw hv'_err j
  have hana := norm_invApprox_sub_inv_eq r hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ (invApprox r (z j)) _).trans (by
    rw [hana]
    linarith)

/-! ### 3. Leveled CKKS Homomorphic Division -/

/-- Leveled homomorphic CKKS division of `ct_a` (level `ℓ + 1`) by `ct_b` (level `ℓ + 1 + r`),
outputting level `ℓ`. -/
noncomputable def ckksDiv {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r ℓ : ℕ) (ct_a : Ciphertext (2 ^ m) (P.q (ℓ + 1)))
    (ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  RLWE.materializeCiphertext (mulRescale P rlk ℓ ct_a (ckksInv P rlk r (ℓ + 1) ct_b))

/-- Canonical-embedding `ℓ_∞` error bound for `ckksDiv`. -/
@[expose] noncomputable def ckksDivErr {m : ℕ} (P : LeveledParams m)
    (M_a M_y : ℝ) (r ℓ : ℕ) (E_a E_b : ℝ) : ℝ :=
  mulRescaleErr P ℓ M_a (∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) E_a
    (ckksInvErr P M_y r (ℓ + 1) E_b)

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksDiv` against
`a j * invApprox r (b j)`. Denominator hypotheses are guarded by `r ≠ 0 →`. -/
theorem ckksDiv_phase_and_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s rlk)
    (ct_a : Ciphertext (2 ^ m) (P.q (ℓ + 1)))
    (ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r)))
    (v_a v_b : Negacyclic ℤ (2 ^ m)) (a b : Fin (2 ^ m / 2) → ℂ) {M_a M_y E_a E_b : ℝ}
    (hM_a : ∀ j, ‖a j‖ ≤ M_a)
    (hM_y : r ≠ 0 → ∀ j, ‖1 - b j‖ ≤ M_y)
    (hph_a : ct_a.phase (castPoly (q := P.q (ℓ + 1)) s) = castPoly (q := P.q (ℓ + 1)) v_a)
    (hph_b : r ≠ 0 → ct_b.phase (castPoly (q := P.q (ℓ + 1 + r)) s) =
      castPoly (q := P.q (ℓ + 1 + r)) v_b)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_a j - (P.Δ (ℓ + 1) : ℂ) * a j‖ ≤ E_a)
    (hE_b : r ≠ 0 → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
      (P.Δ (ℓ + 1 + r) : ℂ) * b j‖ ≤ E_b) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksDiv P rlk r ℓ ct_a ct_b).phase (castPoly (q := P.q ℓ) s) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (a j * invApprox r (b j))‖ ≤ ckksDivErr P M_a M_y r ℓ E_a E_b := by
  obtain ⟨v_inv, hph_inv, hE_inv⟩ := ckksInv_phase_and_error_le P (fun _ => hrlk) ct_b v_b b
    hM_y hph_b hE_b
  obtain ⟨v', hv'_ph, hv'_err⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk
    ct_a (ckksInv P rlk r (ℓ + 1) ct_b) v_a v_inv a (fun j => invApprox r (b j))
    hM_a (fun j => norm_invApprox_le_of_le (fun hr => hM_y hr j)) hph_a hph_inv hE_a hE_inv
  exact ⟨v', by simpa only [ckksDiv, RLWE.materializeCiphertext_eq] using hv'_ph, hv'_err⟩

/-- Slotwise decryption error bound for `ckksDiv` against `a j / b j`. Derives `1 ≤ m` internally
from `j`. -/
theorem decrypt_ckksDiv_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s rlk)
    (ct_a : Ciphertext (2 ^ m) (P.q (ℓ + 1)))
    (ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r)))
    (v_a v_b : Negacyclic ℤ (2 ^ m)) (a b : Fin (2 ^ m / 2) → ℂ) {M_a M_y E_a E_b : ℝ}
    (hM_a : ∀ j', ‖a j'‖ ≤ M_a)
    (hM_y : r ≠ 0 → ∀ j', ‖1 - b j'‖ ≤ M_y)
    (hph_a : ct_a.phase (castPoly (q := P.q (ℓ + 1)) s) = castPoly (q := P.q (ℓ + 1)) v_a)
    (hph_b : r ≠ 0 → ct_b.phase (castPoly (q := P.q (ℓ + 1 + r)) s) =
      castPoly (q := P.q (ℓ + 1 + r)) v_b)
    (hE_a : ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_a j' - (P.Δ (ℓ + 1) : ℂ) * a j'‖ ≤ E_a)
    (hE_b : r ≠ 0 → ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_b j' -
      (P.Δ (ℓ + 1 + r) : ℂ) * b j'‖ ≤ E_b)
    (hnowrap : P.Δ ℓ * (M_a * ∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) +
      ckksDivErr P M_a M_y r ℓ E_a E_b < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hb : b j ≠ 0) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s)
        (ckksDiv P rlk r ℓ ct_a ct_b) j - a j / b j‖ ≤
      ckksDivErr P M_a M_y r ℓ E_a E_b / P.Δ ℓ + ‖a j‖ * (‖1 - b j‖ ^ (2 ^ r) / ‖b j‖) := by
  have hm := one_le_of_fin_half j
  obtain ⟨v', hv'_ph, hv'_err⟩ := ckksDiv_phase_and_error_le P hrlk ct_a ct_b v_a v_b a b
    hM_a hM_y hph_a hph_b hE_a hE_b
  have hM_out j' : ‖a j' * invApprox r (b j')‖ ≤ M_a * ∏ i : Fin r, (1 + M_y ^ (2 ^ i.val)) := by
    rw [norm_mul]
    exact mul_le_mul (hM_a j') (norm_invApprox_le_of_le (fun hr => hM_y hr j'))
      (norm_nonneg _) ((norm_nonneg _).trans (hM_a j'))
  have hnw i : |(v'.coeffs i : ℝ)| < (P.q ℓ : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v' (fun j' => a j' * invApprox r (b j'))
      hM_out hv'_err i).trans_lt hnowrap
  have hdec := decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ)
    (castPoly (q := P.q ℓ) s) (ckksDiv P rlk r ℓ ct_a ct_b) v'
    (fun j' => a j' * invApprox r (b j')) hv'_ph hnw hv'_err j
  have hana : ‖a j * invApprox r (b j) - a j / b j‖ =
      ‖a j‖ * (‖1 - b j‖ ^ (2 ^ r) / ‖b j‖) := by
    rw [div_eq_mul_inv, ← mul_sub, norm_mul, norm_invApprox_sub_inv_eq r hb]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (a j * invApprox r (b j)) _).trans (by
    rw [hana]
    linarith)

/-! ### 4. Independent, Boundary, and Convergence Witnesses -/

private noncomputable def witParams : LeveledParams 2 where
  q k := 2 ^ (40 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (40 + 30 * (k + 1)) = (2 : ℝ) ^ (40 + 30 * k) * (2 : ℝ) ^ 30 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 4 + 3 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 1
  secretBound := 1
  freshBound := 4

private theorem witEncode_err_le (ℓ : ℕ) (u : Fin (2 ^ 2 / 2) → ℂ)
    (e : Negacyclic ℤ (2 ^ 2)) (he : ∀ i : Fin (2 ^ 2), |e.coeffs i| ≤ (1 : ℕ))
    (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (m := 2) (by decide) (witParams.Δ ℓ) u + e) j -
      (witParams.Δ ℓ : ℂ) * u j‖ ≤ 6 :=
  (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 2) (by decide) (witParams.Δ ℓ) u e (B := 1)
    (fun i => by exact_mod_cast he i) j).trans (by norm_num)

-- Witness 1 (Homomorphic reciprocal `ckksInv`, `r = 2`): non-constant slots `(1/2, 3/2)`,
-- ternary secret, nonzero KSK and fresh noise (`E_in = 6`), both slots strictly `< 1 / 5`.
private example :
    let P := witParams
    let s_key : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let e_err : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let a_k (k : ℕ) : Negacyclic (ZMod (P.q k)) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (P.q k) (P.ksLen k) := fun k =>
      ⟨fun j => let s' := castPoly (q := P.q k) s_key
        ⟨a_k k, a_k k * s' + (2 ^ (j.val * P.b) : ZMod (P.q k)) • s' ^ 2 + castPoly e_err⟩⟩
    let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else (3 / 2 : ℂ)
    let ct_x := encrypt (castPoly (q := P.q 2) s_key) (a_k 2)
      (encode (m := 2) (by decide) (P.Δ 2) z) e_err
    z ⟨0, by decide⟩ ≠ z ⟨1, by decide⟩ ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
          (ckksInv P rlk 2 0 ct_x) j - (z j)⁻¹‖ < 1 / 5 := by
  intro P s_key e_err a_k rlk z ct_x
  have hs : ∀ i : Fin (2 ^ 2), |s_key.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin (2 ^ 2), |e_err.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hrlk : P.ValidRelinKeys s_key rlk :=
    ⟨hs, fun _ => ⟨fun _ => e_err,
      fun _ => by
        simp only [rlk, Ciphertext.phase]
        ring,
      fun _ => he⟩⟩
  have hM_y j : ‖1 - z j‖ ≤ (1 / 2 : ℝ) := by fin_cases j <;> norm_num [z]
  have hE_le : ckksInvErr P (1 / 2) 2 0 6 < 2 ^ 15 := by
    simp only [ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise, P, witParams]
    norm_num
  have hnowrap : P.Δ 0 * (∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) +
      ckksInvErr P (1 / 2) 2 0 6 < (P.q 0 : ℝ) / 2 := by
    rw [Fin.prod_univ_two]
    simp only [P, witParams] at hE_le ⊢
    norm_num
    linarith
  refine ⟨by norm_num [z], fun j => ?_⟩
  have hz : z j ≠ 0 := by fin_cases j <;> norm_num [z]
  have hdec := decrypt_ckksInv_error_le P (fun _ => hrlk) ct_x _ z (fun _ => hM_y)
    (fun _ => phase_encrypt _ _ _ _) (fun _ => witEncode_err_le 2 z e_err he) hnowrap j hz
  refine hdec.trans_lt ?_
  have hana : ‖1 - z j‖ ^ (2 ^ 2) / ‖z j‖ ≤ 1 / 8 := by fin_cases j <;> norm_num [z]
  simp only [P, witParams] at hE_le ⊢
  linarith

-- Witness 2 (Homomorphic division `ckksDiv`, `r = 2`): non-constant slots with distinct quotients
-- `a / b = (2, 4 / 3)`, both slots strictly `< 1 / 5`.
private example :
    let P := witParams
    let s_key : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let e_err : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let a_k (k : ℕ) : Negacyclic (ZMod (P.q k)) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (P.q k) (P.ksLen k) := fun k =>
      ⟨fun j => let s' := castPoly (q := P.q k) s_key
        ⟨a_k k, a_k k * s' + (2 ^ (j.val * P.b) : ZMod (P.q k)) • s' ^ 2 + castPoly e_err⟩⟩
    let a : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 : ℂ) else (2 : ℂ)
    let b : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else (3 / 2 : ℂ)
    let ct_a := encrypt (castPoly (q := P.q 1) s_key) (a_k 1)
      (encode (m := 2) (by decide) (P.Δ 1) a) e_err
    let ct_b := encrypt (castPoly (q := P.q 3) s_key) (a_k 3)
      (encode (m := 2) (by decide) (P.Δ 3) b) e_err
    a ⟨0, by decide⟩ / b ⟨0, by decide⟩ ≠ a ⟨1, by decide⟩ / b ⟨1, by decide⟩ ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
          (ckksDiv P rlk 2 0 ct_a ct_b) j - a j / b j‖ < 1 / 5 := by
  intro P s_key e_err a_k rlk a b ct_a ct_b
  have hs : ∀ i : Fin (2 ^ 2), |s_key.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin (2 ^ 2), |e_err.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hrlk : P.ValidRelinKeys s_key rlk :=
    ⟨hs, fun _ => ⟨fun _ => e_err,
      fun _ => by
        simp only [rlk, Ciphertext.phase]
        ring,
      fun _ => he⟩⟩
  have hM_a j : ‖a j‖ ≤ (2 : ℝ) := by fin_cases j <;> norm_num [a]
  have hM_y j : ‖1 - b j‖ ≤ (1 / 2 : ℝ) := by fin_cases j <;> norm_num [b]
  have hE_le : ckksDivErr P 2 (1 / 2) 2 0 6 6 < 2 ^ 15 := by
    simp only [ckksDivErr, ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise,
      Fin.prod_univ_two, P, witParams]
    norm_num
  have hnowrap : P.Δ 0 * (2 * ∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) +
      ckksDivErr P 2 (1 / 2) 2 0 6 6 < (P.q 0 : ℝ) / 2 := by
    rw [Fin.prod_univ_two]
    simp only [P, witParams] at hE_le ⊢
    norm_num
    linarith
  refine ⟨by norm_num [a, b], fun j => ?_⟩
  have hb : b j ≠ 0 := by fin_cases j <;> norm_num [b]
  have hdec := decrypt_ckksDiv_error_le P hrlk ct_a ct_b _ _ a b hM_a (fun _ => hM_y)
    (phase_encrypt _ _ _ _) (fun _ => phase_encrypt _ _ _ _)
    (witEncode_err_le 1 a e_err he) (fun _ => witEncode_err_le 3 b e_err he) hnowrap j hb
  refine hdec.trans_lt ?_
  have hana : ‖a j‖ * (‖1 - b j‖ ^ (2 ^ 2) / ‖b j‖) ≤ 1 / 8 := by fin_cases j <;> norm_num [a, b]
  simp only [P, witParams] at hE_le ⊢
  linarith

-- Witness 3 (`r = 0` boundary): universally quantified over all `rlk` and `ct_x`, requiring no
-- key-validity, domain-radius, or input-phase hypotheses.
private example (rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (witParams.q k) (witParams.ksLen k))
    (s_key : Negacyclic ℤ (2 ^ 2)) (ct_x : Ciphertext (2 ^ 2) (witParams.q 0))
    (j : Fin (2 ^ 2 / 2)) :
    (∃ v' : Negacyclic ℤ (2 ^ 2),
      (ckksInv witParams rlk 0 0 ct_x).phase (castPoly (q := witParams.q 0) s_key) =
        castPoly (q := witParams.q 0) v' ∧
      ∀ j', ‖embedInt (pow_ne_zero 2 two_ne_zero) v' j' - (witParams.Δ 0 : ℂ) * 1‖ ≤ 1 / 2) ∧
    ‖decrypt (pow_ne_zero 2 two_ne_zero) (witParams.Δ 0) (castPoly (q := witParams.q 0) s_key)
        (ckksInv witParams rlk 0 0 ct_x) j - (1 : ℂ)⁻¹‖ ≤ (1 / 2) / witParams.Δ 0 := by
  refine ⟨ckksInv_phase_and_error_le witParams (M_y := 0) (E_in := 0) (fun h => absurd rfl h) ct_x 0
    (fun _ => 1) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h), ?_⟩
  have hdec := decrypt_ckksInv_error_le witParams (s := s_key) (rlk := rlk)
    (fun h => absurd rfl h) ct_x 0 (fun _ => 1) (M_y := 0) (E_in := 0)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (by
      simp [ckksInvErr, witParams]
      norm_num) j one_ne_zero
  simpa only [ckksInvErr, sub_self, norm_zero, pow_zero, zero_pow (by decide : (1 : ℕ) ≠ 0),
    zero_div, add_zero] using hdec

-- Witness 4 (Domain boundary / failure of convergence vs strict quadratic convergence):
-- at `z = 2` (`‖1 - z‖ = 1`), `invApprox r 2 = 0 ≠ 2⁻¹` for `r = 1, 2`, whereas at `z = 3 / 2`
-- (`‖1 - z‖ = 1 / 2`), depth `r = 2` is strictly closer to `(3 / 2)⁻¹` than depth `r = 1`.
private example :
    invApprox 1 (2 : ℂ) = 0 ∧ invApprox 2 (2 : ℂ) = 0 ∧ invApprox 2 (2 : ℂ) ≠ (2 : ℂ)⁻¹ ∧
      ‖invApprox 2 (3 / 2 : ℂ) - (3 / 2 : ℂ)⁻¹‖ < ‖invApprox 1 (3 / 2 : ℂ) - (3 / 2 : ℂ)⁻¹‖ := by
  have h1 : invApprox 1 (2 : ℂ) = 0 := by
    simp only [invApprox_succ, invApprox_zero]
    norm_num
  have h2 : invApprox 2 (2 : ℂ) = 0 := by
    rw [invApprox_succ, h1]
    norm_num
  refine ⟨h1, h2, by
    rw [h2]
    norm_num, ?_⟩
  rw [norm_invApprox_sub_inv_eq 2 (by norm_num : (3 / 2 : ℂ) ≠ 0),
    norm_invApprox_sub_inv_eq 1 (by norm_num : (3 / 2 : ℂ) ≠ 0)]
  norm_num

end Cslib.Crypto.RLWE.CKKS
