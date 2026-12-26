/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpApprox
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.InverseApprox
public import CslibFrontier.Crypto.Computational.RLWE.TotalSums
public import CslibFrontier.Foundations.Analysis.Softmax
public import CslibFrontier.Init

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphic Leveled CKKS Softmax

Composes `ckksExp`
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpApprox.lean`),
`totalSumsCt` (`CslibFrontier/Crypto/Computational/RLWE/BSGS.lean`, with
`ckksTotalSums_phase_and_error_le` in `CslibFrontier/Crypto/Computational/RLWE/TotalSums.lean`),
`ckksDropLevels` (`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`), and
`ckksDiv` (`CslibFrontier/Crypto/Computational/RLWE/CKKS/InverseApprox.lean`) into a leveled
homomorphic CKKS softmax evaluation with shift invariance (background: [CheonKimKimSong2017]):

1. **Analytic softmax approximation** (`softmaxApprox`, `abs_softmaxApprox_sub_softmax_le`):
   reuses the shared unscaled real softmax (`Cslib.ForMathlib.softmax` in
   `CslibFrontier/Foundations/Analysis/Softmax.lean`, together with `softmax_pos`,
   `softmax_apply_le_one`, and `softmax_sub_const`), and bounds the composed
   approximation `expApprox r_exp (x j) * invApprox r_inv (∑ i, expApprox r_exp (x i))` with no
   upper cap on `x` and no `|1 - S| ≤ 1 / 2` cap.
2. **Leveled homomorphic softmax** (`ckksSoftmaxErr`, `ckksSoftmax`,
   `ckksSoftmax_phase_and_error_le`, `decrypt_ckksSoftmax_error_le`): subtracts a public real shift
   `c` at level `ℓ + 1 + r_inv + r_exp + 1`, evaluates `ckksExp` to level `ℓ_sum := ℓ + 1 + r_inv`,
   sums all `2 ^ m / 2` complex slots with `totalSumsCt`, drops the numerator `r_inv` levels via
   `ckksDropLevels`, and evaluates `ckksDiv` to level `ℓ`.

## Scope

* All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on real slot vectors
  `Fin (2 ^ m / 2) → ℝ`. The convergence condition for `invApprox` applies to the approximate
  denominator `S_app = ∑ i, expApprox r_exp (x i - c)`: whenever every shifted logit satisfies
  `-(2 ^ r_exp : ℝ) ≤ x i - c`, `expApprox r_exp (x i - c) ≤ Real.exp (x i - c)` transfers the
  exact upper bound `S_app ≤ ∑ i, Real.exp (x i - c)` (so choosing `c` with
  `∑ i, Real.exp (x i - c) < 2` keeps `S_app < 2`), and at least one strict inequality
  `-(2 ^ r_exp : ℝ) < x i - c` gives `0 < S_app` (hence `|1 - S_app| < 1`). If all shifted logits
  equal `-(2 ^ r_exp : ℝ)` (e.g., two zero logits at `r_exp = 0, c = 1`), then `S_app = 0` and
  `|1 - S_app| = 1`, meeting `hlow` with equality; `abs_softmaxApprox_sub_softmax_le` and
  `decrypt_ckksSoftmax_error_le` still apply. Exact shift invariance leaves the target `softmax x`
  unchanged without consuming an extra multiplication level.
* `ckksSoftmax` is kept unexposed (matching `ckksExp`, `ckksInv`, and `ckksDiv`), while
  `ckksSoftmaxErr` is `@[expose]` (reusing `ckksTotalSumsErr` from
  `CslibFrontier/Crypto/Computational/RLWE/TotalSums.lean` and `dropLevelsErr` from
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`) so ordinary `module` clients can
  unfold and verify concrete noise budgets.
* On `ckksSoftmax_phase_and_error_le` and `decrypt_ckksSoftmax_error_le`, the rotation-key and
  denominator-radius premises (`rotKeys` validity and `|1 - S_app| ≤ M_y`) are guarded by
  `r_inv ≠ 0 →` because `ckksDiv` ignores its denominator ciphertext at `r_inv = 0`; the
  relinearization-key hypothesis `P.ValidRelinKeys s_key rlk` is always used by the outer
  multiplication in `ckksDiv` (and already supplies the secret-key bound).
  `ckksSoftmax_phase_and_error_le` holds for all `m : ℕ` (at `m = 0`, `totalSumsCt` is the
  identity via `totalSumsCt_zero` and all slot bounds are vacuous), and
  `decrypt_ckksSoftmax_error_le` derives `1 ≤ m` internally from `j : Fin (2 ^ m / 2)`.
* Probabilistic tail bounds, optimal shift selection, and multi-batch matrix softmax are out of
  scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.softmaxApprox`: real composition of `expApprox r_exp` and
  `invApprox r_inv`.
* `Cslib.Crypto.RLWE.CKKS.ckksSoftmaxErr`: `@[expose]` canonical-embedding `ℓ_∞` error bound for
  `ckksSoftmax`.
* `Cslib.Crypto.RLWE.CKKS.ckksSoftmax`: leveled homomorphic CKKS softmax from level
  `ℓ + 1 + r_inv + r_exp + 1` to level `ℓ`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.abs_softmaxApprox_sub_softmax_le`: analytic error bound for
  `softmaxApprox` against `Cslib.ForMathlib.softmax`.
* `Cslib.Crypto.RLWE.CKKS.ckksSoftmax_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSoftmax_error_le`: phase, canonical-embedding, and decryption
  error bounds for `ckksSoftmax` against `Cslib.ForMathlib.softmax x j`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  pp. 409--437, Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE
open Cslib.ForMathlib (softmax softmax_pos softmax_apply_le_one softmax_sub_const)

/-! ### 1. Analytic Softmax Approximation Bound -/

/-- Real composition of `expApprox r_exp` and `invApprox r_inv` approximating `softmax`. -/
@[expose] noncomputable def softmaxApprox {n : ℕ} (r_exp r_inv : ℕ) (x : Fin n → ℝ) (j : Fin n) :
    ℝ :=
  expApprox r_exp (x j) * invApprox r_inv (∑ i : Fin n, expApprox r_exp (x i))

/-- Analytic error bound for `softmaxApprox r_exp r_inv x j` against `softmax x j`: holds for
all `r_exp, r_inv : ℕ` and all `x` with `-(2 ^ r_exp : ℝ) ≤ x i`, with no upper cap on `x` and no
domain cap on `∑ i, expApprox r_exp (x i)`. -/
theorem abs_softmaxApprox_sub_softmax_le {n r_exp r_inv : ℕ} (x : Fin n → ℝ) (j : Fin n)
    (hlow : ∀ i : Fin n, -(2 ^ r_exp : ℝ) ≤ x i) :
    |softmaxApprox r_exp r_inv x j - softmax x j| ≤
      expApprox r_exp (x j) *
          (|1 - ∑ i : Fin n, expApprox r_exp (x i)| ^ (2 ^ r_inv) /
            ∑ i : Fin n, expApprox r_exp (x i)) +
        (∑ i : Fin n, (x i ^ 2 / 2 ^ r_exp) * Real.exp (x i)) /
          ∑ i : Fin n, Real.exp (x i) := by
  set ej := expApprox r_exp (x j)
  set Ej := Real.exp (x j)
  set Sa := ∑ i : Fin n, expApprox r_exp (x i)
  set S := ∑ i : Fin n, Real.exp (x i)
  have h2 : (0 : ℝ) < 2 ^ r_exp := by positivity
  have he_nn (i : Fin n) : 0 ≤ expApprox r_exp (x i) := expApprox_nonneg (hlow i)
  have hS : 0 < S := Finset.sum_pos (fun i _ => Real.exp_pos (x i)) ⟨j, Finset.mem_univ j⟩
  rcases (show 0 ≤ Sa from Finset.sum_nonneg fun i _ => he_nn i).eq_or_lt with hSa0 | hSa
  · have hzero (i : Fin n) : expApprox r_exp (x i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => he_nn k).mp hSa0.symm i (Finset.mem_univ i)
    have hcoeff (i : Fin n) : x i ^ 2 / 2 ^ r_exp = (2 : ℝ) ^ r_exp := by
      have hbase : 1 + x i / 2 ^ r_exp = 0 := eq_zero_of_pow_eq_zero (hzero i)
      have hxi : x i = -(2 ^ r_exp : ℝ) := by
        field_simp [h2.ne'] at hbase
        linarith
      rw [hxi]
      field_simp [h2.ne']
    have hnum : (∑ i : Fin n, (x i ^ 2 / 2 ^ r_exp) * Real.exp (x i)) / S = (2 : ℝ) ^ r_exp := by
      simp only [hcoeff, ← Finset.mul_sum]
      exact mul_div_cancel_right₀ _ hS.ne'
    simp only [softmaxApprox, ej, hzero j, zero_mul, zero_sub, abs_neg,
      abs_of_pos (softmax_pos x j), zero_add, hnum]
    exact (softmax_apply_le_one x j).trans (one_le_pow₀ (by norm_num))
  · have hinv : |ej * invApprox r_inv Sa - ej / Sa| = ej * (|1 - Sa| ^ (2 ^ r_inv) / Sa) := by
      rw [div_eq_mul_inv, ← mul_sub, abs_mul, abs_of_nonneg (he_nn j), ← Real.norm_eq_abs,
        norm_invApprox_sub_inv_eq r_inv hSa.ne', Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hSa]
    have hterm (i : Fin n) := exp_sub_expApprox_bounds (hlow i)
    have hdiff_eq : S - Sa = ∑ i : Fin n, (Real.exp (x i) - expApprox r_exp (x i)) :=
      (Finset.sum_sub_distrib _ _).symm
    have hdiff_nn : 0 ≤ S - Sa := hdiff_eq ▸ Finset.sum_nonneg fun i _ => (hterm i).1
    have hdiff_le : S - Sa ≤ ∑ i : Fin n, (x i ^ 2 / 2 ^ r_exp) * Real.exp (x i) :=
      hdiff_eq ▸ Finset.sum_le_sum fun i _ => (hterm i).2
    have hrat : |ej / Sa - Ej / S| ≤ (S - Sa) / S := by
      have hrewrite : ej / Sa - Ej / S = (ej * (S - Sa) - (Ej - ej) * Sa) / (Sa * S) := by
        field_simp [hSa.ne', hS.ne']
        ring
      rw [hrewrite, abs_div, abs_of_pos (mul_pos hSa hS),
        show (S - Sa) / S = ((S - Sa) * Sa) / (Sa * S) by field_simp [hSa.ne', hS.ne']]
      refine div_le_div_of_nonneg_right (abs_le.mpr ?_) (mul_pos hSa hS).le
      have hA1 : ej * (S - Sa) ≤ (S - Sa) * Sa := mul_comm Sa (S - Sa) ▸
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ => he_nn i) (Finset.mem_univ j)) hdiff_nn
      have hB1 : (Ej - ej) * Sa ≤ (S - Sa) * Sa := mul_le_mul_of_nonneg_right
        (hdiff_eq ▸ Finset.single_le_sum (fun i _ => (hterm i).1) (Finset.mem_univ j)) hSa.le
      constructor <;> nlinarith [he_nn j, (hterm j).1, hdiff_nn, hSa.le]
    exact (abs_sub_le (softmaxApprox r_exp r_inv x j) (ej / Sa) (softmax x j)).trans
      (add_le_add hinv.le (hrat.trans (div_le_div_of_nonneg_right hdiff_le hS.le)))

/-! ### 2. Leveled Homomorphic CKKS Softmax -/

/-- Canonical-embedding `ℓ_∞` error bound for `ckksSoftmax` from input shift bound `B`, denominator
radius `M_y`, and input error `E_in`. -/
@[expose] noncomputable def ckksSoftmaxErr {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv ℓ : ℕ) (B M_y E_in : ℝ) : ℝ :=
  let ℓ_sum := ℓ + 1 + r_inv
  let E_e := ckksExpErr P r_exp ℓ_sum B (E_in + 1 / 2)
  let E_a := dropLevelsErr P (Real.exp B) r_inv (ℓ + 1) E_e
  let E_b := ckksTotalSumsErr m (m - 1) P.b (P.ksLen ℓ_sum) P.kskBound E_e
  ckksDivErr P (Real.exp B) M_y r_inv ℓ E_a E_b

/-- Leveled homomorphic CKKS softmax with public real shift `c`: subtracts `ckksScalar` of `c` at
level `ℓ + 1 + r_inv + r_exp + 1`, evaluates `ckksExp` to level `ℓ_sum := ℓ + 1 + r_inv`, sums all
`2 ^ m / 2` complex slots via `totalSumsCt`, drops the numerator `r_inv` levels via
`ckksDropLevels`, and computes `ckksDiv` to level `ℓ`. -/
noncomputable def ckksSoftmax {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp r_inv ℓ : ℕ)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1 + r_inv)) (P.ksLen (ℓ + 1 + r_inv)))
    (c : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + r_exp + 1))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  let ℓ_sum := ℓ + 1 + r_inv
  let ct_shifted := ct_x - ckksScalar P (ℓ_sum + r_exp + 1) c
  let ct_e := ckksExp P rlk r_exp ℓ_sum ct_shifted
  let ct_s := totalSumsCt P.b (P.ksLen ℓ_sum) rotKeys ct_e
  ckksDiv P rlk r_inv ℓ (ckksDropLevels P r_inv (ℓ + 1) ct_e) ct_s

private theorem ckksSoftmax_exp_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk) (c : ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + r_exp + 1)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B E_in : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) s_key) =
      castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) v_x)
    (hE_in : ∀ i, ‖embedInt (pow_ne_zero m two_ne_zero) v_x i -
      (P.Δ (ℓ + 1 + r_inv + r_exp + 1) : ℂ) * (x i : ℂ)‖ ≤ E_in) :
    let ℓ_sum := ℓ + 1 + r_inv
    let ct_e := ckksExp P rlk r_exp ℓ_sum (ct_x - ckksScalar P (ℓ_sum + r_exp + 1) c)
    ∃ v_e : Negacyclic ℤ (2 ^ m),
      ct_e.phase (castPoly (q := P.q ℓ_sum) s_key) = castPoly (q := P.q ℓ_sum) v_e ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_e j -
        (P.Δ ℓ_sum : ℂ) * (expApprox r_exp (x j - c) : ℂ)‖ ≤
        ckksExpErr P r_exp ℓ_sum B (E_in + 1 / 2) := by
  let ℓ_sum := ℓ + 1 + r_inv
  obtain ⟨v_c, hph_c, hE_c⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ_sum + r_exp + 1) s_key c
  have hph_sh : (ct_x - ckksScalar P (ℓ_sum + r_exp + 1) c).phase
      (castPoly (q := P.q (ℓ_sum + r_exp + 1)) s_key) =
      castPoly (q := P.q (ℓ_sum + r_exp + 1)) (v_x - v_c) := by
    rw [Ciphertext.phase_sub, hph, hph_c, map_sub]
  have hE_sh j : ‖embedInt (pow_ne_zero m two_ne_zero) (v_x - v_c) j -
      (P.Δ (ℓ_sum + r_exp + 1) : ℂ) * ((x j - c : ℝ) : ℂ)‖ ≤ E_in + 1 / 2 := by
    rw [map_sub, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hE_in j) (hE_c j))
  exact ckksExp_phase_and_error_le P s_key rlk r_exp ℓ_sum (fun _ => hrlk.secret_le)
    (fun _ => hrlk) _ (v_x - v_c) (fun i => x i - c) hph_sh hx hE_sh

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksSoftmax` against
`softmaxApprox r_exp r_inv (fun i => x i - c) j`. Holds for all `m : ℕ`; rotation-key hypotheses
are guarded by `r_inv ≠ 0 →` and the denominator-radius hypothesis by `m ≠ 0 → r_inv ≠ 0 →`. -/
theorem ckksSoftmax_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1 + r_inv)) (P.ksLen (ℓ + 1 + r_inv)))
    (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + 1 + r_inv)) → Negacyclic ℤ (2 ^ m))
    (hrot : r_inv ≠ 0 → ∀ r : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key))
        (rotKeys r) (e_rot r))
    (he_rot : r_inv ≠ 0 → ∀ r j i, |(e_rot r j).coeffs i| ≤ P.kskBound)
    (c : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + r_exp + 1)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hM_y : m ≠ 0 → r_inv ≠ 0 → |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ≤ M_y)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) s_key) =
      castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) v_x)
    (hE_in : ∀ i, ‖embedInt (pow_ne_zero m two_ne_zero) v_x i -
      (P.Δ (ℓ + 1 + r_inv + r_exp + 1) : ℂ) * (x i : ℂ)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (softmaxApprox r_exp r_inv (fun i => x i - c) j : ℂ)‖ ≤
        ckksSoftmaxErr P r_exp r_inv ℓ B M_y E_in := by
  let ℓ_sum := ℓ + 1 + r_inv
  let ct_e := ckksExp P rlk r_exp ℓ_sum (ct_x - ckksScalar P (ℓ_sum + r_exp + 1) c)
  obtain ⟨v_e, hph_e, hE_e⟩ := ckksSoftmax_exp_phase_and_error_le P hrlk c ct_x v_x x hx hph hE_in
  have hM_e j : |expApprox r_exp (x j - c)| ≤ Real.exp B := abs_expApprox_le_exp_of_abs_le (hx j)
  obtain ⟨v_a, hph_a, hE_a⟩ := ckksDropLevels_phase_and_error_le P r_inv (ℓ + 1)
    (fun _ => hrlk.secret_le) ct_e v_e (fun j => expApprox r_exp (x j - c))
    (fun _ => hM_e) hph_e hE_e
  have hM_aC j : ‖(expApprox r_exp (x j - c) : ℂ)‖ ≤ Real.exp B := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM_e j
  by_cases hr : r_inv = 0
  · obtain ⟨v', hph', hE'⟩ := ckksDiv_phase_and_error_le P hrlk
      (ckksDropLevels P r_inv (ℓ + 1) ct_e) _ v_a 0
      (fun j => (expApprox r_exp (x j - c) : ℂ))
      (fun _ => ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ))
      hM_aC (fun h => absurd hr h) hph_a (fun h => absurd hr h) hE_a (fun h => absurd hr h)
    exact ⟨v', hph', fun j => by
      simpa only [softmaxApprox, ckksSoftmaxErr, Complex.ofReal_mul, hr, invApprox_zero,
        Complex.ofReal_one] using hE' j⟩
  · by_cases hm0 : m = 0
    · subst hm0
      have hph_s : (totalSumsCt P.b (P.ksLen ℓ_sum) rotKeys ct_e).phase (castPoly s_key) =
          castPoly v_e := by
        simpa only [Nat.zero_sub, totalSumsCt_zero] using hph_e
      obtain ⟨v', hph', _⟩ := ckksDiv_phase_and_error_le (M_y := M_y) (E_b := 0) P hrlk
        (ckksDropLevels P r_inv (ℓ + 1) ct_e) (totalSumsCt P.b (P.ksLen ℓ_sum) rotKeys ct_e)
        v_a v_e (fun j => (expApprox r_exp (x j - c) : ℂ))
        (fun _ => ((∑ i : Fin (2 ^ 0 / 2), expApprox r_exp (x i - c) : ℝ) : ℂ))
        hM_aC (fun _ j => Fin.elim0 j) hph_a (fun _ => hph_s) hE_a (fun _ j => Fin.elim0 j)
      exact ⟨v', hph', fun j => Fin.elim0 j⟩
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨v_s, hph_s, hE_s⟩ := ckksTotalSums_phase_and_error_le hm P.b (P.ksLen ℓ_sum)
        P.kskBound (fun _ => P.q_pos ℓ_sum) (fun _ => P.q_le_gadget ℓ_sum) (castPoly s_key)
        rotKeys e_rot (hrot hr) (he_rot hr) _ v_e (fun i => (expApprox r_exp (x i - c) : ℂ))
        hph_e hE_e
      have hE_s' j : ‖embedInt (pow_ne_zero m two_ne_zero) v_s j -
          (P.Δ ℓ_sum : ℂ) * ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ)‖ ≤
          ckksTotalSumsErr m (m - 1) P.b (P.ksLen ℓ_sum) P.kskBound
            (ckksExpErr P r_exp ℓ_sum B (E_in + 1 / 2)) := by
        have hsum : (∑ r : Fin (2 ^ (m - 1)),
              (expApprox r_exp (x ⟨(j.val + r.val) % (2 ^ m / 2),
                Nat.mod_lt _ (halfDim_pos hm)⟩ - c) : ℂ)) =
            ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ) := by
          simpa only [Complex.ofReal_sum] using
            sum_rot_eq_sum hm (fun i => (expApprox r_exp (x i - c) : ℂ)) j
        simpa only [hsum] using hE_s j
      have hM_yC (_ : r_inv ≠ 0) (_ : Fin (2 ^ m / 2)) :
          ‖1 - ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ)‖ ≤ M_y := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hM_y hm0 hr
      obtain ⟨v', hph', hE'⟩ := ckksDiv_phase_and_error_le P hrlk
        (ckksDropLevels P r_inv (ℓ + 1) _) _ v_a v_s
        (fun j => (expApprox r_exp (x j - c) : ℂ))
        (fun _ => ((∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c) : ℝ) : ℂ))
        hM_aC hM_yC hph_a (fun _ => hph_s) hE_a (fun _ => hE_s')
      exact ⟨v', hph', fun j => by
        simpa only [softmaxApprox, invApprox, ckksSoftmaxErr, Complex.ofReal_mul,
          Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_pow] using hE' j⟩

/-- End-to-end slotwise decryption error bound for `ckksSoftmax` against `softmax x j`, combining
tracked homomorphic error (`ckksSoftmaxErr / P.Δ ℓ`), product-form reciprocal error, and
repeated-squaring exponential error (using exact shift invariance `softmax_sub_const`). Derives
`1 ≤ m` internally from `j`, and guards rotation-key and denominator-radius hypotheses by
`r_inv ≠ 0 →`. -/
theorem decrypt_ckksSoftmax_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1 + r_inv)) (P.ksLen (ℓ + 1 + r_inv)))
    (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + 1 + r_inv)) → Negacyclic ℤ (2 ^ m))
    (hrot : r_inv ≠ 0 → ∀ r : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key))
        (rotKeys r) (e_rot r))
    (he_rot : r_inv ≠ 0 → ∀ r j i, |(e_rot r j).coeffs i| ≤ P.kskBound)
    (c : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r_inv + r_exp + 1)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hlow : ∀ i, -(2 ^ r_exp : ℝ) ≤ x i - c)
    (hM_y : r_inv ≠ 0 → |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ≤ M_y)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) s_key) =
      castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) v_x)
    (hE_in : ∀ i, ‖embedInt (pow_ne_zero m two_ne_zero) v_x i -
      (P.Δ (ℓ + 1 + r_inv + r_exp + 1) : ℂ) * (x i : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c ct_x) j - (softmax x j : ℂ)‖ ≤
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y E_in / P.Δ ℓ +
        expApprox r_exp (x j - c) *
          (|1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)) +
        (∑ i : Fin (2 ^ m / 2), ((x i - c) ^ 2 / 2 ^ r_exp) * Real.exp (x i - c)) /
          ∑ i : Fin (2 ^ m / 2), Real.exp (x i - c) := by
  have hm := one_le_of_fin_half j
  obtain ⟨v', hph', hE'⟩ := ckksSoftmax_phase_and_error_le P hrlk rotKeys e_rot hrot he_rot
    c ct_x v_x x hx (fun _ => hM_y) hph hE_in
  have hM_out j' : ‖(softmaxApprox r_exp r_inv (fun i => x i - c) j' : ℂ)‖ ≤
      Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, softmaxApprox, abs_mul]
    have h1 := abs_expApprox_le_exp_of_abs_le (r := r_exp) (hx j')
    have h2 : |invApprox r_inv (∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c))| ≤
        ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) := by
      simpa only [Real.norm_eq_abs] using
        norm_invApprox_le_of_le (K := ℝ) (r := r_inv)
          (z := ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c))
          (fun hr => by simpa only [Real.norm_eq_abs] using hM_y hr)
    exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos B).le
  have hnw i : |(v'.coeffs i : ℝ)| < (P.q ℓ : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v'
      (fun j' => (softmaxApprox r_exp r_inv (fun i => x i - c) j' : ℂ)) hM_out hE' i).trans_lt
      hnowrap
  have hdec := decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ)
    (castPoly (q := P.q ℓ) s_key) _ v' _ hph' hnw hE' j
  have hana := abs_softmaxApprox_sub_softmax_le (r_exp := r_exp) (r_inv := r_inv)
    (fun i => x i - c) j hlow
  rw [softmax_sub_const x c j] at hana
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (softmaxApprox r_exp r_inv (fun i => x i - c) j : ℂ) _).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-! ### 3. Shift-Invariance and Boundary Witnesses -/

-- Witness 1 (Shift invariance and necessity of shifting): subtracting `1` preserves `softmax`
-- exactly on `x = (0, 1)`, whereas without shifting on `y = (1, 1)` at `r_exp = 1, r_inv = 1`,
-- `softmaxApprox` turns negative (`-45 / 8 < 0`) and diverges from `softmax y 0 = 1 / 2`.
private example :
    let x : Fin 2 → ℝ := fun j => if j.val = 0 then 0 else 1
    let y : Fin 2 → ℝ := fun _ => 1
    (∀ j : Fin 2, softmax (fun i => x i - 1) j = softmax x j) ∧
      softmaxApprox 1 1 y 0 < 0 ∧ softmaxApprox 1 1 y 0 ≠ softmax y 0 := by
  intro x y
  have hneg : softmaxApprox 1 1 y 0 < 0 := by
    simp only [softmaxApprox, expApprox, invApprox, Fin.sum_univ_two, Fin.prod_univ_one, y]
    norm_num
  exact ⟨fun j => softmax_sub_const x 1 j, hneg, by linarith [softmax_pos y 0]⟩

-- Witness 2 (`Sa = 0` boundary): two zero logits with `r_exp = 0` and shift `c = 1` have exact
-- shifted sum `2 / exp 1 ∈ (0, 2)` yet meet `hlow` with equality (`x i - c = -1 = -(2 ^ 0)`), so
-- `Sa = 0` and `|1 - Sa| = 1`, while `abs_softmaxApprox_sub_softmax_le` holds for every `r_inv`.
private example (r_inv : ℕ) :
    let x : Fin 2 → ℝ := fun _ => 0
    let xs : Fin 2 → ℝ := fun i => x i - 1
    let Sa := ∑ i : Fin 2, expApprox 0 (xs i)
    0 < ∑ i : Fin 2, Real.exp (xs i) ∧ ∑ i : Fin 2, Real.exp (xs i) < 2 ∧
      Sa = 0 ∧ |1 - Sa| = 1 ∧
      |softmaxApprox 0 r_inv xs 0 - softmax x 0| ≤
        expApprox 0 (xs 0) * (|1 - Sa| ^ (2 ^ r_inv) / Sa) +
          (∑ i : Fin 2, (xs i ^ 2 / 2 ^ 0) * Real.exp (xs i)) /
            ∑ i : Fin 2, Real.exp (xs i) := by
  intro x xs Sa
  have hS_eq : ∑ i : Fin 2, Real.exp (xs i) = 2 / Real.exp 1 := by
    simp only [Fin.sum_univ_two, xs, x, zero_sub, Real.exp_neg, div_eq_mul_inv]
    ring
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hS_pos : 0 < ∑ i : Fin 2, Real.exp (xs i) := hS_eq ▸ by positivity
  have hS_lt : ∑ i : Fin 2, Real.exp (xs i) < 2 := by
    rw [hS_eq, div_lt_iff₀ (Real.exp_pos 1)]
    linarith
  have hlow (i : Fin 2) : -(2 ^ 0 : ℝ) ≤ xs i := by norm_num [xs, x]
  have hSa : Sa = 0 := by norm_num [Sa, Fin.sum_univ_two, expApprox, xs, x]
  have hSa1 : |1 - Sa| = 1 := by
    rw [hSa]
    norm_num
  have hana := abs_softmaxApprox_sub_softmax_le (r_exp := 0) (r_inv := r_inv) xs 0 hlow
  rw [softmax_sub_const x 1 0] at hana
  exact ⟨hS_pos, hS_lt, hSa, hSa1, hana⟩

end Cslib.Crypto.RLWE.CKKS
