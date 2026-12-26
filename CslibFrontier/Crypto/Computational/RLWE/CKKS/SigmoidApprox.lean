/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpApprox
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.InverseApprox
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphic CKKS Sigmoid, Tanh, and SiLU Approximations

Defines and analyzes slotwise scaled-reciprocal polynomial approximations of `Real.sigmoid`,
`Real.tanh`, and `silu` (`x ↦ x * Real.sigmoid x`), together with their rotation-free leveled
homomorphic CKKS evaluators built directly on `ckksExp`, `ckksInv`, `ckksScalar`,
`ckksLinCombRescale`, `ckksDropLevels`, and `mulRescale` (background:
[CheonKimKimSong2017, CheonHanKimKimSong2018]):

1. **Exact activations and analytic approximations** (`silu`, `tanh_eq_two_mul_sigmoid_sub_one`,
   `sigmoidApprox`, `tanhApprox`, `siluApprox`, `abs_sigmoidApprox_sub_sigmoid_le`,
   `abs_tanhApprox_sub_tanh_le`, `abs_siluApprox_sub_silu_le`): reuses Mathlib's `Real.sigmoid`
   directly and approximates `Real.sigmoid x = (1 + Real.exp (-x))⁻¹` by
   `c * invApprox r_inv (c * (1 + expApprox r_exp (-x)))`, then lifts to `tanh` via
   `2 * sigmoid (2 * x) - 1` and to `silu` via `x * sigmoid x`. Whenever `x ≤ 2 ^ r_exp` (or
   `2 * x ≤ 2 ^ r_exp` for `tanh`), `expApprox_nonneg` ensures `1 + expApprox r_exp (-x) ≥ 1 > 0`
   (respectively at `-2 * x`) unconditionally, and the approximation error bound holds for every
   `c : ℝ` (including `c = 0` and `c < 0`).
2. **Leveled homomorphic CKKS evaluators** (`ckksSigmoid`, `ckksTanh`, `ckksSilu`,
   `ckksScaledSigmoidErr`, `ckksSigmoidErr`, `ckksTanhErr`, `ckksSiluErr`,
   `ckksSigmoid_phase_and_error_le`, `decrypt_ckksSigmoid_error_le`,
   `ckksTanh_phase_and_error_le`, `decrypt_ckksTanh_error_le`,
   `ckksSilu_phase_and_error_le`, `decrypt_ckksSilu_error_le`): `ckksSigmoid` and `ckksTanh` accept
   inputs at level `ℓ + r_exp + r_inv + 3` (consuming `r_exp + 1` levels for `ckksExp`, `1` for
   scaling by `c`, `r_inv` levels—executing `2 * r_inv - 1` `mulRescale` calls, two parallel calls
   per nonfinal level—for `ckksInv`, and `1` for the outer scalar rescale when `r_inv ≠ 0`, while
   short-circuiting to zero rescales at `r_inv = 0`), while `ckksSilu` accepts inputs at level
   `ℓ + r_exp + r_inv + 4` (adding one `mulRescale` with `ckksDropLevels` of the input). Every
   intermediate and output ciphertext is materialized via `RLWE.materializeCiphertext`.

## Scope

* `Real.sigmoid` and `Real.sigmoid_def` are reused directly from
  `Mathlib.Analysis.SpecialFunctions.Sigmoid` rather than redefined.
* All homomorphic bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on real
  slots `Fin (2 ^ m / 2) → ℝ`, using zero rotation keys and only `LeveledParams.ValidRelinKeys`.
  The shared `ckksScaledSigmoid` evaluator short-circuits `r_inv = 0` directly to `ckksScalar`, so
  on `ckksSigmoid` and `ckksTanh` all key, input-phase, slot-bound, input-error, and reciprocal-
  radius hypotheses are guarded by `r_inv ≠ 0 →` (and no separate secret-key bound is needed, since
  `ValidRelinKeys.secret_le` supplies it when `r_inv ≠ 0`). On `ckksSilu`, the outer `mulRescale`
  always executes, so only `hM_y` is guarded by `r_inv ≠ 0 →`. Phase theorems need no `1 ≤ m`
  premise; decryption theorems derive `1 ≤ m` internally from `j : Fin (2 ^ m / 2)`.
* Intermediate exponential magnitudes in `ckksScaledSigmoidErr` are bounded by the purely rational
  quantity `1 + expApprox r_exp B` (strictly tighter than `1 + Real.exp B` for `B > 0`), keeping
  all exposed error recurrences evaluable by rational arithmetic.
* `ckksSigmoid`, `ckksTanh`, and `ckksSilu` are kept unexposed (matching `ckksExp` and `ckksInv`),
  while the analytic functions and error recurrences `ckksScaledSigmoidErr`, `ckksSigmoidErr`,
  `ckksTanhErr`, and `ckksSiluErr` are marked `@[expose]` for ordinary `module` clients.
* Input range reduction, Chebyshev/minimax activation fitting, probabilistic RLWE noise models, RNS
  decomposition, and lazy rescaling are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.silu`: exact real SiLU/Swish activation `x * Real.sigmoid x`.
* `Cslib.Crypto.RLWE.CKKS.sigmoidApprox`, `Cslib.Crypto.RLWE.CKKS.tanhApprox`,
  `Cslib.Crypto.RLWE.CKKS.siluApprox`: `@[expose]` scaled-reciprocal polynomial approximations of
  `Real.sigmoid`, `Real.tanh`, and `silu`.
* `Cslib.Crypto.RLWE.CKKS.ckksScaledSigmoidErr`, `Cslib.Crypto.RLWE.CKKS.ckksSigmoidErr`,
  `Cslib.Crypto.RLWE.CKKS.ckksTanhErr`, `Cslib.Crypto.RLWE.CKKS.ckksSiluErr`: `@[expose]`
  canonical-embedding `ℓ_∞` error bounds.
* `Cslib.Crypto.RLWE.CKKS.ckksSigmoid`, `Cslib.Crypto.RLWE.CKKS.ckksTanh`,
  `Cslib.Crypto.RLWE.CKKS.ckksSilu`: rotation-free leveled homomorphic CKKS evaluators for
  `sigmoidApprox`, `tanhApprox`, and `siluApprox`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.abs_sigmoidApprox_sub_sigmoid_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_tanhApprox_sub_tanh_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_siluApprox_sub_silu_le`: explicit analytic error bounds holding for
  every real scaling factor `c : ℝ`.
* `Cslib.Crypto.RLWE.CKKS.ckksSigmoid_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSigmoid_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksTanh_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksTanh_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksSilu_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSilu_error_le`: phase, canonical-embedding, and decryption
  error bounds.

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

/-! ### 1. Exact Activations and Polynomial Approximations -/

/-- The real SiLU (Swish-1) activation `x ↦ x * Real.sigmoid x`. -/
@[expose] noncomputable def silu (x : ℝ) : ℝ :=
  x * Real.sigmoid x

@[simp] theorem silu_zero : silu 0 = 0 := by
  simp [silu]

/-- Relation between hyperbolic tangent and Mathlib's `Real.sigmoid`:
`Real.tanh x = 2 * Real.sigmoid (2 * x) - 1`. -/
theorem tanh_eq_two_mul_sigmoid_sub_one (x : ℝ) :
    Real.tanh x = 2 * Real.sigmoid (2 * x) - 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sigmoid_def]
  have h1 : 0 < Real.exp x + Real.exp (-x) := by positivity
  have h2 : 0 < 1 + Real.exp (-(2 * x)) := by positivity
  have hexp : Real.exp (-(x * 2)) * Real.exp x = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [h1.ne', h2.ne']
  nlinarith [hexp]

/-- Scaled-reciprocal polynomial approximation to `Real.sigmoid x`:
`c * invApprox r_inv (c * (1 + expApprox r_exp (-x)))`. -/
@[expose] noncomputable def sigmoidApprox (r_exp r_inv : ℕ) (c x : ℝ) : ℝ :=
  c * invApprox r_inv (c * (1 + expApprox r_exp (-x)))

@[simp] theorem sigmoidApprox_zero_right (r_exp : ℕ) (c x : ℝ) :
    sigmoidApprox r_exp 0 c x = c := by
  simp [sigmoidApprox]

/-- Polynomial approximation to `Real.tanh x` via `2 * sigmoidApprox r_exp r_inv c (2 * x) - 1`. -/
@[expose] noncomputable def tanhApprox (r_exp r_inv : ℕ) (c x : ℝ) : ℝ :=
  2 * sigmoidApprox r_exp r_inv c (2 * x) - 1

@[simp] theorem tanhApprox_zero_right (r_exp : ℕ) (c x : ℝ) :
    tanhApprox r_exp 0 c x = 2 * c - 1 := by
  simp [tanhApprox]

/-- Polynomial approximation to `silu x` via `x * sigmoidApprox r_exp r_inv c x`. -/
@[expose] noncomputable def siluApprox (r_exp r_inv : ℕ) (c x : ℝ) : ℝ :=
  x * sigmoidApprox r_exp r_inv c x

@[simp] theorem siluApprox_zero_right (r_exp : ℕ) (c x : ℝ) :
    siluApprox r_exp 0 c x = x * c := by
  simp [siluApprox]

/-- Explicit analytic error bound for `sigmoidApprox r_exp r_inv c x` against `Real.sigmoid x`,
valid for every `c : ℝ` whenever `x ≤ 2 ^ r_exp`. -/
theorem abs_sigmoidApprox_sub_sigmoid_le (r_exp r_inv : ℕ) (c : ℝ) {x : ℝ}
    (hx : x ≤ (2 ^ r_exp : ℝ)) :
    |sigmoidApprox r_exp r_inv c x - Real.sigmoid x| ≤
      |1 - c * (1 + expApprox r_exp (-x))| ^ (2 ^ r_inv) / (1 + expApprox r_exp (-x)) +
        Real.exp (-x) * x ^ 2 / 2 ^ r_exp /
          ((1 + expApprox r_exp (-x)) * (1 + Real.exp (-x))) := by
  have hlow : -(2 ^ r_exp : ℝ) ≤ -x := by linarith
  set d_app := 1 + expApprox r_exp (-x)
  set d_ex := 1 + Real.exp (-x)
  have hd_app : 0 < d_app := by linarith [expApprox_nonneg hlow]
  have hd_ex : 0 < d_ex := by positivity
  have h1 : |c * invApprox r_inv (c * d_app) - d_app⁻¹| =
      |1 - c * d_app| ^ (2 ^ r_inv) / d_app := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [abs_of_pos hd_app]
    · have hcd : c * d_app ≠ 0 := mul_ne_zero hc hd_app.ne'
      have hinv := norm_invApprox_sub_inv_eq r_inv hcd
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hinv
      calc |c * invApprox r_inv (c * d_app) - d_app⁻¹|
          = |c * (invApprox r_inv (c * d_app) - (c * d_app)⁻¹)| := by
            congr 1
            field_simp [hc, hd_app.ne']
        _ = |c| * (|1 - c * d_app| ^ (2 ^ r_inv) / |c * d_app|) := by rw [abs_mul, hinv]
        _ = |1 - c * d_app| ^ (2 ^ r_inv) / d_app := by
            rw [abs_mul, abs_of_pos hd_app]
            field_simp [abs_ne_zero.mpr hc, hd_app.ne']
  obtain ⟨hex0, hexu⟩ := exp_sub_expApprox_bounds hlow
  have h2 : |d_app⁻¹ - d_ex⁻¹| ≤ Real.exp (-x) * x ^ 2 / 2 ^ r_exp / (d_app * d_ex) := by
    have hdiff : d_app⁻¹ - d_ex⁻¹ = (Real.exp (-x) - expApprox r_exp (-x)) / (d_app * d_ex) := by
      rw [inv_sub_inv hd_app.ne' hd_ex.ne']
      congr 1
      simp only [d_app, d_ex]
      ring
    rw [hdiff, abs_div, abs_of_nonneg hex0, abs_of_pos (mul_pos hd_app hd_ex)]
    exact div_le_div_of_nonneg_right (hexu.trans_eq (by ring)) (mul_pos hd_app hd_ex).le
  calc |sigmoidApprox r_exp r_inv c x - Real.sigmoid x|
      ≤ |c * invApprox r_inv (c * d_app) - d_app⁻¹| + |d_app⁻¹ - d_ex⁻¹| :=
        abs_sub_le _ d_app⁻¹ _
    _ ≤ _ := by linarith

/-- Explicit analytic error bound for `tanhApprox r_exp r_inv c x` against `Real.tanh x`,
valid for every `c : ℝ` whenever `2 * x ≤ 2 ^ r_exp`. -/
theorem abs_tanhApprox_sub_tanh_le (r_exp r_inv : ℕ) (c : ℝ) {x : ℝ}
    (hx : 2 * x ≤ (2 ^ r_exp : ℝ)) :
    |tanhApprox r_exp r_inv c x - Real.tanh x| ≤
      2 * (|1 - c * (1 + expApprox r_exp (-(2 * x)))| ^ (2 ^ r_inv) /
          (1 + expApprox r_exp (-(2 * x))) +
        Real.exp (-(2 * x)) * (2 * x) ^ 2 / 2 ^ r_exp /
          ((1 + expApprox r_exp (-(2 * x))) * (1 + Real.exp (-(2 * x))))) := by
  rw [tanhApprox, tanh_eq_two_mul_sigmoid_sub_one,
    show 2 * sigmoidApprox r_exp r_inv c (2 * x) - 1 - (2 * Real.sigmoid (2 * x) - 1) =
      2 * (sigmoidApprox r_exp r_inv c (2 * x) - Real.sigmoid (2 * x)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (abs_sigmoidApprox_sub_sigmoid_le r_exp r_inv c hx) (by norm_num)

/-- Explicit analytic error bound for `siluApprox r_exp r_inv c x` against `silu x`,
valid for every `c : ℝ` whenever `x ≤ 2 ^ r_exp`. -/
theorem abs_siluApprox_sub_silu_le (r_exp r_inv : ℕ) (c : ℝ) {x : ℝ}
    (hx : x ≤ (2 ^ r_exp : ℝ)) :
    |siluApprox r_exp r_inv c x - silu x| ≤
      |x| * (|1 - c * (1 + expApprox r_exp (-x))| ^ (2 ^ r_inv) / (1 + expApprox r_exp (-x)) +
        Real.exp (-x) * x ^ 2 / 2 ^ r_exp /
          ((1 + expApprox r_exp (-x)) * (1 + Real.exp (-x)))) := by
  rw [siluApprox, silu, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sigmoidApprox_sub_sigmoid_le r_exp r_inv c hx) (abs_nonneg x)

/-! ### 2. Rotation-Free Leveled CKKS Evaluators -/

/-- Shared depth-`r_exp + r_inv + 3` scaled-sigmoid evaluator computing
`α * invApprox r_inv (c * (1 + expApprox r_exp (-u)))` from level `ℓ + r_exp + r_inv + 3` to `ℓ`.
Short-circuits `r_inv = 0` directly to `ckksScalar P ℓ α`. -/
private noncomputable def ckksScaledSigmoid {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp : ℕ) : (r_inv : ℕ) → ℝ → ℝ → (ℓ : ℕ) →
    Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 3)) → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, _, α, ℓ, _ => RLWE.materializeCiphertext (ckksScalar P ℓ α)
  | s + 1, c, α, ℓ, ct_u =>
      let ℓ_inv := ℓ + 1 + (s + 1)
      let ℓ_exp := ℓ_inv + 1
      let ct_u' : Ciphertext (2 ^ m) (P.q (ℓ_exp + r_exp + 1)) :=
        congrArg P.q (show ℓ + r_exp + (s + 1) + 3 = ℓ_exp + r_exp + 1 by omega) ▸ ct_u
      let ct_neg := RLWE.materializeCiphertext (-ct_u')
      let ct_e := RLWE.materializeCiphertext (ckksExp P rlk r_exp ℓ_exp ct_neg)
      let ct_d := RLWE.materializeCiphertext (ckksScalar P ℓ_exp 1 + ct_e)
      let ct_cd := RLWE.materializeCiphertext (ckksLinCombRescale P ℓ_inv ![(c : ℝ)] ![ct_d])
      let ct_i := RLWE.materializeCiphertext (ckksInv P rlk (s + 1) (ℓ + 1) ct_cd)
      RLWE.materializeCiphertext (ckksLinCombRescale P ℓ ![(α : ℝ)] ![ct_i])

/-- Leveled homomorphic CKKS sigmoid (`sigmoidApprox r_exp r_inv c`) taking inputs at level
`ℓ + r_exp + r_inv + 3` to level `ℓ` (executing zero rescales when `r_inv = 0`). -/
noncomputable def ckksSigmoid {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp r_inv : ℕ) (c : ℝ) (ℓ : ℕ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 3))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  ckksScaledSigmoid P rlk r_exp r_inv c c ℓ ct_x

/-- Leveled homomorphic CKKS hyperbolic tangent (`tanhApprox r_exp r_inv c`) taking inputs at level
`ℓ + r_exp + r_inv + 3` to level `ℓ` (executing zero rescales when `r_inv = 0`). -/
noncomputable def ckksTanh {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp r_inv : ℕ) (c : ℝ) (ℓ : ℕ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 3))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct_2x := RLWE.materializeCiphertext (ct_x + ct_x)
  RLWE.materializeCiphertext
    (ckksScaledSigmoid P rlk r_exp r_inv c (2 * c) ℓ ct_2x - ckksScalar P ℓ 1)

/-- Depth-`r_exp + r_inv + 4` leveled homomorphic CKKS SiLU (`siluApprox r_exp r_inv c`)
from level `ℓ + r_exp + r_inv + 4` to level `ℓ`. -/
noncomputable def ckksSilu {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp r_inv : ℕ) (c : ℝ) (ℓ : ℕ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 4))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct_drop := RLWE.materializeCiphertext (ckksDropLevels P (r_exp + r_inv + 3) (ℓ + 1)
    (congrArg P.q (show ℓ + r_exp + r_inv + 4 = (ℓ + 1) + (r_exp + r_inv + 3) by omega) ▸ ct_x))
  let ct_sig := ckksSigmoid P rlk r_exp r_inv c (ℓ + 1)
    (congrArg P.q (show ℓ + r_exp + r_inv + 4 = (ℓ + 1) + r_exp + r_inv + 3 by omega) ▸ ct_x)
  RLWE.materializeCiphertext (mulRescale P rlk ℓ ct_drop ct_sig)

/-- Canonical-embedding `ℓ_∞` error bound for the shared scaled-sigmoid evaluator
`α * invApprox r_inv (c * (1 + expApprox r_exp (-u)))` from level `ℓ + r_exp + r_inv + 3` to `ℓ`. -/
@[expose] noncomputable def ckksScaledSigmoidErr {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv : ℕ) (c α B M_y : ℝ) (ℓ : ℕ) (E_in : ℝ) : ℝ :=
  match r_inv with
  | 0 => 1 / 2
  | s + 1 =>
      let ℓ_inv := ℓ + 1 + (s + 1)
      let ℓ_exp := ℓ_inv + 1
      let E_d := 1 / 2 + ckksExpErr P r_exp ℓ_exp B E_in
      let E_cd := linCombErr P ℓ_inv ![(c : ℝ)] (1 + expApprox r_exp B) E_d
      let E_i := ckksInvErr P M_y (s + 1) (ℓ + 1) E_cd
      linCombErr P ℓ ![(α : ℝ)] (∏ i : Fin (s + 1), (1 + M_y ^ (2 ^ i.val))) E_i

/-- Canonical-embedding `ℓ_∞` error bound for `ckksSigmoid`. -/
@[expose] noncomputable def ckksSigmoidErr {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv : ℕ) (c B M_y : ℝ) (ℓ : ℕ) (E_in : ℝ) : ℝ :=
  ckksScaledSigmoidErr P r_exp r_inv c c B M_y ℓ E_in

/-- Canonical-embedding `ℓ_∞` error bound for `ckksTanh`. -/
@[expose] noncomputable def ckksTanhErr {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv : ℕ) (c B M_y : ℝ) (ℓ : ℕ) (E_in : ℝ) : ℝ :=
  ckksScaledSigmoidErr P r_exp r_inv c (2 * c) (2 * B) M_y ℓ (E_in + E_in) + 1 / 2

/-- Canonical-embedding `ℓ_∞` error bound for `ckksSilu`. -/
@[expose] noncomputable def ckksSiluErr {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv : ℕ) (c B M_y : ℝ) (ℓ : ℕ) (E_in : ℝ) : ℝ :=
  let E_drop := dropLevelsErr P B (r_exp + r_inv + 3) (ℓ + 1) E_in
  let E_sig := ckksSigmoidErr P r_exp r_inv c B M_y (ℓ + 1) E_in
  mulRescaleErr P ℓ B (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) E_drop E_sig

/-! ### 3. Phase and Decryption Error-Propagation Proofs -/

private theorem abs_expApprox_neg_le {r : ℕ} {u B : ℝ} (hu : |u| ≤ B) :
    |expApprox r (-u)| ≤ expApprox r B := by
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  rw [expApprox, expApprox, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have h1 : |(-u) / 2 ^ r| ≤ B / 2 ^ r := by
    rw [abs_div, abs_neg, abs_of_pos h2]
    exact div_le_div_of_nonneg_right hu h2.le
  exact (abs_add_le _ _).trans (by
    rw [abs_one]
    linarith)

private theorem abs_invApprox_real_le {r : ℕ} {z M_y : ℝ} (hM : r ≠ 0 → |1 - z| ≤ M_y) :
    |invApprox r z| ≤ ∏ i : Fin r, (1 + M_y ^ (2 ^ i.val)) := by
  simpa only [Real.norm_eq_abs] using norm_invApprox_le_of_le (r := r) (z := z) (M_y := M_y)
    (fun hr => by simpa only [Real.norm_eq_abs] using hM hr)

private theorem ckksScaledSigmoid_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r_inv ≠ 0 → P.ValidRelinKeys s_key rlk) (c α : ℝ)
    (ct_u : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 3))) (v_in : Negacyclic ℤ (2 ^ m))
    (u : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hph : r_inv ≠ 0 → ct_u.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) v_in)
    (hu : r_inv ≠ 0 → ∀ j, |u j| ≤ B)
    (hE : r_inv ≠ 0 → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + r_exp + r_inv + 3) : ℂ) * (u j : ℂ)‖ ≤ E_in)
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-u j))| ≤ M_y) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksScaledSigmoid P rlk r_exp r_inv c α ℓ ct_u).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * ((α * invApprox r_inv (c * (1 + expApprox r_exp (-u j))) : ℝ) : ℂ)‖ ≤
        ckksScaledSigmoidErr P r_exp r_inv c α B M_y ℓ E_in := by
  cases r_inv with
  | zero =>
    obtain ⟨v₁, hp₁, he₁⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ) s_key α
    exact ⟨v₁, by rwa [ckksScaledSigmoid, RLWE.materializeCiphertext_eq], fun j => by
      simpa only [invApprox_zero, mul_one, ckksScaledSigmoidErr] using he₁ j⟩
  | succ s =>
    have hr := s.succ_ne_zero
    have hvalid := hrlk hr
    let ℓ_inv := ℓ + 1 + (s + 1)
    let ℓ_exp := ℓ_inv + 1
    have hℓ : ℓ + r_exp + (s + 1) + 3 = ℓ_exp + r_exp + 1 := by omega
    let ct_neg := RLWE.materializeCiphertext (-(congrArg P.q hℓ ▸ ct_u))
    obtain ⟨hp_u, he_u⟩ := phase_cast_level P hℓ (hph hr) (hE hr)
    have hp_neg : ct_neg.phase (castPoly (q := P.q (ℓ_exp + r_exp + 1)) s_key) =
        castPoly (q := P.q (ℓ_exp + r_exp + 1)) (-v_in) := by
      simp only [ct_neg, RLWE.materializeCiphertext_eq, Ciphertext.phase_neg, hp_u, map_neg]
    have he_neg j : ‖embedInt (pow_ne_zero m two_ne_zero) (-v_in) j -
        (P.Δ (ℓ_exp + r_exp + 1) : ℂ) * ((-u j : ℝ) : ℂ)‖ ≤ E_in := by
      rw [map_neg, Pi.neg_apply, Complex.ofReal_neg, mul_neg, sub_neg_eq_add, neg_add_eq_sub,
        norm_sub_rev]
      exact he_u j
    obtain ⟨v_e, hp_e, he_e⟩ := ckksExp_phase_and_error_le P s_key rlk r_exp ℓ_exp
      (fun _ => hvalid.secret_le) (fun _ => hvalid) ct_neg (-v_in) (fun j => -u j) hp_neg
      (fun j => by simpa only [abs_neg] using hu hr j) he_neg
    rw [← RLWE.materializeCiphertext_eq (ckksExp P rlk r_exp ℓ_exp ct_neg)] at hp_e
    obtain ⟨v_1, hp_1, he_1⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ_exp) s_key 1
    have hp_d : (RLWE.materializeCiphertext (ckksScalar P ℓ_exp 1 +
        RLWE.materializeCiphertext (ckksExp P rlk r_exp ℓ_exp ct_neg))).phase
        (castPoly (q := P.q ℓ_exp) s_key) = castPoly (q := P.q ℓ_exp) (v_1 + v_e) := by
      rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_add, hp_1, hp_e, map_add]
    have he_d j : ‖embedInt (pow_ne_zero m two_ne_zero) (v_1 + v_e) j -
        (P.Δ ℓ_exp : ℂ) * ((1 + expApprox r_exp (-u j) : ℝ) : ℂ)‖ ≤
        1 / 2 + ckksExpErr P r_exp ℓ_exp B E_in := by
      rw [map_add, Pi.add_apply, Complex.ofReal_add, mul_add, add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add (he_1 j) (he_e j))
    have hMd j : |1 + expApprox r_exp (-u j)| ≤ 1 + expApprox r_exp B :=
      (abs_add_le _ _).trans (by
        rw [abs_one]
        exact add_le_add_right (abs_expApprox_neg_le (hu hr j)) 1)
    obtain ⟨v_cd, hp_cd, he_cd⟩ := ckksLinCombRescale_singleton_phase_and_error_le P
      hvalid.secret_le c _ (v_1 + v_e) _ hMd hp_d he_d
    rw [← RLWE.materializeCiphertext_eq (ckksLinCombRescale P ℓ_inv ![c] ![_])] at hp_cd
    obtain ⟨v_i, hp_i, he_i⟩ := ckksInv_phase_and_error_le P (r := s + 1) (ℓ := ℓ + 1)
      (fun _ => hvalid) _ v_cd (fun j => ((c * (1 + expApprox r_exp (-u j)) : ℝ) : ℂ))
      (fun _ j => by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hM_y hr j)
      (fun _ => hp_cd) (fun _ => he_cd)
    rw [← RLWE.materializeCiphertext_eq (ckksInv P rlk (s + 1) (ℓ + 1) _)] at hp_i
    have hinv_coe (a : ℝ) : ((invApprox (R := ℝ) (s + 1) a) : ℂ) = invApprox (s + 1) (a : ℂ) := by
      simp only [invApprox, Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_sub]
    obtain ⟨v_out, hp_out, he_out⟩ := ckksLinCombRescale_singleton_phase_and_error_le P
      hvalid.secret_le α _ v_i
      (fun j => invApprox (s + 1) (c * (1 + expApprox r_exp (-u j))))
      (fun j => abs_invApprox_real_le (fun _ => hM_y hr j)) hp_i
      (fun j => by
        rw [hinv_coe]
        exact he_i j)
    exact ⟨v_out, by rwa [ckksScaledSigmoid, RLWE.materializeCiphertext_eq], he_out⟩

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksSigmoid`. All key, phase,
slot-bound, error, and radius hypotheses are guarded by `r_inv ≠ 0 →`. -/
theorem ckksSigmoid_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r_inv ≠ 0 → P.ValidRelinKeys s_key rlk) (c : ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 3))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hph : r_inv ≠ 0 → ct_x.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) v_in)
    (hx : r_inv ≠ 0 → ∀ j, |x j| ≤ B)
    (hE : r_inv ≠ 0 → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + r_exp + r_inv + 3) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-x j))| ≤ M_y) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksSigmoid P rlk r_exp r_inv c ℓ ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (sigmoidApprox r_exp r_inv c (x j) : ℂ)‖ ≤
        ckksSigmoidErr P r_exp r_inv c B M_y ℓ E_in :=
  ckksScaledSigmoid_phase_and_error_le P hrlk c c ct_x v_in x hph hx hE hM_y

/-- Slotwise decryption error bound for `ckksSigmoid` against `Real.sigmoid (x j)`. Derives
`1 ≤ m` internally from `j`. -/
theorem decrypt_ckksSigmoid_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r_inv ≠ 0 → P.ValidRelinKeys s_key rlk) (c : ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 3))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hph : r_inv ≠ 0 → ct_x.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) v_in)
    (hx : r_inv ≠ 0 → ∀ j', |x j'| ≤ B)
    (hE : r_inv ≠ 0 → ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_in j' -
      (P.Δ (ℓ + r_exp + r_inv + 3) : ℂ) * (x j' : ℂ)‖ ≤ E_in)
    (hM_y : r_inv ≠ 0 → ∀ j', |1 - c * (1 + expApprox r_exp (-x j'))| ≤ M_y)
    (hnowrap : P.Δ ℓ * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSigmoidErr P r_exp r_inv c B M_y ℓ E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hxj : x j ≤ (2 ^ r_exp : ℝ)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksSigmoid P rlk r_exp r_inv c ℓ ct_x) j - (Real.sigmoid (x j) : ℂ)‖ ≤
      ckksSigmoidErr P r_exp r_inv c B M_y ℓ E_in / P.Δ ℓ +
        (|1 - c * (1 + expApprox r_exp (-x j))| ^ (2 ^ r_inv) / (1 + expApprox r_exp (-x j)) +
          Real.exp (-x j) * x j ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-x j)) * (1 + Real.exp (-x j)))) := by
  refine decrypt_real_approx_le P
    (ckksSigmoid_phase_and_error_le P hrlk c ct_x v_in x hph hx hE hM_y)
    (fun j' => ?_) hnowrap j ?_
  · rw [sigmoidApprox, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_invApprox_real_le fun hr => hM_y hr j') (abs_nonneg c)
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sigmoidApprox_sub_sigmoid_le r_exp r_inv c hxj

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksTanh`. All key, phase,
slot-bound, error, and radius hypotheses are guarded by `r_inv ≠ 0 →`. -/
theorem ckksTanh_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r_inv ≠ 0 → P.ValidRelinKeys s_key rlk) (c : ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 3))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hph : r_inv ≠ 0 → ct_x.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) v_in)
    (hx : r_inv ≠ 0 → ∀ j, |x j| ≤ B)
    (hE : r_inv ≠ 0 → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + r_exp + r_inv + 3) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-(2 * x j)))| ≤ M_y) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksTanh P rlk r_exp r_inv c ℓ ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (tanhApprox r_exp r_inv c (x j) : ℂ)‖ ≤
        ckksTanhErr P r_exp r_inv c B M_y ℓ E_in := by
  obtain ⟨v_s, hp_s, he_s⟩ := ckksScaledSigmoid_phase_and_error_le P hrlk c (2 * c)
    (RLWE.materializeCiphertext (ct_x + ct_x)) (v_in + v_in) (fun j => 2 * x j)
    (B := 2 * B) (E_in := E_in + E_in)
    (fun hr => by rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_add, hph hr, map_add])
    (fun hr j => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hx hr j) (by norm_num))
    (fun hr j => by
      rw [map_add, Pi.add_apply, show (2 * x j : ℝ) = x j + x j by ring, Complex.ofReal_add,
        mul_add, add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add (hE hr j) (hE hr j)))
    hM_y
  obtain ⟨v_1, hp_1, he_1⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ) s_key 1
  refine ⟨v_s - v_1, by
    rw [ckksTanh, RLWE.materializeCiphertext_eq, Ciphertext.phase_sub, hp_s, hp_1, map_sub],
    fun j => ?_⟩
  rw [map_sub, Pi.sub_apply, tanhApprox, sigmoidApprox, ← mul_assoc, Complex.ofReal_sub, mul_sub,
    sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add (he_s j) (he_1 j))

/-- Slotwise decryption error bound for `ckksTanh` against `Real.tanh (x j)`. Derives
`1 ≤ m` internally from `j`. -/
theorem decrypt_ckksTanh_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : r_inv ≠ 0 → P.ValidRelinKeys s_key rlk) (c : ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 3))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hph : r_inv ≠ 0 → ct_x.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 3)) v_in)
    (hx : r_inv ≠ 0 → ∀ j', |x j'| ≤ B)
    (hE : r_inv ≠ 0 → ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_in j' -
      (P.Δ (ℓ + r_exp + r_inv + 3) : ℂ) * (x j' : ℂ)‖ ≤ E_in)
    (hM_y : r_inv ≠ 0 → ∀ j', |1 - c * (1 + expApprox r_exp (-(2 * x j')))| ≤ M_y)
    (hnowrap : P.Δ ℓ * (2 * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) + 1) +
      ckksTanhErr P r_exp r_inv c B M_y ℓ E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hxj : 2 * x j ≤ (2 ^ r_exp : ℝ)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksTanh P rlk r_exp r_inv c ℓ ct_x) j - (Real.tanh (x j) : ℂ)‖ ≤
      ckksTanhErr P r_exp r_inv c B M_y ℓ E_in / P.Δ ℓ +
        2 * (|1 - c * (1 + expApprox r_exp (-(2 * x j)))| ^ (2 ^ r_inv) /
            (1 + expApprox r_exp (-(2 * x j))) +
          Real.exp (-(2 * x j)) * (2 * x j) ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-(2 * x j))) * (1 + Real.exp (-(2 * x j))))) := by
  refine decrypt_real_approx_le P
    (ckksTanh_phase_and_error_le P hrlk c ct_x v_in x hph hx hE hM_y)
    (fun j' => ?_) hnowrap j ?_
  · rw [tanhApprox, sigmoidApprox]
    refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_one]))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_invApprox_real_le fun hr => hM_y hr j') (abs_nonneg c))
      (by norm_num)
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_tanhApprox_sub_tanh_le r_exp r_inv c hxj

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksSilu`. Only `hM_y` is
guarded by `r_inv ≠ 0 →` (the outer `mulRescale` and `ckksDropLevels` always execute). -/
theorem ckksSilu_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk) (c : ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 4))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) v_in)
    (hx : ∀ j, |x j| ≤ B)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + r_exp + r_inv + 4) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-x j))| ≤ M_y) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksSilu P rlk r_exp r_inv c ℓ ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (siluApprox r_exp r_inv c (x j) : ℂ)‖ ≤
        ckksSiluErr P r_exp r_inv c B M_y ℓ E_in := by
  have hℓ₁ : ℓ + r_exp + r_inv + 4 = (ℓ + 1) + (r_exp + r_inv + 3) := by omega
  have hℓ₂ : ℓ + r_exp + r_inv + 4 = (ℓ + 1) + r_exp + r_inv + 3 := by omega
  obtain ⟨hp₁, he₁⟩ := phase_cast_level P hℓ₁ hph hE
  obtain ⟨hp₂, he₂⟩ := phase_cast_level P hℓ₂ hph hE
  obtain ⟨v_d, hp_d, he_d⟩ := ckksDropLevels_phase_and_error_le P (r_exp + r_inv + 3) (ℓ + 1)
    (fun _ => hrlk.secret_le) (congrArg P.q hℓ₁ ▸ ct_x) v_in x (fun _ => hx) hp₁ he₁
  rw [← RLWE.materializeCiphertext_eq (ckksDropLevels P (r_exp + r_inv + 3) (ℓ + 1) _)] at hp_d
  obtain ⟨v_s, hp_s, he_s⟩ := ckksSigmoid_phase_and_error_le P (ℓ := ℓ + 1) (fun _ => hrlk) c
    (congrArg P.q hℓ₂ ▸ ct_x) v_in x (fun _ => hp₂) (fun _ => hx) (fun _ => he₂) hM_y
  obtain ⟨v', hp', he'⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk _ _ v_d v_s
    (fun j => (x j : ℂ)) (fun j => (sigmoidApprox r_exp r_inv c (x j) : ℂ))
    (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx j)
    (fun j => by
      rw [Complex.norm_real, Real.norm_eq_abs, sigmoidApprox, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_invApprox_real_le fun hr => hM_y hr j) (abs_nonneg c))
    hp_d hp_s he_d he_s
  exact ⟨v', by simpa only [ckksSilu, RLWE.materializeCiphertext_eq] using hp', fun j => by
    simpa only [siluApprox, ckksSiluErr, Complex.ofReal_mul] using he' j⟩

/-- Slotwise decryption error bound for `ckksSilu` against `silu (x j)`. Derives `1 ≤ m`
internally from `j`. -/
theorem decrypt_ckksSilu_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk) (c : ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 4))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in : ℝ}
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) v_in)
    (hx : ∀ j', |x j'| ≤ B)
    (hE : ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_in j' -
      (P.Δ (ℓ + r_exp + r_inv + 4) : ℂ) * (x j' : ℂ)‖ ≤ E_in)
    (hM_y : r_inv ≠ 0 → ∀ j', |1 - c * (1 + expApprox r_exp (-x j'))| ≤ M_y)
    (hnowrap : P.Δ ℓ * (B * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)))) +
      ckksSiluErr P r_exp r_inv c B M_y ℓ E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hxj : x j ≤ (2 ^ r_exp : ℝ)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksSilu P rlk r_exp r_inv c ℓ ct_x) j - (silu (x j) : ℂ)‖ ≤
      ckksSiluErr P r_exp r_inv c B M_y ℓ E_in / P.Δ ℓ +
        |x j| * (|1 - c * (1 + expApprox r_exp (-x j))| ^ (2 ^ r_inv) /
            (1 + expApprox r_exp (-x j)) +
          Real.exp (-x j) * x j ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-x j)) * (1 + Real.exp (-x j)))) := by
  refine decrypt_real_approx_le P
    (ckksSilu_phase_and_error_le P hrlk c ct_x v_in x hph hx hE hM_y)
    (fun j' => ?_) hnowrap j ?_
  · rw [siluApprox, sigmoidApprox, abs_mul, abs_mul]
    exact mul_le_mul (hx j')
      (mul_le_mul_of_nonneg_left (abs_invApprox_real_le fun hr => hM_y hr j') (abs_nonneg c))
      (by positivity) ((abs_nonneg _).trans (hx j'))
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_siluApprox_sub_silu_le r_exp r_inv c hxj

/-! ### 4. Witnesses -/

-- Witness 1 (Scaling-factor generality, endpoint bounds, and exact identities): `c = 0` at
-- `x = 1 = 2 ^ 0` and `c = -1` at `x = 0` instantiating `abs_sigmoidApprox_sub_sigmoid_le`,
-- together with `silu 0 = 0` and `Real.tanh 1 = 2 * Real.sigmoid 2 - 1`.
-- Encrypted `m = 1` witnesses live in `CslibFrontierTests/Crypto/CKKS.lean`.
private example :
    sigmoidApprox 0 1 0 1 = 0 ∧ silu 0 = 0 ∧ Real.tanh 1 = 2 * Real.sigmoid 2 - 1 ∧
      |sigmoidApprox 0 0 (-1) 0 - Real.sigmoid 0| = 3 / 2 ∧
      |sigmoidApprox 0 1 0 1 - Real.sigmoid 1| ≤
        |1 - (0 : ℝ) * (1 + expApprox 0 (-1))| ^ (2 ^ 1) / (1 + expApprox 0 (-1)) +
          Real.exp (-1) * (1 : ℝ) ^ 2 / 2 ^ 0 /
            ((1 + expApprox 0 (-1)) * (1 + Real.exp (-1))) ∧
      |sigmoidApprox 0 0 (-1) 0 - Real.sigmoid 0| ≤
        |1 - (-1 : ℝ) * (1 + expApprox 0 (-0))| ^ (2 ^ 0) / (1 + expApprox 0 (-0)) +
          Real.exp (-0) * (0 : ℝ) ^ 2 / 2 ^ 0 /
            ((1 + expApprox 0 (-0)) * (1 + Real.exp (-0))) :=
  ⟨by norm_num [sigmoidApprox], silu_zero,
    by norm_num [tanh_eq_two_mul_sigmoid_sub_one], by norm_num [sigmoidApprox],
    abs_sigmoidApprox_sub_sigmoid_le 0 1 0 (by norm_num : (1 : ℝ) ≤ 2 ^ 0),
    abs_sigmoidApprox_sub_sigmoid_le 0 0 (-1) (by norm_num : (0 : ℝ) ≤ 2 ^ 0)⟩

end Cslib.Crypto.RLWE.CKKS
