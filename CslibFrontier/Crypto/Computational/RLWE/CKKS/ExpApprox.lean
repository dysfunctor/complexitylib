/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev
public import CslibFrontier.Init

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphic CKKS exponential by repeated squaring

Analyzes the approximation `expApprox r x = (1 + x / 2 ^ r) ^ (2 ^ r)` of `Real.exp x` and evaluates
it homomorphically in leveled CKKS using `ckksLinCombRescale` and `ckksScalar` (from
`CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev`) followed by `r` materialized squarings
(background: [CheonKimKimSong2017]):

1. **Real analysis** (`expApprox`, `expApprox_nonneg`, `expApprox_pos`, `exp_sub_expApprox_bounds`):
   `0 ≤ expApprox r x` for `-(2 ^ r : ℝ) ≤ x`, `0 < expApprox r x` for `-(2 ^ r : ℝ) < x`, and for
   all `-(2 ^ r : ℝ) ≤ x` (with no upper cap on `x`),
   `0 ≤ Real.exp x - expApprox r x ≤ (x ^ 2 / 2 ^ r) * Real.exp x` (via
   `Real.one_add_div_pow_le_exp`, `Real.add_one_le_exp`, and `abs_pow_sub_pow_le`).
2. **Repeated squaring** (`ckksRepeatSquare`, `repeatSquareErr`,
   `ckksRepeatSquare_phase_and_error_le`): `r` applications of `mulRescale` to a ciphertext and
   itself, each wrapped in `RLWE.materializeCiphertext`, from level `ℓ + r` to level `ℓ`, analyzed
   with `mulRescale_phase_and_error_le_of_validRelinKeys`; neither relinearization keys nor the slot
   magnitude bound `M` are required when `r = 0`.
3. **Homomorphic exponential** (`ckksExp`, `expBaseErr`, `ckksExpErr`, `ckksExp_phase_and_error_le`,
   `decrypt_ckksExp_error_le`): forms `ckksLinCombRescale` with single scalar `1 / 2 ^ r`, adds
   `ckksScalar` of `1`, and squares `r` times, from level `ℓ + r + 1` to level `ℓ`. The decryption
   is within `ckksExpErr / P.Δ ℓ + (x j ^ 2 / 2 ^ r) * Real.exp (x j)` of `Real.exp (x j)`.

## Scope

All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds for real slot inputs.
`ckksRepeatSquare` is computable and wraps each squaring output with `RLWE.materializeCiphertext` to
avoid exponential closure recomputation across repeated squarings; `ckksRepeatSquare` and `ckksExp`
are kept unexposed (matching `rescale`, `decrypt`, and `ckksDropLevel`), the scaling-and-offset
step is `private` and reuses `ckksLinCombRescale` / `ckksScalar`, and the error bounds
`repeatSquareErr`, `expBaseErr`, and `ckksExpErr` are `@[expose]` so ordinary `module` clients can
unfold them to evaluate concrete budgets. On `ckksExp_phase_and_error_le` and
`decrypt_ckksExp_error_le`, the separate secret-key coefficient bound is guarded by `r = 0 →`
(used by the base-step rescaling when no relinearization keys are supplied), while `r ≠ 0 →`
supplies `LeveledParams.ValidRelinKeys`. Range reduction, higher-order Taylor or minimax
approximations, and softmax normalization are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.expApprox`: the approximation `(1 + x / 2 ^ r) ^ (2 ^ r)`.
* `Cslib.Crypto.RLWE.CKKS.ckksRepeatSquare`, `Cslib.Crypto.RLWE.CKKS.repeatSquareErr`: `r`
  materialized homomorphic squarings from level `ℓ + r` to level `ℓ`, and the tracked error bound.
* `Cslib.Crypto.RLWE.CKKS.ckksExp`, `Cslib.Crypto.RLWE.CKKS.ckksExpErr`: homomorphic
  `expApprox r` from level `ℓ + r + 1` to level `ℓ`, and its error bound (via
  `Cslib.Crypto.RLWE.CKKS.expBaseErr` and `linCombErr`).

## Main results

* `Cslib.Crypto.RLWE.CKKS.exp_sub_expApprox_bounds`: one-sided real error bound.
* `Cslib.Crypto.RLWE.CKKS.expApprox_nonneg`, `Cslib.Crypto.RLWE.CKKS.expApprox_pos`:
  nonnegativity on `-(2 ^ r : ℝ) ≤ x` and positivity on `-(2 ^ r : ℝ) < x`.
* `Cslib.Crypto.RLWE.CKKS.abs_expApprox_le_exp_of_abs_le`: magnitude bound
  `|expApprox r x| ≤ exp B`.
* `Cslib.Crypto.RLWE.CKKS.ckksRepeatSquare_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksExp_phase_and_error_le`: phase and canonical-embedding error bounds.
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksExp_error_le`: decryption error bound against
  `Real.exp (x j)` under a no-wrap-around budget.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  pp. 409--437, Springer, 2017 (background on leveled approximate CKKS arithmetic, rescaling, and
  polynomial approximation of the exponential).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE

/-! ### Real analysis of `(1 + x / 2 ^ r) ^ (2 ^ r)` -/

/-- The `r`-step repeated-squaring approximation `(1 + x / 2 ^ r) ^ (2 ^ r)` of `Real.exp x`. -/
@[expose] noncomputable def expApprox (r : ℕ) (x : ℝ) : ℝ := (1 + x / 2 ^ r) ^ (2 ^ r)

private theorem one_add_div_two_pow_nonneg {r : ℕ} {x : ℝ} (hx : -(2 ^ r : ℝ) ≤ x) :
    0 ≤ 1 + x / 2 ^ r := by
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  rw [one_add_div h2.ne']
  exact div_nonneg (by linarith) h2.le

/-- `expApprox r x` is nonnegative whenever `-(2 ^ r : ℝ) ≤ x`. -/
theorem expApprox_nonneg {r : ℕ} {x : ℝ} (hx : -(2 ^ r : ℝ) ≤ x) : 0 ≤ expApprox r x :=
  pow_nonneg (one_add_div_two_pow_nonneg hx) _

/-- `expApprox r x` is positive whenever `-(2 ^ r : ℝ) < x`. -/
theorem expApprox_pos {r : ℕ} {x : ℝ} (hx : -(2 ^ r : ℝ) < x) : 0 < expApprox r x := by
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  refine pow_pos ?_ _
  rw [one_add_div h2.ne']
  exact div_pos (by linarith) h2

/-- One-sided error of `expApprox`: for every `-(2 ^ r : ℝ) ≤ x`,
`0 ≤ Real.exp x - expApprox r x ≤ (x ^ 2 / 2 ^ r) * Real.exp x`. -/
theorem exp_sub_expApprox_bounds {r : ℕ} {x : ℝ} (hx : -(2 ^ r : ℝ) ≤ x) :
    0 ≤ Real.exp x - expApprox r x ∧
      Real.exp x - expApprox r x ≤ x ^ 2 / 2 ^ r * Real.exp x := by
  refine ⟨sub_nonneg.2 (by
    simpa only [expApprox, Nat.cast_pow, Nat.cast_ofNat] using
      Real.one_add_div_pow_le_exp (m := 2 ^ r) (by simpa using hx)), ?_⟩
  set u : ℝ := x / 2 ^ r with hu_def
  have hb : 0 ≤ 1 + u := one_add_div_two_pow_nonneg hx
  have hab : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hstep : Real.exp u - (1 + u) ≤ u ^ 2 * Real.exp u := by
    have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h1 : (1 - u) * (1 + u) ≤ Real.exp (-u) * (1 + u) := mul_le_mul_of_nonneg_right hneg hb
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [← mul_assoc (Real.exp u) (Real.exp (-u)), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul] at h2
    nlinarith
  have hpow := abs_pow_sub_pow_le (Real.exp u) (1 + u) (2 ^ r)
  rw [abs_of_pos (Real.exp_pos u), abs_of_nonneg hb, max_eq_left hab,
    abs_of_nonneg (sub_nonneg.2 hab)] at hpow
  have hexp : Real.exp u ^ (2 ^ r) = Real.exp x := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    exact mul_div_cancel₀ x (by positivity)
  have hmul_pow : Real.exp u * Real.exp u ^ (2 ^ r - 1) = Real.exp x := by
    rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, hexp]
  calc Real.exp x - expApprox r x
      ≤ |Real.exp u ^ (2 ^ r) - (1 + u) ^ (2 ^ r)| := by
        rw [← hexp]
        exact le_abs_self _
    _ ≤ (u ^ 2 * Real.exp u) * ((2 ^ r : ℕ) : ℝ) * Real.exp u ^ (2 ^ r - 1) := by
        exact hpow.trans (by gcongr)
    _ = u ^ 2 * 2 ^ r * Real.exp x := by
        rw [← hmul_pow]
        push_cast
        ring
    _ = x ^ 2 / 2 ^ r * Real.exp x := by
        rw [hu_def, div_pow, sq (2 ^ r : ℝ), div_mul_eq_mul_div,
          mul_div_mul_right _ _ (by positivity)]

/-! ### Homomorphic repeated squaring and exponential -/

/-- `r` homomorphic squarings (`mulRescale` of a ciphertext with itself), materializing each square
with `RLWE.materializeCiphertext`, from level `ℓ + r` to level `ℓ`. -/
def ckksRepeatSquare {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    (r ℓ : ℕ) → Ciphertext (2 ^ m) (P.q (ℓ + r)) → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, _, ct => ct
  | r + 1, ℓ, ct =>
      ckksRepeatSquare P rlk r ℓ (materializeCiphertext (mulRescale P rlk (ℓ + r) ct ct))

/-- Canonical-embedding error bound tracked along `ckksRepeatSquare` from a slot magnitude bound
`M` and an input error bound `E`. -/
@[expose] noncomputable def repeatSquareErr {m : ℕ} (P : LeveledParams m) :
    ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, _, _, E => E
  | r + 1, ℓ, M, E => repeatSquareErr P r ℓ (M ^ 2) (mulRescaleErr P (ℓ + r) M M E E)

/-- Phase and error bound for `ckksRepeatSquare`: for complex slot values `z` with `‖z j‖ ≤ M`
(when `r ≠ 0`) and input error at most `E`, the output phase approximates `P.Δ ℓ * z ^ (2 ^ r)`
within `repeatSquareErr P r ℓ M E`. Neither relinearization keys nor `M` are used when `r = 0`. -/
theorem ckksRepeatSquare_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r ℓ : ℕ) (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) (v : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) {M E : ℝ}
    (hph : ct.phase (castPoly (q := P.q (ℓ + r)) s_key) = castPoly (q := P.q (ℓ + r)) v)
    (hM : r ≠ 0 → ∀ j, ‖z j‖ ≤ M)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ (ℓ + r) : ℂ) * z j‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksRepeatSquare P rlk r ℓ ct).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * z j ^ 2 ^ r‖ ≤ repeatSquareErr P r ℓ M E := by
  induction r generalizing z M E v with
  | zero =>
    exact ⟨v, hph, fun j => by
      simpa only [repeatSquareErr, pow_zero, pow_one, Nat.add_zero] using hE j⟩
  | succ r ih =>
    have hv := hrlk r.succ_ne_zero
    have hM' := hM r.succ_ne_zero
    obtain ⟨v₁, hp₁, he₁⟩ := mulRescale_phase_and_error_le_of_validRelinKeys (ℓ := ℓ + r) P hv ct ct
      v v z z hM' hM' hph hph hE hE
    rw [← materializeCiphertext_eq (mulRescale P rlk (ℓ + r) ct ct)] at hp₁
    obtain ⟨v₂, hp₂, he₂⟩ := ih (fun _ => hv) _ v₁ (fun j => z j ^ 2) hp₁
      (fun _ j => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM' j) 2)
      (fun j => by simpa only [sq] using he₁ j)
    refine ⟨v₂, hp₂, fun j => ?_⟩
    rw [show z j ^ 2 ^ (r + 1) = (z j ^ 2) ^ 2 ^ r by rw [pow_succ', pow_mul]]
    exact he₂ j

/-- Scale a level-`ℓ + r + 1` encryption of `x` by `1 / 2 ^ r` and rescale via
`ckksLinCombRescale`, then add `ckksScalar` of `1`, giving an encryption of `1 + x / 2 ^ r`. -/
private noncomputable def ckksExpBase {m : ℕ} (P : LeveledParams m) (r ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + r + 1))) : Ciphertext (2 ^ m) (P.q (ℓ + r)) :=
  ckksLinCombRescale P (ℓ + r) (fun _ : Fin 1 => (1 : ℝ) / 2 ^ r) (fun _ => ct) +
    ckksScalar P (ℓ + r) 1

/-- Homomorphic exponential approximation `expApprox r`: scale the input by `1 / 2 ^ r`, add `1`,
and square `r` times, from level `ℓ + r + 1` to level `ℓ`. -/
noncomputable def ckksExp {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (r ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + r + 1))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  ckksRepeatSquare P rlk r ℓ (ckksExpBase P r ℓ ct)

/-- Canonical-embedding error bound for the encryption of `1 + x / 2 ^ r` at level `ℓ + r`
produced from an input with slot bound `B` and error bound `E`. -/
@[expose] noncomputable def expBaseErr {m : ℕ} (P : LeveledParams m) (r ℓ : ℕ) (B E : ℝ) : ℝ :=
  linCombErr P (ℓ + r) (fun _ : Fin 1 => (1 : ℝ) / 2 ^ r) B E + 1 / 2

/-- Canonical-embedding error bound tracked along `ckksExp` from a slot bound `B` and an input error
bound `E`. -/
@[expose] noncomputable def ckksExpErr {m : ℕ} (P : LeveledParams m) (r ℓ : ℕ) (B E : ℝ) : ℝ :=
  repeatSquareErr P r ℓ (1 + B / 2 ^ r) (expBaseErr P r ℓ B E)

/-- Phase and error bound for `ckksExp`: for real slot inputs with `|x j| ≤ B` and input error at
most `E`, the output phase approximates `P.Δ ℓ * expApprox r x` within `ckksExpErr P r ℓ B E`.
The separate secret-key bound is only required at `r = 0` (when `hrlk` is not supplied). -/
theorem ckksExp_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r ℓ : ℕ) (hs : r = 0 → ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + r + 1))) (v : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B E : ℝ}
    (hph : ct.phase (castPoly (q := P.q (ℓ + r + 1)) s_key) = castPoly (q := P.q (ℓ + r + 1)) v)
    (hx : ∀ j, |x j| ≤ B)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j -
      (P.Δ (ℓ + r + 1) : ℂ) * (x j : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksExp P rlk r ℓ ct).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (expApprox r (x j) : ℂ)‖ ≤ ckksExpErr P r ℓ B E := by
  have hs' : ∀ i, |s_key.coeffs i| ≤ P.secretBound :=
    if hr : r = 0 then hs hr else (hrlk hr).secret_le
  obtain ⟨v₁, hp₁, he₁⟩ := ckksLinCombRescale_phase_and_error_le P (fun _ => hs')
    (fun _ : Fin 1 => (1 : ℝ) / 2 ^ r) (fun _ => ct) (fun _ => v) (fun _ => x)
    (fun _ => hx) (fun _ => hph) (fun _ => hE)
  obtain ⟨v₂, hp₂, he₂⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ + r) s_key 1
  have hpBase : (ckksExpBase P r ℓ ct).phase (castPoly s_key) = castPoly (v₁ + v₂) := by
    rw [ckksExpBase, Ciphertext.phase_add, hp₁, hp₂, map_add]
  have heBase (j : Fin (2 ^ m / 2)) : ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ + v₂) j -
      (P.Δ (ℓ + r) : ℂ) * ((1 + x j / 2 ^ r : ℝ) : ℂ)‖ ≤ expBaseErr P r ℓ B E := by
    have h1 := he₁ j
    simp only [Fin.sum_univ_one, one_div_mul_eq_div] at h1
    rw [map_add, Pi.add_apply, show embedInt (pow_ne_zero m two_ne_zero) v₁ j +
        embedInt (pow_ne_zero m two_ne_zero) v₂ j -
        (P.Δ (ℓ + r) : ℂ) * ((1 + x j / 2 ^ r : ℝ) : ℂ) =
        (embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ (ℓ + r) : ℂ) * ((x j / 2 ^ r : ℝ) : ℂ)) +
        (embedInt (pow_ne_zero m two_ne_zero) v₂ j - (P.Δ (ℓ + r) : ℂ) * (1 : ℂ)) by
      push_cast
      ring]
    exact (norm_add_le _ _).trans (add_le_add h1 (by simpa only [Complex.ofReal_one] using he₂ j))
  have hM (_ : r ≠ 0) (j : Fin (2 ^ m / 2)) : ‖((1 + x j / 2 ^ r : ℝ) : ℂ)‖ ≤ 1 + B / 2 ^ r := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : (0 : ℝ) < 2 ^ r := by positivity
    have hxd : |x j / 2 ^ r| ≤ B / 2 ^ r := by
      rw [abs_div, abs_of_pos h2]
      exact div_le_div_of_nonneg_right (hx j) h2.le
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hxd).1, (abs_le.mp hxd).2]
  obtain ⟨v', hp', he'⟩ := ckksRepeatSquare_phase_and_error_le P s_key rlk r ℓ hrlk _
    (v₁ + v₂) (fun j => ((1 + x j / 2 ^ r : ℝ) : ℂ)) hpBase hM heBase
  exact ⟨v', hp', fun j => by simpa only [ckksExpErr, expApprox, Complex.ofReal_pow] using he' j⟩

/-- Magnitude bound for `expApprox`: if `|x| ≤ B`, then `|expApprox r x| ≤ Real.exp B`. -/
theorem abs_expApprox_le_exp_of_abs_le {r : ℕ} {x B : ℝ} (hx : |x| ≤ B) :
    |expApprox r x| ≤ Real.exp B := by
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  rw [expApprox, abs_pow]
  have h1 : |1 + x / 2 ^ r| ≤ 1 + B / 2 ^ r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_div, abs_of_pos h2]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hx h2.le)
  have hB0 : 0 ≤ B := (abs_nonneg x).trans hx
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 _).trans <| by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      Real.one_add_div_pow_le_exp (m := 2 ^ r) (by linarith)

/-- Decrypted homomorphic exponential: for `|x j| ≤ B` in every slot, `-(2 ^ r : ℝ) ≤ x j` at the
target slot `j`, input error at most `E`, and the no-wrap budget
`P.Δ ℓ * Real.exp B + ckksExpErr < q_ℓ / 2`, the decryption of `ckksExp` is within
`ckksExpErr / P.Δ ℓ + (x j ^ 2 / 2 ^ r) * Real.exp (x j)` of `Real.exp (x j)`. -/
theorem decrypt_ckksExp_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r ℓ : ℕ) (hs : r = 0 → ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + r + 1))) (v : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B E : ℝ}
    (hph : ct.phase (castPoly (q := P.q (ℓ + r + 1)) s_key) = castPoly (q := P.q (ℓ + r + 1)) v)
    (hx : ∀ j, |x j| ≤ B)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j -
      (P.Δ (ℓ + r + 1) : ℂ) * (x j : ℂ)‖ ≤ E)
    (hnowrap : P.Δ ℓ * Real.exp B + ckksExpErr P r ℓ B E < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hlow : -(2 ^ r : ℝ) ≤ x j) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksExp P rlk r ℓ ct) j - (Real.exp (x j) : ℂ)‖ ≤
      ckksExpErr P r ℓ B E / P.Δ ℓ + x j ^ 2 / 2 ^ r * Real.exp (x j) := by
  obtain ⟨v', hp, he⟩ := ckksExp_phase_and_error_le P s_key rlk r ℓ hs hrlk ct v x hph hx hE
  have hm : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    have hj := j.isLt
    subst hm0
    norm_num at hj
  have hmag (j' : Fin (2 ^ m / 2)) : ‖(expApprox r (x j') : ℂ)‖ ≤ Real.exp B := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_expApprox_le_exp_of_abs_le (hx j')
  have h₁ := decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ) (castPoly s_key) _ v'
    (fun j' => (expApprox r (x j') : ℂ)) hp
    (fun i => (abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v' _ hmag he i).trans_lt hnowrap)
    he j
  obtain ⟨h0, hup⟩ := exp_sub_expApprox_bounds hlow
  have h₂ : ‖(expApprox r (x j) : ℂ) - (Real.exp (x j) : ℂ)‖ ≤
      x j ^ 2 / 2 ^ r * Real.exp (x j) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h0]
    exact hup
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

/-! ### Witnesses -/

private noncomputable def expParams : LeveledParams 2 where
  q k := 2 ^ (34 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    push_cast
    rw [show 34 + 30 * (k + 1) = 34 + 30 * k + 30 by ring, pow_add (2 : ℝ) (34 + 30 * k),
      div_mul_eq_mul_div, eq_div_iff (by positivity)]
    ring
  b := 16
  ksLen k := 3 + 2 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 1
  secretBound := 1
  freshBound := 6

private noncomputable def expKey : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![-1, 1, 1, 0]

private noncomputable def expNoise : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, -1, 0, 1]

private noncomputable def expMask (k : ℕ) : Negacyclic (ZMod (expParams.q k)) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![5, 3, 12, 7]

private theorem abs_expKey_le : ∀ i, |expKey.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private theorem abs_expNoise_le : ∀ i, |expNoise.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private noncomputable def expRlk (k : ℕ) :
    KeySwitchKey (2 ^ 2) (expParams.q k) (expParams.ksLen k) :=
  kskEncrypt expParams.b (castPoly expKey) (castPoly expKey ^ 2) (fun _ => expMask k)
    (fun _ => expNoise)

private theorem expRlk_valid : expParams.ValidRelinKeys expKey expRlk :=
  ⟨abs_expKey_le, fun _ => ⟨fun _ => expNoise, isKSK_kskEncrypt _ _ _ _ _,
    fun _ => abs_expNoise_le⟩⟩

private noncomputable def expCt (ℓ : ℕ) (x : Fin (2 ^ 2 / 2) → ℝ) :
    Ciphertext (2 ^ 2) (expParams.q ℓ) :=
  encrypt (castPoly expKey) (expMask ℓ)
    (encode (m := 2) (by decide) (expParams.Δ ℓ) (fun j => (x j : ℂ))) expNoise

private theorem norm_expCt_err_le (ℓ : ℕ) (x : Fin (2 ^ 2 / 2) → ℝ) (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (m := 2) (by decide) (expParams.Δ ℓ) (fun i => (x i : ℂ)) + expNoise) j -
      (expParams.Δ ℓ : ℂ) * (x j : ℂ)‖ ≤ 6 :=
  (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 2) (by decide) (expParams.Δ ℓ)
    (fun i => (x i : ℂ)) expNoise (B := 1)
    (fun i => by exact_mod_cast abs_expNoise_le i) j).trans (by norm_num)

private theorem exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h : (1 / 2 : ℝ) < Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)]
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
  linarith

private theorem exp_witness_nowrap {B E : ℝ} (hB : Real.exp B < 2) (hE : E < 2 ^ 20) :
    expParams.Δ 0 * Real.exp B + E < (expParams.q 0 : ℝ) / 2 := by
  simp only [expParams, Nat.cast_pow, Nat.cast_ofNat]
  norm_num
  linarith

private theorem exp_witness_div_lt {E : ℝ} (hE : E < 2 ^ 20) : E / expParams.Δ 0 < 1 / 1000 := by
  rw [div_lt_iff₀ (expParams.Δ_pos 0)]
  simp only [expParams]
  linarith

private noncomputable def expSlots (u w : ℝ) : Fin (2 ^ 2 / 2) → ℝ :=
  fun j => if j.val = 0 then u else w

private theorem abs_expSlots_le {u w B : ℝ} (hu : |u| ≤ B) (hw : |w| ≤ B) :
    ∀ j, |expSlots u w j| ≤ B := fun j => by
  simp only [expSlots]
  split_ifs <;> assumption

-- End-to-end instantiation of `decrypt_ckksExp_error_le` with `r = 2` on the fresh encryption
-- (nonzero secret, mask, noise, and relinearization-key errors) of `(-1 / 2, 1 / 2)`, approximating
-- `(Real.exp (-1 / 2), Real.exp (1 / 2))` within `1 / 5`.
private example :
    let y := decrypt (pow_ne_zero 2 two_ne_zero) (expParams.Δ 0)
      (castPoly (q := expParams.q 0) expKey)
      (ckksExp expParams expRlk 2 0 (expCt 3 (expSlots (-(1 / 2)) (1 / 2))))
    ‖y ⟨0, by decide⟩ - (Real.exp (-(1 / 2)) : ℂ)‖ < 1 / 5 ∧
      ‖y ⟨1, by decide⟩ - (Real.exp (1 / 2) : ℂ)‖ < 1 / 5 := by
  intro y
  have herr : ckksExpErr expParams 2 0 (1 / 2) 6 < 2 ^ 20 := by
    simp only [ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr, rescaleNoise,
      expParams, Fin.sum_univ_one, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat]
    norm_num
  have hslots := abs_expSlots_le (u := -(1 / 2)) (w := 1 / 2) (B := 1 / 2)
    (by norm_num) (by norm_num)
  have hb (j : Fin (2 ^ 2 / 2)) := decrypt_ckksExp_error_le expParams expKey expRlk 2 0
    (fun h => absurd h (by decide)) (fun _ => expRlk_valid) (expCt 3 _) _ _ (phase_encrypt _ _ _ _)
    hslots (norm_expCt_err_le 3 _) (exp_witness_nowrap exp_half_lt_two herr) j
    (by linarith [(abs_le.mp (hslots j)).1])
  have hd := exp_witness_div_lt herr
  have he := exp_half_lt_two
  have hneg : Real.exp (-(1 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  constructor
  · have h := hb ⟨0, by decide⟩
    rw [show expSlots (-(1 / 2)) (1 / 2) ⟨0, by decide⟩ = -(1 / 2) by simp [expSlots]] at h
    refine h.trans_lt ?_
    norm_num
    linarith
  · have h := hb ⟨1, by decide⟩
    rw [show expSlots (-(1 / 2)) (1 / 2) ⟨1, by decide⟩ = 1 / 2 by simp [expSlots]] at h
    refine h.trans_lt ?_
    norm_num
    linarith

-- Zero-squaring boundary `r = 0`: `ckksExp` works for every relinearization-key family `rlk`,
-- `expApprox 0 x = 1 + x`, and `decrypt_ckksExp_error_le` approximates
-- `(Real.exp (1 / 4), Real.exp (-1 / 4))` within `1 / 5`.
private example :
    ∀ rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (expParams.q k) (expParams.ksLen k),
    let y := decrypt (pow_ne_zero 2 two_ne_zero) (expParams.Δ 0)
      (castPoly (q := expParams.q 0) expKey)
      (ckksExp expParams rlk 0 0 (expCt 1 (expSlots (1 / 4) (-(1 / 4)))))
    (∀ x, expApprox 0 x = 1 + x) ∧ ‖y ⟨0, by decide⟩ - (Real.exp (1 / 4) : ℂ)‖ < 1 / 5 ∧
      ‖y ⟨1, by decide⟩ - (Real.exp (-(1 / 4)) : ℂ)‖ < 1 / 5 := by
  intro rlk y
  have herr : ckksExpErr expParams 0 0 (1 / 4) 6 < 2 ^ 20 := by
    simp only [ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, rescaleNoise, expParams,
      Fin.sum_univ_one, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat]
    norm_num
  have he : Real.exp (1 / 4) < 2 :=
    (Real.exp_le_exp.2 (by norm_num)).trans_lt exp_half_lt_two
  have hneg : Real.exp (-(1 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hslots := abs_expSlots_le (u := 1 / 4) (w := -(1 / 4)) (B := 1 / 4)
    (by norm_num) (by norm_num)
  have hb (j : Fin (2 ^ 2 / 2)) := decrypt_ckksExp_error_le expParams expKey rlk 0 0
    (fun _ => abs_expKey_le) (fun h => absurd rfl h) (expCt 1 _) _ _ (phase_encrypt _ _ _ _)
    hslots (norm_expCt_err_le 1 _) (exp_witness_nowrap he herr) j
    (by linarith [(abs_le.mp (hslots j)).1])
  have hd := exp_witness_div_lt herr
  refine ⟨fun x => by simp [expApprox], ?_, ?_⟩
  · have h := hb ⟨0, by decide⟩
    rw [show expSlots (1 / 4) (-(1 / 4)) ⟨0, by decide⟩ = 1 / 4 by simp [expSlots]] at h
    refine h.trans_lt ?_
    norm_num
    linarith
  · have h := hb ⟨1, by decide⟩
    rw [show expSlots (1 / 4) (-(1 / 4)) ⟨1, by decide⟩ = -(1 / 4) by simp [expSlots]] at h
    refine h.trans_lt ?_
    norm_num
    linarith

-- Domain and non-exactness witness: outside `-(2 ^ r : ℝ) < x` positivity can fail
-- (`expApprox 0 (-2) = -1 < 0 < Real.exp (-2)`), while inside it positivity holds and the bound
-- can be strict (`0 < expApprox 1 1 = 9 / 4 < Real.exp 1`; `x = 0` is exact).
private example :
    expApprox 0 (-2) < 0 ∧ 0 < Real.exp (-2) ∧ 0 < expApprox 1 1 ∧ expApprox 1 1 < Real.exp 1 := by
  refine ⟨by norm_num [expApprox], Real.exp_pos _, expApprox_pos (by norm_num), ?_⟩
  have h : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  norm_num [expApprox]
  nlinarith

end Cslib.Crypto.RLWE.CKKS
