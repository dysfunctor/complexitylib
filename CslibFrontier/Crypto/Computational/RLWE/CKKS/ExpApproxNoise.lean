/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpApprox
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for CKKS Repeated Squaring and Exponential

Probabilistic approximate decoding-error games, tail union bounds, independent sub-Gaussian
specializations, and exact `= 1` polynomial input-noise-shift sharpness for leveled CKKS repeated
squaring (`ckksRepeatSquare`) and exponential approximation (`ckksExp`) on top of
`CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpApprox` (background: [CheonKimKimSong2017],
[Hoeffding1963], [Vershynin2018]):

1. **Decoding-error games** (`ckksRepeatSquareErrorGame`, `ckksExpErrorGame`): reuse
   `CKKS.ckksWindowRelinKeyLaw` from
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/RelinWindowNoise.lean`
   directly on the exact active relinearization-key window `[ℓ + 1, ℓ + r]` when `r = s + 1`, and
   skip relinearization-key sampling entirely when `r = 0` (filling deterministically with
   noiseless `kskEncrypt`).
2. **Union bounds and sub-Gaussian specializations**
   (`succProbability_ckksRepeatSquareErrorGame_le`,
   `succProbability_ckksRepeatSquareErrorGame_le_of_subgaussian`,
   `succProbability_ckksExpErrorGame_le`, `succProbability_ckksExpErrorGame_le_of_subgaussian`):
   compose `toOuterMeasure_relinWindow_bind_le` with `ckksRepeatSquare_phase_and_error_le` and
   `decrypt_ckksExp_error_le`, then specialize all error sources to independent coordinate-product
   sub-Gaussian laws via `toOuterMeasure_polyOfCoeffLaw_mul_le` and
   `toOuterMeasure_embed_poly_le`.
3. **Exact `= 1` polynomial noise-shift sharpness**
   (`succProbability_ckksRepeatSquareErrorGame_shift_eq_one`,
   `succProbability_ckksExpErrorGame_shift_eq_one`): shift the input error law by an arbitrary
   polynomial `shift : Negacyclic ℤ (2 ^ m)` (with zero imaginary embedding coordinates for
   real-input `ckksExp`) via `toOuterMeasure_shift_embed_bind_le` and
   `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp`, forcing failure probability `1` for all
   `r : ℕ`, including `r = 0`.

## Scope

* All bounds feed deterministic entrywise `ℓ_∞` tail events into the worst-case canonical-embedding
  envelopes `ckksRepeatSquare_phase_and_error_le` and `decrypt_ckksExp_error_le`.
* At `r = 0`, `ckksRepeatSquare` performs zero multiplications and zero rescalings, so
  `succProbability_ckksRepeatSquareErrorGame_le` and its sub-Gaussian specialization guard
  `hs`/`hsub_s` and `hrlk`/`hsub_rlk` on `r ≠ 0 →`, dropping `δ_s` and all `δ_rlk` terms (while
  retaining `hM` for the no-wrap decryption check).
  `ckksExp` still evaluates `ckksExpBase` at `r = 0`, so `succProbability_ckksExpErrorGame_le`
  retains `hs` (used by `ckksLinCombRescale`) while guarding `hrlk`/`hsub_rlk` on `r ≠ 0 →`.
* Sub-Gaussian theorems impose no positivity assumption on variance proxies `σ_* : ℝ≥0`. At
  `σ = 0`, Lean's division yields the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* Variance-based noise propagation, range reduction, computational hardness assumptions, circular
  security, and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksRepeatSquareErrorGame`: probabilistic approximate decoding-error
  game for `r` materialized homomorphic squarings (`ckksRepeatSquare`).
* `Cslib.Crypto.RLWE.CKKS.ckksExpErrorGame`: probabilistic approximate decoding-error game for
  leveled CKKS exponential approximation (`ckksExp`).

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRepeatSquareErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRepeatSquareErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRepeatSquareErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for
  `ckksRepeatSquareErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksExpErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksExpErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksExpErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for `ckksExpErrorGame`.

## References

Background references only.

* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology -- ASIACRYPT 2017, Lecture Notes in Computer
  Science, vol. 10624, pp. 409--437, Springer, 2017][CheonKimKimSong2017].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Games and Shared Tail Helpers -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksRepeatSquare`: samples `s_key`, skips
relinearization keys at `r = 0` and samples the exact active window `Fin (s + 1)` via
`ckksWindowRelinKeyLaw` at `r = s + 1`, samples a uniform mask `a` and error `e_in` at level
`ℓ + r`, evaluates `ckksRepeatSquare`, decrypts at level `ℓ`, and returns `true` iff some slot
exceeds `ε_out` from `z j ^ 2 ^ r`. -/
@[expose] noncomputable def ckksRepeatSquareErrorGame {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (r ℓ : ℕ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin r → PMF (Negacyclic ℤ (2 ^ m)))
    (z : Fin (2 ^ m / 2) → ℂ) (ε_out : ℝ) : Game :=
  let _ : NeZero (P.q (ℓ + r)) := ⟨(P.q_pos _).ne'⟩
  do
    let s_key ← secretLaw
    let rlk ← match r, rlkErrLaw with
      | 0, _ => (pure (fun _ => kskEncrypt P.b 0 0 0 0) :
          PMF ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)))
      | s + 1, rlkErrLaw => ckksWindowRelinKeyLaw P ℓ s s_key rlkErrLaw
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r))) (2 ^ m))
    let e_in ← inErrLaw
    let ct_x := encrypt (castPoly (q := P.q (ℓ + r)) s_key) a
      (encode hm (P.Δ (ℓ + r)) z) e_in
    let ct_out := ckksRepeatSquare P rlk r ℓ ct_x
    pure (decide (∃ j : Fin (2 ^ m / 2),
      ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out j - z j ^ 2 ^ r‖))

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksExp`: samples `s_key`, skips
relinearization keys at `r = 0` and samples the exact active window `Fin (s + 1)` via
`ckksWindowRelinKeyLaw` at `r = s + 1`, samples a uniform mask `a` and error `e_in` at level
`ℓ + r + 1`, evaluates `ckksExp`, decrypts at level `ℓ`, and returns `true` iff some slot exceeds
`ε_out` from `Real.exp (x j)`. -/
@[expose] noncomputable def ckksExpErrorGame {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (r ℓ : ℕ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin r → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  let _ : NeZero (P.q (ℓ + r + 1)) := ⟨(P.q_pos _).ne'⟩
  do
    let s_key ← secretLaw
    let rlk ← match r, rlkErrLaw with
      | 0, _ => (pure (fun _ => kskEncrypt P.b 0 0 0 0) :
          PMF ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)))
      | s + 1, rlkErrLaw => ckksWindowRelinKeyLaw P ℓ s s_key rlkErrLaw
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r + 1))) (2 ^ m))
    let e_in ← inErrLaw
    let ct_x := encrypt (castPoly (q := P.q (ℓ + r + 1)) s_key) a
      (encode hm (P.Δ (ℓ + r + 1)) (fun j => (x j : ℂ))) e_in
    let ct_out := ckksExp P rlk r ℓ ct_x
    pure (decide (∃ j : Fin (2 ^ m / 2),
      ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out j - (Real.exp (x j) : ℂ)‖))

private theorem repeatSquare_decrypt_err_le {m r ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (a : Negacyclic (ZMod (P.q (ℓ + r))) (2 ^ m)) (e_in : Negacyclic ℤ (2 ^ m))
    (z z' : Fin (2 ^ m / 2) → ℂ) {M E : ℝ}
    (hkeys : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (hM : ∀ j, ‖z' j‖ ≤ M)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm (P.Δ (ℓ + r)) z + e_in) j -
      (P.Δ (ℓ + r) : ℂ) * z' j‖ ≤ E)
    (hnowrap : P.Δ ℓ * M ^ 2 ^ r + repeatSquareErr P r ℓ M E < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
      (ckksRepeatSquare P rlk r ℓ (encrypt (castPoly (q := P.q (ℓ + r)) s_key) a
        (encode hm (P.Δ (ℓ + r)) z) e_in)) j - z' j ^ 2 ^ r‖ ≤
      repeatSquareErr P r ℓ M E / P.Δ ℓ := by
  obtain ⟨v', hp', he'⟩ := ckksRepeatSquare_phase_and_error_le P s_key rlk r ℓ hkeys _ _ z'
    (phase_encrypt (castPoly (q := P.q (ℓ + r)) s_key) a _ _) (fun _ => hM) hE
  have hnw i : |(v'.coeffs i : ℝ)| < (P.q ℓ : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v' (fun j' => z' j' ^ 2 ^ r)
      (fun j' => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM j') _) he' i).trans_lt hnowrap
  exact decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ)
    (castPoly (q := P.q ℓ) s_key) _ v' (fun j' => z' j' ^ 2 ^ r) hp' hnw he' j

private theorem exp_shift_decrypt_err_le {m r ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (a : Negacyclic (ZMod (P.q (ℓ + r + 1))) (2 ^ m)) (e_in shift : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) (r₀ : Fin (2 ^ m / 2)) {B E : ℝ}
    (hs : r = 0 → ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hkeys : r ≠ 0 → P.ValidRelinKeys s_key rlk)
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hx' : ∀ j,
      |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + r + 1)| ≤ B)
    (hlow' : -(2 ^ r : ℝ) ≤
      x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re / P.Δ (ℓ + r + 1))
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero)
        (encode hm (P.Δ (ℓ + r + 1)) (fun i => (x i : ℂ)) + e_in) j -
      (P.Δ (ℓ + r + 1) : ℂ) * ((x j : ℂ) +
        (P.Δ (ℓ + r + 1) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤ E)
    (hnowrap : P.Δ ℓ * Real.exp B + ckksExpErr P r ℓ B E < (P.q ℓ : ℝ) / 2) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
      (ckksExp P rlk r ℓ (encrypt (castPoly (q := P.q (ℓ + r + 1)) s_key) a
        (encode hm (P.Δ (ℓ + r + 1)) (fun i => (x i : ℂ))) e_in)) r₀ -
      (Real.exp (x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re /
        P.Δ (ℓ + r + 1)) : ℂ)‖ ≤
      ckksExpErr P r ℓ B E / P.Δ ℓ +
        (x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re / P.Δ (ℓ + r + 1)) ^ 2 /
          2 ^ r * Real.exp (x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re /
            P.Δ (ℓ + r + 1)) := by
  set x' : Fin (2 ^ m / 2) → ℝ := fun j =>
    x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + r + 1)
  have hE' j : ‖embedInt (pow_ne_zero m two_ne_zero)
        (encode hm (P.Δ (ℓ + r + 1)) (fun i => (x i : ℂ)) + e_in) j -
      (P.Δ (ℓ + r + 1) : ℂ) * (x' j : ℂ)‖ ≤ E := by
    simpa only [x', ← real_embed_shift_slot_eq (hreal j)] using hE j
  exact decrypt_ckksExp_error_le P s_key rlk r ℓ hs hkeys _ _ x'
    (phase_encrypt (castPoly (q := P.q (ℓ + r + 1)) s_key) a _ _) hx' hE' hnowrap r₀ hlow'

/-! ### 2. `ckksRepeatSquareErrorGame`: Union Bound, Sub-Gaussian Tail, and Shift Sharpness -/

/-- Tail union bound on `ckksRepeatSquareErrorGame`. At `r = 0`, the secret and
relinearization-key premises are dropped (leaving only `δ_in`). -/
theorem succProbability_ckksRepeatSquareErrorGame_le {m r ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin r → PMF (Negacyclic ℤ (2 ^ m)))
    (z : Fin (2 ^ m / 2) → ℂ) {M E_in ε_out : ℝ}
    (hM : ∀ j, ‖z j‖ ≤ M)
    (hnowrap : P.Δ ℓ * M ^ 2 ^ r +
      repeatSquareErr P r ℓ M (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : repeatSquareErr P r ℓ M (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ ≤ ε_out)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin r → ℝ≥0)
    (hs : r ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : r ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k) :
    (ckksRepeatSquareErrorGame hm P r ℓ secretLaw inErrLaw rlkErrLaw z ε_out).succProbability ≤
      (if r = 0 then 0 else δ_s) + δ_in +
        ∑ k : Fin r, (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have hno_of s_key rlk a e_in (hkeys : r ≠ 0 → P.ValidRelinKeys s_key rlk)
      (he_ok : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) e_in j‖ ≤ E_in) :
      ¬ ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksRepeatSquare P rlk r ℓ (encrypt (castPoly (q := P.q (ℓ + r)) s_key) a
          (encode hm (P.Δ (ℓ + r)) z) e_in)) j - z j ^ 2 ^ r‖ := by
    rintro ⟨j, hj⟩
    have hE := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + r)).ne' z e_in 0 he_ok
    simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hE
    have hdec := repeatSquare_decrypt_err_le hm P s_key rlk a e_in z z hkeys hM hE hnowrap j
    linarith
  unfold ckksRepeatSquareErrorGame
  cases r with
  | zero =>
    rw [ite_eq_left rfl]
    simp only [zero_add, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Bind.bind, Pure.pure, PMF.pure_bind]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s_key =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ {true} 0 fun e_in _ he_ok => ?_).trans
          (by simpa only [add_zero] using hin)
    have hno := hno_of s_key (fun _ => kskEncrypt P.b 0 0 0 0) a e_in
      (fun h => absurd rfl h) (not_not.mp he_ok)
    simp only [Nat.add_zero] at hno
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (ite_eq_right hno).le
  | succ s =>
    have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
    rw [ite_eq_right hr]
    refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {true} _ δ_s δ_in δ_rlk
      (hs hr) (hrlk hr) fun s_key rlk hkeys => ?_).trans_eq (by
        push_cast
        ac_rfl)
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ {true} 0 fun e_in _ he_ok => ?_).trans
        (by simpa only [add_zero] using hin)
    have hno := hno_of s_key rlk a e_in (fun _ => hkeys) (not_not.mp he_ok)
    simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      hno, ↓reduceIte, le_rfl]

/-- Independent sub-Gaussian specialization of `succProbability_ckksRepeatSquareErrorGame_le`,
guarding `hsub_s` and `hsub_rlk` on `r ≠ 0 →`. -/
theorem succProbability_ckksRepeatSquareErrorGame_le_of_subgaussian {m r ℓ B_in : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin r → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (z : Fin (2 ^ m / 2) → ℂ) {M ε_out : ℝ}
    (hM : ∀ j, ‖z j‖ ≤ M)
    (hnowrap : P.Δ ℓ * M ^ 2 ^ r +
      repeatSquareErr P r ℓ M (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) <
        (P.q ℓ : ℝ) / 2)
    (hbudget : repeatSquareErr P r ℓ M
      (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ ≤ ε_out)
    (hsub_s : r ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : r ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure) :
    (ckksRepeatSquareErrorGame hm P r ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      z ε_out).succProbability ≤
      (if r = 0 then 0
        else (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))
        + (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin r, P.ksLen (ℓ + 1 + k.val)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksRepeatSquareErrorGame_le hm P _ _ _ z hM hnowrap hbudget _ _ _
    (fun hr => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s hr))
    (toOuterMeasure_embed_poly_le μ_in val_in σ_in hsub_in)
    (fun hr k => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
      (hsub_rlk hr k))).trans_eq ?_
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksRepeatSquareErrorGame` (valid for all
`r : ℕ`, including `r = 0`). -/
theorem succProbability_ckksRepeatSquareErrorGame_shift_eq_one {m r ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin r → PMF (Negacyclic ℤ (2 ^ m)))
    (z : Fin (2 ^ m / 2) → ℂ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {M E_in ε_out : ℝ}
    (hM : ∀ j, ‖z j +
      (P.Δ (ℓ + r) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j‖ ≤ M)
    (hnowrap : P.Δ ℓ * M ^ 2 ^ r +
      repeatSquareErr P r ℓ M (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev : ε_out + repeatSquareErr P r ℓ M (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ <
      ‖(z r₀ + (P.Δ (ℓ + r) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift r₀) ^ 2 ^ r -
        z r₀ ^ 2 ^ r‖)
    (hs : r ≠ 0 → ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : r ≠ 0 → ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksRepeatSquareErrorGame
      (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
      P r ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw z ε_out).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  set z' := fun j => z j + (P.Δ (ℓ + r) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j
  have hex_of s_key rlk a e_in (hkeys : r ≠ 0 → P.ValidRelinKeys s_key rlk)
      (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm (P.Δ (ℓ + r)) z + e_in) j -
        (P.Δ (ℓ + r) : ℂ) * z' j‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E_in) :
      ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksRepeatSquare P rlk r ℓ (encrypt (castPoly (q := P.q (ℓ + r)) s_key) a
          (encode hm (P.Δ (ℓ + r)) z) e_in)) j - z j ^ 2 ^ r‖ := by
    have hdec := repeatSquare_decrypt_err_le hm P s_key rlk a e_in z z' hkeys hM
      hE hnowrap r₀
    exact ⟨r₀, norm_sub_triangle_of_lt hdec hdev⟩
  unfold ckksRepeatSquareErrorGame
  cases r with
  | zero =>
    simp only [Bind.bind, Pure.pure, PMF.pure_bind]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s_key =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + 0)).ne' inErrLaw shift z hin _
          fun e_in hE => ?_
    have hex := hex_of s_key (fun _ => kskEncrypt P.b 0 0 0 0) a e_in
      (fun h => absurd rfl h) hE
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not]
    exact (ite_eq_right (not_not.mpr hex)).le
  | succ s =>
    have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
    refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs hr))
      (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk hr k))
      fun s_key rlk hkeys => ?_).trans_eq ?_
    · refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + (s + 1))).ne' inErrLaw shift z hin _
          fun e_in hE => ?_
      have hex := hex_of s_key rlk a e_in (fun _ => hkeys) hE
      simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
        decide_eq_false_iff_not]
      exact (ite_eq_right (not_not.mpr hex)).le
    · simp only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero]

/-! ### 3. `ckksExpErrorGame`: Union Bound, Sub-Gaussian Tail, and Shift Sharpness -/

/-- Tail union bound on `ckksExpErrorGame`. At `r = 0`, relinearization-key premises are dropped
(leaving `δ_s + δ_in`). -/
theorem succProbability_ckksExpErrorGame_le {m r ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin r → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) {B E_in ε_out : ℝ}
    (hx : ∀ j, |x j| ≤ B) (hlow : ∀ j, -(2 ^ r : ℝ) ≤ x j)
    (hnowrap : P.Δ ℓ * Real.exp B +
      ckksExpErr P r ℓ B (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j, ckksExpErr P r ℓ B (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
      x j ^ 2 / 2 ^ r * Real.exp (x j) ≤ ε_out)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin r → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : r ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k) :
    (ckksExpErrorGame hm P r ℓ secretLaw inErrLaw rlkErrLaw x ε_out).succProbability ≤
      δ_s + δ_in + ∑ k : Fin r, (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have hno_of s_key rlk a e_in (hs_ok : r = 0 → ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
      (hkeys : r ≠ 0 → P.ValidRelinKeys s_key rlk)
      (he_ok : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) e_in j‖ ≤ E_in) :
      ¬ ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksExp P rlk r ℓ (encrypt (castPoly (q := P.q (ℓ + r + 1)) s_key) a
          (encode hm (P.Δ (ℓ + r + 1)) (fun i => (x i : ℂ))) e_in)) j - (Real.exp (x j) : ℂ)‖ := by
    rintro ⟨j, hj⟩
    have hE := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + r + 1)).ne' (fun i => (x i : ℂ))
      e_in 0 he_ok
    simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hE
    have hdec := decrypt_ckksExp_error_le P s_key rlk r ℓ hs_ok hkeys _ _ x
      (phase_encrypt (castPoly (q := P.q (ℓ + r + 1)) s_key) a _ _) hx hE hnowrap j (hlow j)
    linarith [hbudget j]
  unfold ckksExpErrorGame
  cases r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ENNReal.coe_add,
      Bind.bind, Pure.pure, PMF.pure_bind]
    refine (PMF.toOuterMeasure_bind_le_add secretLaw _ _ {true} δ_in fun s_key _ hs_ok =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ {true} 0 fun e_in _ he_ok => ?_).trans
          (by simpa only [add_zero] using hin)).trans (add_le_add hs le_rfl)
    have hno := hno_of s_key (fun _ => kskEncrypt P.b 0 0 0 0) a e_in
      (fun _ => not_not.mp hs_ok) (fun h => absurd rfl h) (not_not.mp he_ok)
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (ite_eq_right hno).le
  | succ s =>
    have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
    refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {true} _ δ_s δ_in δ_rlk
      hs (hrlk hr) fun s_key rlk hkeys => ?_).trans_eq (by
        push_cast
        ac_rfl)
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ {true} 0 fun e_in _ he_ok => ?_).trans
        (by simpa only [add_zero] using hin)
    have hno := hno_of s_key rlk a e_in (fun h => absurd h hr)
      (fun _ => hkeys) (not_not.mp he_ok)
    simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      hno, ↓reduceIte, le_rfl]

/-- Independent sub-Gaussian specialization of `succProbability_ckksExpErrorGame_le` across
secret, input error, and active relinearization keys (the latter guarded by `r ≠ 0 →`). -/
theorem succProbability_ckksExpErrorGame_le_of_subgaussian {m r ℓ B_in : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin r → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (x : Fin (2 ^ m / 2) → ℝ) {B ε_out : ℝ}
    (hx : ∀ j, |x j| ≤ B) (hlow : ∀ j, -(2 ^ r : ℝ) ≤ x j)
    (hnowrap : P.Δ ℓ * Real.exp B +
      ckksExpErr P r ℓ B (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) <
        (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j, ckksExpErr P r ℓ B (((2 ^ m : ℕ) : ℝ) / 2 +
        ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ + x j ^ 2 / 2 ^ r * Real.exp (x j) ≤ ε_out)
    (hsub_s : ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : r ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure) :
    (ckksExpErrorGame hm P r ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_out).succProbability ≤
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
      ((∑ k : Fin r, P.ksLen (ℓ + 1 + k.val)) * 2 ^ m : ℕ) *
        Real.toNNReal (2 *
          Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksExpErrorGame_le hm P _ _ _ x hx hlow hnowrap hbudget _ _ _
    (toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound hsub_s)
    (toOuterMeasure_embed_poly_le μ_in val_in σ_in hsub_in)
    (fun hr k => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
      (hsub_rlk hr k))).trans_eq ?_
  simp only [← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksExpErrorGame` (valid for all `r : ℕ`,
including `r = 0`): shifting `inErrLaw` by any `shift : Negacyclic ℤ (2 ^ m)` whose canonical
embedding is purely real (`hreal`) moves real slot `j` from `x j` to
`x j + (embedInt shift j).re / P.Δ (ℓ + r + 1)`, forcing failure probability `1` when some slot
`r₀` (entailing `1 ≤ m`) exceeds the combined decoding and approximation envelope. -/
theorem succProbability_ckksExpErrorGame_shift_eq_one {m r ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin r → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {B E_in ε_out : ℝ}
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hx' : ∀ j,
      |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + r + 1)| ≤ B)
    (hlow' : -(2 ^ r : ℝ) ≤
      x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re / P.Δ (ℓ + r + 1))
    (hnowrap : P.Δ ℓ * Real.exp B +
      ckksExpErr P r ℓ B (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev : ε_out + ckksExpErr P r ℓ B (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re / P.Δ (ℓ + r + 1)) ^ 2 /
          2 ^ r *
        Real.exp (x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re / P.Δ (ℓ + r + 1)) <
      ‖(Real.exp (x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re /
          P.Δ (ℓ + r + 1)) : ℂ) - (Real.exp (x r₀) : ℂ)‖)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : r ≠ 0 → ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksExpErrorGame
      (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
      P r ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw x ε_out).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hex_of s_key rlk a e_in (hs_ok : r = 0 → ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
      (hkeys : r ≠ 0 → P.ValidRelinKeys s_key rlk)
      (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero)
          (encode hm (P.Δ (ℓ + r + 1)) (fun i => (x i : ℂ)) + e_in) j -
        (P.Δ (ℓ + r + 1) : ℂ) * ((x j : ℂ) +
          (P.Δ (ℓ + r + 1) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤
        ((2 ^ m : ℕ) : ℝ) / 2 + E_in) :
      ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksExp P rlk r ℓ (encrypt (castPoly (q := P.q (ℓ + r + 1)) s_key) a
          (encode hm (P.Δ (ℓ + r + 1)) (fun i => (x i : ℂ))) e_in)) j - (Real.exp (x j) : ℂ)‖ := by
    have hdec := exp_shift_decrypt_err_le hm P s_key rlk a e_in shift x r₀ hs_ok hkeys hreal
      hx' hlow' hE hnowrap
    exact ⟨r₀, norm_sub_triangle_of_lt hdec (by rwa [add_assoc] at hdev)⟩
  unfold ckksExpErrorGame
  cases r with
  | zero =>
    simp only [Bind.bind, Pure.pure, PMF.pure_bind]
    refine (PMF.toOuterMeasure_bind_le_add secretLaw _ _ {false} 0 fun s_key _ hs_ok =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + 0 + 1)).ne' inErrLaw shift
          (fun i => (x i : ℂ)) hin _ fun e_in hE => ?_).trans
      (by simpa only [add_zero, ENNReal.coe_zero] using
        ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    have hex := hex_of s_key (fun _ => kskEncrypt P.b 0 0 0 0) a e_in
      (fun _ => not_not.mp hs_ok) (fun h => absurd rfl h) hE
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not]
    exact (ite_eq_right (not_not.mpr hex)).le
  | succ s =>
    have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
    refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
      (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk hr k))
      fun s_key rlk hkeys => ?_).trans_eq ?_
    · refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + (s + 1) + 1)).ne' inErrLaw shift
          (fun i => (x i : ℂ)) hin _ fun e_in hE => ?_
      have hex := hex_of s_key rlk a e_in (fun h => absurd h hr) (fun _ => hkeys) hE
      simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
        decide_eq_false_iff_not]
      exact (ite_eq_right (not_not.mpr hex)).le
    · simp only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero]

/-! ### 4. Non-Degenerate, `r = 0` Boundary, and Complex-Squaring Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witCoinVal (ω i)

private theorem witCoinPolyLaw_supp (p : Negacyclic ℤ (2 ^ 2)) (hp : p ∈ witCoinPolyLaw.support)
    (i : Fin (2 ^ 2)) : |p.coeffs i| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [witCoinVal]
  cases ω i <;> decide

private theorem witCoinPolyLaw_embed_supp (p : Negacyclic ℤ (2 ^ 2))
    (hp : p ∈ witCoinPolyLaw.support) (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero) p j‖ ≤ ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ) :=
  norm_embedInt_le (pow_ne_zero 2 two_ne_zero) p
    (fun i => by exact_mod_cast witCoinPolyLaw_supp p hp i) j

private theorem witSubgaussian :
    ∀ _ : Fin (2 ^ 2), HasSubgaussianMGF (fun y => (witCoinVal y : ℝ)) (1 ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
  Probability.PMF.hasSubgaussianMGF_fairBoolCoin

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
  kskBound := 5
  secretBound := 5
  freshBound := 20

private theorem wit_embedInt_zsmul (c : ℤ) (j : Fin (2 ^ 2 / 2)) :
    embedInt (pow_ne_zero 2 two_ne_zero) (c • (1 : Negacyclic ℤ (2 ^ 2))) j = (c : ℂ) := by
  rw [map_zsmul, map_one]
  simp

private theorem witExp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  linarith [(abs_le.mp hb).2]

private theorem witExp_budgets :
    ckksExpErr witParams 2 0 (3 / 2) (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) <
      (2 : ℝ) ^ 20 ∧
    witParams.Δ 0 * Real.exp (1 / 2) +
      ckksExpErr witParams 2 0 (1 / 2) (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) <
        (witParams.q 0 : ℝ) / 2 ∧
    witParams.Δ 0 * Real.exp (3 / 2) +
      ckksExpErr witParams 2 0 (3 / 2) (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) <
        (witParams.q 0 : ℝ) / 2 ∧
    ckksExpErr witParams 2 0 (1 / 2) (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) /
      witParams.Δ 0 + 1 / 8 ≤ 1 / 4 := by
  have h1 : ckksExpErr witParams 2 0 (1 / 2) (2 + 20) < (2 : ℝ) ^ 20 := by
    simp only [ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr, rescaleNoise,
      witParams, Fin.sum_univ_one]
    norm_num
  have h2 : ckksExpErr witParams 2 0 (3 / 2) (2 + 20) < (2 : ℝ) ^ 20 := by
    simp only [ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr, rescaleNoise,
      witParams, Fin.sum_univ_one]
    norm_num
  have he12 := witExp_half_lt_two
  have he32 : Real.exp (3 / 2) < 8 := by
    have hpow : Real.exp (1 / 2) ^ 3 < (2 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he12 (Real.exp_pos _).le (by decide)
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    exact hpow
  simp only [witParams] at h1 h2 ⊢
  norm_num at h1 h2 ⊢
  exact ⟨h2, by linarith, by linarith, by linarith⟩

private theorem witSubgaussTail_lt_one :
    (((2 ^ 2 : ℕ) : ℝ≥0) *
      Real.toNNReal (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
    ((2 ^ 2 : ℕ) : ℝ≥0) *
      Real.toNNReal (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
    (((∑ k : Fin 2, witParams.ksLen (0 + 1 + k.val)) * 2 ^ 2 : ℕ) : ℝ≥0) *
      Real.toNNReal (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) : ℝ≥0) < 1 := by
  have he : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 10000 := by
    have h1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = (18 : ℕ) * (-1 : ℝ) by norm_num,
      Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (by positivity) h1 18).trans (by norm_num)
  have hsum : ∑ k : Fin 2, witParams.ksLen (0 + 1 + k.val) = 17 := by decide
  rw [hsum, ← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at he ⊢
  linarith

-- Witness 1 (`ckksExpErrorGame`, `r = 2`): non-constant slots `(-1/2, 1/2)` with fair `±1` coin
-- secret/input/RLK laws (`σ = 1`, `B = 5`, `ε_out = 1 / 4`): strictly `< 1` via sub-Gaussian
-- union bound, and exact `= 1` under shift `+(2 ^ 30) • 1` (perturbing slot 0 from `-1/2` to
-- `1/2`, exact gap `exp (1/2) - exp (-1/2) > 5/6`).
private example :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then -(1 / 2) else 1 / 2
    x ⟨0, by decide⟩ ≠ x ⟨1, by decide⟩ ∧
      (ckksExpErrorGame (by decide) witParams 2 0 witCoinPolyLaw witCoinPolyLaw
        (fun _ => witCoinPolyLaw) x (1 / 4)).succProbability < 1 ∧
      (ckksExpErrorGame (by decide) witParams 2 0 witCoinPolyLaw
        (witCoinPolyLaw.map (· + (2 ^ 30 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))))
        (fun _ => witCoinPolyLaw) x (1 / 4)).succProbability = 1 := by
  intro x
  obtain ⟨hE2, hnw1, hnw2, hbud0⟩ := witExp_budgets
  have hx j : |x j| ≤ 1 / 2 := by fin_cases j <;> norm_num [x]
  refine ⟨by norm_num [x], lt_of_le_of_lt
    (succProbability_ckksExpErrorGame_le_of_subgaussian (by decide) witParams
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
      x hx (fun j => by linarith [(abs_le.mp (hx j)).1]) hnw1
      (fun j => by
        have hxj : x j ^ 2 / 2 ^ 2 * Real.exp (x j) ≤ 1 / 8 := by
          have hsq : x j ^ 2 ≤ 1 / 4 := by fin_cases j <;> norm_num [x]
          have hex : Real.exp (x j) ≤ 2 :=
            (Real.exp_le_exp.mpr (abs_le.mp (hx j)).2).trans witExp_half_lt_two.le
          nlinarith [Real.exp_pos (x j)]
        linarith [hbud0])
      witSubgaussian witSubgaussian (fun _ _ => witSubgaussian)) witSubgaussTail_lt_one, ?_⟩
  refine succProbability_ckksExpErrorGame_shift_eq_one witParams witCoinPolyLaw witCoinPolyLaw
    (fun _ => witCoinPolyLaw) x ((2 ^ 30 : ℤ) • 1) ⟨0, by decide⟩
    (fun j => by
      rw [wit_embedInt_zsmul]
      simp)
    (fun j => by
      rw [wit_embedInt_zsmul]
      fin_cases j <;> norm_num [x, witParams])
    (by
      rw [wit_embedInt_zsmul]
      norm_num [x, witParams]) hnw2 ?_
    witCoinPolyLaw_supp witCoinPolyLaw_embed_supp (fun _ _ => witCoinPolyLaw_supp)
  rw [wit_embedInt_zsmul]
  have hlo : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hhi : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hlo).trans_eq (by norm_num)
  simp only [x, witParams] at hE2 ⊢
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  norm_num at hE2 ⊢
  rw [abs_of_nonneg (by linarith)]
  linarith

-- Witness 2 (`r = 0` boundary): `ckksExpErrorGame` drops an arbitrary unbounded `rlkErrLaw`
-- and yields `≤ 0` for clean `s_key` and `e_in`; `ckksRepeatSquareErrorGame` drops both
-- `secretLaw` and `rlkErrLaw` (arbitrary unbounded `PMF`s) and yields `≤ 0` for clean `e_in`.
private example (secretLaw : PMF (Negacyclic ℤ (2 ^ 2)))
    (rlkErrLaw : Fin 0 → PMF (Negacyclic ℤ (2 ^ 2))) :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then 1 / 4 else -(1 / 4)
    (ckksExpErrorGame (by decide) witParams 0 0 witCoinPolyLaw witCoinPolyLaw rlkErrLaw x
        (1 / 4)).succProbability ≤ 0 ∧
      (ckksRepeatSquareErrorGame (by decide) witParams 0 0 secretLaw witCoinPolyLaw rlkErrLaw
        (fun j => (x j : ℂ)) (1 / 4)).succProbability ≤ 0 := by
  intro x
  have hx j : |x j| ≤ 1 / 4 := by fin_cases j <;> norm_num [x]
  refine ⟨?_, ?_⟩
  · have hE0 : ckksExpErr witParams 0 0 (1 / 4) (2 + 20) < (2 : ℝ) ^ 20 := by
      simp only [ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, rescaleNoise,
        witParams, Fin.sum_univ_one]
      norm_num
    have he14 : Real.exp (1 / 4) < 2 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans_lt witExp_half_lt_two
    have h := succProbability_ckksExpErrorGame_le (by decide) (r := 0) (ℓ := 0) witParams
      witCoinPolyLaw witCoinPolyLaw rlkErrLaw x (B := 1 / 4) (E_in := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ))
      (ε_out := 1 / 4) hx (fun j => by linarith [(abs_le.mp (hx j)).1])
      (by
        simp only [witParams] at hE0 ⊢
        norm_num at hE0 ⊢
        linarith)
      (fun j => by
        have hsq : x j ^ 2 ≤ 1 / 16 := by fin_cases j <;> norm_num [x]
        have hex : Real.exp (x j) ≤ 2 :=
          (Real.exp_le_exp.mpr (abs_le.mp (hx j)).2).trans he14.le
        simp only [witParams] at hE0 ⊢
        norm_num at hE0 ⊢
        nlinarith [Real.exp_pos (x j)])
      0 0 (fun _ => 100)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoinPolyLaw_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoinPolyLaw_embed_supp)
      (fun h => absurd rfl h)
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using h
  · have h := succProbability_ckksRepeatSquareErrorGame_le (by decide) (r := 0) (ℓ := 0) witParams
      secretLaw witCoinPolyLaw rlkErrLaw (fun j => (x j : ℂ)) (M := 1)
      (E_in := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) (ε_out := 1 / 4)
      (fun j => by fin_cases j <;> norm_num [x])
      (by
        simp only [repeatSquareErr, witParams]
        norm_num)
      (by
        simp only [repeatSquareErr, witParams]
        norm_num)
      100 0 (fun _ => 100) (fun h => absurd rfl h)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoinPolyLaw_embed_supp)
      (fun h => absurd rfl h)
    simpa only [↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using h

private theorem witSquare_budgets :
    repeatSquareErr witParams 2 0 (3 / 2)
        (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < (2 : ℝ) ^ 20 ∧
      witParams.Δ 0 * (1 : ℝ) ^ 2 ^ 2 +
        repeatSquareErr witParams 2 0 1 (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) <
          (witParams.q 0 : ℝ) / 2 ∧
      witParams.Δ 0 * (3 / 2 : ℝ) ^ 2 ^ 2 +
        repeatSquareErr witParams 2 0 (3 / 2)
          (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < (witParams.q 0 : ℝ) / 2 ∧
      repeatSquareErr witParams 2 0 1
        (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) / witParams.Δ 0 ≤ 1 / 4 := by
  have hE1 : repeatSquareErr witParams 2 0 1 (2 + 20) < (2 : ℝ) ^ 20 := by
    simp only [repeatSquareErr, mulRescaleErr, rescaleNoise, witParams]
    norm_num
  have hE2 : repeatSquareErr witParams 2 0 (3 / 2) (2 + 20) < (2 : ℝ) ^ 20 := by
    simp only [repeatSquareErr, mulRescaleErr, rescaleNoise, witParams]
    norm_num
  simp only [witParams] at hE1 hE2 ⊢
  norm_num at hE1 hE2 ⊢
  exact ⟨hE2, by linarith, by linarith, by linarith⟩

-- Witness 3 (`ckksRepeatSquareErrorGame`, `r = 2`, complex slots): `(1/2, I)` has distinct
-- fourth powers `(1/16, 1)`; strictly `< 1` via sub-Gaussian union bound and exact `= 1` under
-- shift `+(2 ^ 29) • 1` (perturbing slot 0 from `1/2` to `1`, gap `15 / 16`).
private example :
    let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else Complex.I
    z ⟨0, by decide⟩ ^ 2 ^ 2 ≠ z ⟨1, by decide⟩ ^ 2 ^ 2 ∧
      (ckksRepeatSquareErrorGame (by decide) witParams 2 0 witCoinPolyLaw witCoinPolyLaw
        (fun _ => witCoinPolyLaw) z (1 / 4)).succProbability < 1 ∧
      (ckksRepeatSquareErrorGame (by decide) witParams 2 0 witCoinPolyLaw
        (witCoinPolyLaw.map (· + (2 ^ 29 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))))
        (fun _ => witCoinPolyLaw) z (1 / 4)).succProbability = 1 := by
  intro z
  obtain ⟨hE2, hnw1, hnw2, hbud⟩ := witSquare_budgets
  refine ⟨by norm_num [z], lt_of_le_of_lt
    (succProbability_ckksRepeatSquareErrorGame_le_of_subgaussian (by decide) witParams
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
      z (fun j => by fin_cases j <;> norm_num [z]) hnw1 hbud
      (fun _ => witSubgaussian) witSubgaussian (fun _ _ => witSubgaussian))
    (by
      rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
      simpa only [witParams, NNReal.coe_one] using witSubgaussTail_lt_one), ?_⟩
  refine succProbability_ckksRepeatSquareErrorGame_shift_eq_one witParams witCoinPolyLaw
    witCoinPolyLaw (fun _ => witCoinPolyLaw) z ((2 ^ 29 : ℤ) • 1) ⟨0, by decide⟩
    (fun j => by
      rw [wit_embedInt_zsmul]
      fin_cases j
      · norm_num [z, witParams]
      · have hnorm : ‖Complex.I + (1 / 2 : ℂ)‖ ≤ 3 / 2 := by
          have h := norm_add_le Complex.I (1 / 2 : ℂ)
          norm_num [Complex.norm_real] at h
          linarith
        have hhalf : (witParams.Δ (0 + 2) : ℂ)⁻¹ * ((2 ^ 29 : ℤ) : ℂ) = (1 / 2 : ℂ) := by
          simp only [witParams]
          push_cast
          norm_num
        simpa only [z, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hhalf] using hnorm)
    hnw2 ?_ (fun _ => witCoinPolyLaw_supp) witCoinPolyLaw_embed_supp
    (fun _ _ => witCoinPolyLaw_supp)
  rw [wit_embedInt_zsmul]
  simp only [z, witParams] at hE2 ⊢
  norm_num at hE2 ⊢
  linarith

end Cslib.Crypto.RLWE.CKKS
