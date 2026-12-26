/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Softmax
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Game for Leveled CKKS Softmax

Probabilistic approximate decoding-error game, tail union bound, independent sub-Gaussian
specialization, and exact `= 1` polynomial input-noise-shift sharpness for leveled homomorphic
CKKS softmax (`ckksSoftmax`) on top of `CslibFrontier.Crypto.Computational.RLWE.CKKS.Softmax`
(background: [CheonKimKimSong2017], [Hoeffding1963], [Vershynin2018]):

1. **Decoding-error game** (`ckksSoftmaxDecodeErrorGame`): samples the secret `s_key`, the exact
   contiguous active relinearization-key window `[ℓ + 1, ℓ + 1 + r_inv + r_exp]` of width
   `r_inv + r_exp + 1` via `ckksWindowRelinKeyLaw` (outer `mulRescale` at `ℓ + 1`, `ckksInv` at
   `ℓ + 2, ..., ℓ + 1 + r_inv`, and `ckksExp` at `ℓ + 1 + r_inv + 1, ..., ℓ + 1 + r_inv + r_exp`,
   skipping the unread top level `ℓ + 1 + r_inv + r_exp + 1`), conditional rotation keys on
   `Fin (m - 1)` at level `ℓ + 1 + r_inv` only when `r_inv ≠ 0` (via `Probability.PMF.pi` and
   `kskLaw`, returning the all-zero key family when `r_inv = 0`), a uniform fresh mask `a`, and an
   integer input error `e_in` at level `ℓ + 1 + r_inv + r_exp + 1`; encrypts the encoded real logit
   vector `x`, evaluates `ckksSoftmax`, and returns `true` iff some slot `j : Fin (2 ^ m / 2)`
   exceeds `ε_out` from `Cslib.ForMathlib.softmax x j`.
2. **Union bound and sub-Gaussian specialization** (`succProbability_ckksSoftmaxDecodeErrorGame_le`,
   `succProbability_ckksSoftmaxDecodeErrorGame_le_of_subgaussian`): composes
   `toOuterMeasure_relinWindow_bind_le` and `toOuterMeasure_pi_kskLaw_bind_le` with
   `decrypt_ckksSoftmax_error_le`, then specializes to independent coordinate-product sub-Gaussian
   laws via `toOuterMeasure_polyOfCoeffLaw_mul_le` and `toOuterMeasure_embed_poly_le`.
3. **Exact `= 1` polynomial noise-shift sharpness**
   (`succProbability_ckksSoftmaxDecodeErrorGame_shift_eq_one`): shifts `inErrLaw` by a polynomial
   `shift : Negacyclic ℤ (2 ^ m)` with real canonical embedding via
   `toOuterMeasure_shift_embed_bind_le` and `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp`,
   forcing failure probability `1` whenever some slot `j₀` (entailing `1 ≤ m`) moves `softmax x j₀`
   beyond the combined decoding and approximation envelope.

## Scope

* All bounds feed deterministic entrywise `ℓ_∞` tail events into the worst-case canonical-embedding
  envelope `decrypt_ckksSoftmax_error_le`.
* Because `Fin (2 ^ 0 / 2)` is empty, `ckksSoftmaxDecodeErrorGame` needs no outer `if m = 0` branch
  (the `∃ j` predicate is vacuously `false`, so the success probability is `0` at `m = 0`), and no
  `if m ≤ 1` branch is used for rotation keys (`Fin (m - 1)` is already empty for `m ≤ 1`, so
  `Probability.PMF.pi` is a point mass charging `0`). The rotation-key tail premise is guarded by
  `1 < m → r_inv ≠ 0 →`, the denominator-radius premise `hM_y` by `m ≠ 0 → r_inv ≠ 0 →`, and the
  remaining secret/input/RLK/no-wrap premises by `m ≠ 0 →` (while `hx`, `hlow`, and `hbudget` are
  already vacuously satisfied at `m = 0`).
* Sub-Gaussian theorems impose no positivity guard on variance proxies `σ_* : ℝ≥0`. At `σ = 0`,
  Lean's division yields the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* Variance-based noise propagation, optimal shift selection, computational security reductions, and
  circular security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksSoftmaxDecodeErrorGame`: probabilistic approximate decoding-error
  game for leveled homomorphic CKKS softmax (`ckksSoftmax`).

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSoftmaxDecodeErrorGame_le`: tail union bound over
  secret, input error, active relinearization keys, and conditional rotation keys.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSoftmaxDecodeErrorGame_le_of_subgaussian`:
  independent coordinate-product sub-Gaussian specialization.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSoftmaxDecodeErrorGame_shift_eq_one`: exact `= 1`
  failure probability under a real-embedded integer input-noise shift.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  pp. 409--437, Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open Cslib.ForMathlib (softmax)
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game and Shared Key-Sampling Helper -/

/-- Probabilistic approximate decoding-error game for `ckksSoftmax`: samples `s_key`, the
`r_inv + r_exp + 1` active relinearization keys at levels `ℓ + 1, ..., ℓ + 1 + r_inv + r_exp` via
`ckksWindowRelinKeyLaw`, conditional power-of-5 rotation keys on `Fin (m - 1)` at level
`ℓ + 1 + r_inv` when `r_inv ≠ 0`, a uniform fresh mask `a`, and an integer input error `e_in` at
level `ℓ + 1 + r_inv + r_exp + 1`; encrypts the encoded logit vector `x`, runs `ckksSoftmax`, and
returns `true` iff some slot exceeds `ε_out` from `softmax x j`. -/
@[expose] noncomputable def ckksSoftmaxDecodeErrorGame {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv ℓ : ℕ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r_inv + r_exp + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (c : ℝ) (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  let ℓ_sum := ℓ + 1 + r_inv
  let ℓ_top := ℓ + 1 + r_inv + r_exp + 1
  let _ : NeZero (P.q ℓ_sum) := ⟨(P.q_pos ℓ_sum).ne'⟩
  let _ : NeZero (P.q ℓ_top) := ⟨(P.q_pos ℓ_top).ne'⟩
  let m_x : Negacyclic ℤ (2 ^ m) :=
    if hm : 1 ≤ m then encode hm (P.Δ ℓ_top) (fun j => (x j : ℂ)) else 0
  do
    let s_key ← secretLaw
    let rlk ← ckksWindowRelinKeyLaw P ℓ (r_inv + r_exp) s_key rlkErrLaw
    let rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ_sum) (P.ksLen ℓ_sum) ←
      if r_inv ≠ 0 then
        Probability.PMF.pi fun r : Fin (m - 1) =>
          let sk : Negacyclic (ZMod (P.q ℓ_sum)) (2 ^ m) := castPoly s_key
          kskLaw (P.ksLen ℓ_sum) P.b (rotErrLaw.map (castPoly (q := P.q ℓ_sum))) sk
            (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
              (odd_powMod_five m (2 ^ r.val)) sk)
      else
        PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m))
    let e_in ← inErrLaw
    let ct_x := encrypt (castPoly (q := P.q ℓ_top) s_key) a m_x e_in
    let ct_out := ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c ct_x
    pure (@decide (∃ j : Fin (2 ^ m / 2),
      ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out j - (softmax x j : ℂ)‖)
      (Classical.propDecidable _))

private theorem toOuterMeasure_softmaxRot_bind_le {m r_inv ℓ : ℕ} (P : LeveledParams m)
    [NeZero (P.q (ℓ + 1 + r_inv))] (s_key : Negacyclic ℤ (2 ^ m))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (ev : Set Bool) (δ_rot err : ℝ≥0)
    (hrot : 1 < m → r_inv ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rot)
    (cont : (Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1 + r_inv)) (P.ksLen (ℓ + 1 + r_inv))) →
      PMF Bool)
    (hgood : ∀ rotKeys (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + 1 + r_inv)) → Negacyclic ℤ (2 ^ m)),
      (r_inv ≠ 0 → ∀ r : Fin (m - 1),
        IsKSK P.b (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key)
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
            (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q (ℓ + 1 + r_inv)) s_key))
          (rotKeys r) (e_rot r)) →
      (r_inv ≠ 0 → ∀ r j i, |(e_rot r j).coeffs i| ≤ (P.kskBound : ℤ)) →
      (cont rotKeys).toOuterMeasure ev ≤ err) :
    (if r_inv ≠ 0 then
        (Probability.PMF.pi fun r : Fin (m - 1) =>
          let sk : Negacyclic (ZMod (P.q (ℓ + 1 + r_inv))) (2 ^ m) := castPoly s_key
          kskLaw (P.ksLen (ℓ + 1 + r_inv)) P.b
            (rotErrLaw.map (castPoly (q := P.q (ℓ + 1 + r_inv)))) sk
            (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
              (odd_powMod_five m (2 ^ r.val)) sk)).bind cont
      else (PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩).bind cont).toOuterMeasure ev ≤
      ((if r_inv ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 1 + r_inv) : ℝ≥0) * δ_rot
        else 0) + err : ℝ≥0) := by
  by_cases hr : r_inv = 0
  · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, PMF.pure_bind]
    exact hgood _ (fun _ _ => 0) (fun h => absurd hr h) (fun h => absurd hr h)
  · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
    refine (toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBound (fun _ => rotErrLaw) _ _
      (fun _ => δ_rot) (fun r => hrot (Nat.lt_of_sub_pos (Nat.zero_lt_of_lt r.isLt)) hr) ev
      cont (errRest := err) fun rotKeys hks => ?_).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
    choose e_rot hrot_ok he_rot_ok using hks
    exact hgood rotKeys e_rot (fun _ => hrot_ok) (fun _ => he_rot_ok)

/-! ### 2. Tail Union Bound, Sub-Gaussian Specialization, and Shift Sharpness -/

/-- Tail union bound on `ckksSoftmaxDecodeErrorGame`. Collapses to `0` at `m = 0`; charges `δ_s`,
`δ_in`, the `r_inv + r_exp + 1` active relinearization-key levels, and (only when `r_inv ≠ 0`) the
`m - 1` rotation keys at level `ℓ + 1 + r_inv` (guarding `hrot` on `1 < m → r_inv ≠ 0 →`). -/
theorem succProbability_ckksSoftmaxDecodeErrorGame_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r_inv + r_exp + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (c : ℝ) (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in ε_out : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hlow : ∀ i, -(2 ^ r_exp : ℝ) ≤ x i - c)
    (hM_y : m ≠ 0 → r_inv ≠ 0 → |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j : Fin (2 ^ m / 2),
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        expApprox r_exp (x j - c) *
          (|1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)) +
        (∑ i : Fin (2 ^ m / 2), ((x i - c) ^ 2 / 2 ^ r_exp) * Real.exp (x i - c)) /
          ∑ i : Fin (2 ^ m / 2), Real.exp (x i - c) ≤ ε_out)
    (δ_s δ_in δ_rot : ℝ≥0) (δ_rlk : Fin (r_inv + r_exp + 1) → ℝ≥0)
    (hs : m ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k)
    (hrot : 1 < m → r_inv ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rot) :
    (ckksSoftmaxDecodeErrorGame P r_exp r_inv ℓ secretLaw inErrLaw rlkErrLaw rotErrLaw c x
      ε_out).succProbability ≤
      if m = 0 then 0
      else
        δ_s + δ_in +
          ∑ k : Fin (r_inv + r_exp + 1), (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k +
          if r_inv ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 1 + r_inv) : ℝ≥0) * δ_rot
          else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold ckksSoftmaxDecodeErrorGame
  by_cases hm0 : m = 0
  · subst hm0
    have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
      fun _ ⟨j, _⟩ => Fin.elim0 j
    dsimp only
    simp only [hfalse, decide_false, ↓reduceIte, Bind.bind, Pure.pure, PMF.bind_const, ite_self,
      PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, Bool.false_eq_true, ENNReal.coe_zero,
      le_refl]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let _ : NeZero (P.q (ℓ + 1 + r_inv)) := ⟨(P.q_pos _).ne'⟩
    simp only [hm0, ↓reduceIte, hm, ↓reduceDIte, Bind.bind, Pure.pure]
    refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {true} _ δ_s
      ((if r_inv ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 1 + r_inv) : ℝ≥0) * δ_rot else 0) +
        δ_in) δ_rlk (hs hm0) (hrlk hm0) fun s_key rlk hkeys => ?_).trans_eq (by
          push_cast
          ac_rfl)
    refine toOuterMeasure_softmaxRot_bind_le (ℓ := ℓ) P s_key rotErrLaw {true} δ_rot δ_in hrot _
      fun rotKeys e_rot hrot_ok he_rot_ok => ?_
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ _ {true} (err := 0) (hin hm0)
        fun e_in he_ok => ?_).trans_eq (by rw [add_zero])
    have hE := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 1 + r_inv + r_exp + 1)).ne'
      (fun j => (x j : ℂ)) e_in 0 he_ok
    simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hE
    let ct_x := encrypt (castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) s_key) a
      (encode hm (P.Δ (ℓ + 1 + r_inv + r_exp + 1)) (fun j => (x j : ℂ))) e_in
    have hno : ¬ ∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c ct_x) j - (softmax x j : ℂ)‖ := by
      rintro ⟨j, hj⟩
      have hdec := decrypt_ckksSoftmax_error_le P hkeys rotKeys e_rot hrot_ok he_rot_ok c ct_x _ x
        hx hlow (hM_y hm0) (phase_encrypt _ _ _ _) hE (hnowrap hm0) j
      linarith [hbudget j]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (ite_eq_right hno).le

/-- Independent coordinate-product sub-Gaussian specialization of
`succProbability_ckksSoftmaxDecodeErrorGame_le` across secret, input error, active relinearization
keys, and conditional rotation keys (with no positivity guard on `σ_* : ℝ≥0`). -/
theorem succProbability_ckksSoftmaxDecodeErrorGame_le_of_subgaussian {m r_exp r_inv ℓ B_in : ℕ}
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk Ω_rot : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [Finite Ω_rot] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (r_inv + r_exp + 1) → Fin (2 ^ m) → PMF Ω_rlk)
    (σ_rlk : ℝ≥0)
    (val_rot : Ω_rot → ℤ) (μ_rot : Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (c : ℝ) (x : Fin (2 ^ m / 2) → ℝ) {B M_y ε_out : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hlow : ∀ i, -(2 ^ r_exp : ℝ) ≤ x i - c)
    (hM_y : m ≠ 0 → r_inv ≠ 0 → |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j : Fin (2 ^ m / 2),
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        expApprox r_exp (x j - c) *
          (|1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)) +
        (∑ i : Fin (2 ^ m / 2), ((x i - c) ^ 2 / 2 ^ r_exp) * Real.exp (x i - c)) /
          ∑ i : Fin (2 ^ m / 2), Real.exp (x i - c) ≤ ε_out)
    (hsub_s : m ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure)
    (hsub_rot : 1 < m → r_inv ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun y => (val_rot y : ℝ)) (σ_rot ^ 2) (μ_rot i).toMeasure) :
    (ckksSoftmaxDecodeErrorGame P r_exp r_inv ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      ((Probability.PMF.pi μ_rot).map fun ω => Negacyclic.ofCoeffs fun i => val_rot (ω i))
      c x ε_out).succProbability ≤
      if m = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin (r_inv + r_exp + 1), P.ksLen (ℓ + 1 + k.val)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
        if r_inv ≠ 0 then
          ((m - 1) * P.ksLen (ℓ + 1 + r_inv) * 2 ^ m : ℕ) *
            Real.toNNReal (2 *
              Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2)))
        else 0 := by
  refine (succProbability_ckksSoftmaxDecodeErrorGame_le P _ _ _ _ c x hx hlow hM_y hnowrap hbudget
    _ _ _ _
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s hm))
    (fun hm => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hm))
    (fun hm k =>
      toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound (hsub_rlk hm k))
    (fun hm hr =>
      toOuterMeasure_polyOfCoeffLaw_mul_le val_rot μ_rot σ_rot P.kskBound (hsub_rot hm hr))
    ).trans_eq ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksSoftmaxDecodeErrorGame`: shifting
`inErrLaw` by a real-embedded integer polynomial `shift : Negacyclic ℤ (2 ^ m)` moves slot `j`
from `x j` to `x' j = x j + (embedInt shift j).re / P.Δ (ℓ + 1 + r_inv + r_exp + 1)`, forcing
failure probability `1` whenever some slot `j₀` (entailing `1 ≤ m`) shifts `softmax` beyond `ε_out`
plus the combined decoding and approximation envelope. -/
theorem succProbability_ckksSoftmaxDecodeErrorGame_shift_eq_one {m r_exp r_inv ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r_inv + r_exp + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (c : ℝ) (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (j₀ : Fin (2 ^ m / 2))
    {B M_y E_in ε_out : ℝ}
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hx' : ∀ j, |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
      P.Δ (ℓ + 1 + r_inv + r_exp + 1) - c| ≤ B)
    (hlow' : ∀ j, -(2 ^ r_exp : ℝ) ≤ x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
      P.Δ (ℓ + 1 + r_inv + r_exp + 1) - c)
    (hM_y : r_inv ≠ 0 →
      |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp
        (x i + (embedInt (pow_ne_zero m two_ne_zero) shift i).re /
          P.Δ (ℓ + 1 + r_inv + r_exp + 1) - c)| ≤ M_y)
    (hnowrap : P.Δ ℓ * (Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev :
      let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
        x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 1 + r_inv + r_exp + 1)
      ε_out + (ckksSoftmaxErr P r_exp r_inv ℓ B M_y (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        expApprox r_exp (x' j₀ - c) *
          (|1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x' i - c)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x' i - c)) +
        (∑ i : Fin (2 ^ m / 2), ((x' i - c) ^ 2 / 2 ^ r_exp) * Real.exp (x' i - c)) /
          ∑ i : Fin (2 ^ m / 2), Real.exp (x' i - c)) < |softmax x' j₀ - softmax x j₀|)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ))
    (hrot : 1 < m → r_inv ≠ 0 →
      ∀ e ∈ rotErrLaw.support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksSoftmaxDecodeErrorGame P r_exp r_inv ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw
      rotErrLaw c x ε_out).succProbability = 1 := by
  have hm : 1 ≤ m := one_le_of_fin_half j₀
  set x' : Fin (2 ^ m / 2) → ℝ := fun j =>
    x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 1 + r_inv + r_exp + 1)
  let _ : NeZero (P.q (ℓ + 1 + r_inv)) := ⟨(P.q_pos _).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksSoftmaxDecodeErrorGame
  simp only [hm, ↓reduceDIte, Bind.bind, Pure.pure]
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
    fun s_key rlk hkeys => ?_).trans_eq (by simp)
  refine (toOuterMeasure_softmaxRot_bind_le (ℓ := ℓ) P s_key rotErrLaw {false} 0 0
    (fun hm1 hr => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrot hm1 hr)) _
    fun rotKeys e_rot hrot_ok he_rot_ok => ?_).trans_eq (by simp)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + 1 + r_inv + r_exp + 1)).ne' inErrLaw shift
      (fun j => (x j : ℂ)) hin _ fun e_in hE => ?_
  have hE' j : ‖embedInt (pow_ne_zero m two_ne_zero)
        (encode hm (P.Δ (ℓ + 1 + r_inv + r_exp + 1)) (fun i => (x i : ℂ)) + e_in) j -
      (P.Δ (ℓ + 1 + r_inv + r_exp + 1) : ℂ) * (x' j : ℂ)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E_in := by
    simpa only [x', real_embed_shift_slot_eq (hreal j)] using hE j
  let ct_x := encrypt (castPoly (q := P.q (ℓ + 1 + r_inv + r_exp + 1)) s_key) a
    (encode hm (P.Δ (ℓ + 1 + r_inv + r_exp + 1)) (fun i => (x i : ℂ))) e_in
  have hdec := decrypt_ckksSoftmax_error_le P hkeys rotKeys e_rot hrot_ok he_rot_ok c ct_x _ x'
    hx' hlow' hM_y (phase_encrypt _ _ _ _) hE' hnowrap j₀
  have hgap : |softmax x' j₀ - softmax x j₀| = ‖(softmax x' j₀ : ℂ) - (softmax x j₀ : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hex : ∃ j : Fin (2 ^ m / 2), ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (castPoly (q := P.q ℓ) s_key) (ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c ct_x) j -
      (softmax x j : ℂ)‖ :=
    ⟨j₀, norm_sub_triangle_of_lt hdec (by linarith)⟩
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not]
  exact (ite_eq_right (not_not.mpr hex)).le

/-! ### 3. Concrete Non-Degenerate, `r_inv = 0`, and `m ∈ {0, 1}` Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witCoinVal (ω i)

private theorem witCoinPolyLaw_supp (p : Negacyclic ℤ (2 ^ 2)) (hp : p ∈ witCoinPolyLaw.support)
    (i : Fin (2 ^ 2)) : |p.coeffs i| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [witCoinVal]
  cases ω i <;> decide

private theorem witSubgaussian :
    ∀ _ : Fin (2 ^ 2), HasSubgaussianMGF (fun y => (witCoinVal y : ℝ)) (1 ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
  Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private noncomputable def witParams (m : ℕ) : LeveledParams m where
  q k := 2 ^ (44 + 34 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 34
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (44 + 34 * (k + 1)) = (2 : ℝ) ^ (44 + 34 * k) * (2 : ℝ) ^ 34 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 5 + 4 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 5
  secretBound := 5
  freshBound := 20

private def witShiftPoly : Negacyclic ℤ (2 ^ 2) :=
  (2 ^ 34 : ℤ) • (Negacyclic.ofCoeffs ![0, 1, 0, -1] - 1)

private theorem witShiftPoly_embed :
    let u : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let t : ℝ := (embedInt (pow_ne_zero 2 two_ne_zero) u ⟨0, by decide⟩).re
    t ^ 2 = 2 ∧
      (∀ j, (embedInt (pow_ne_zero 2 two_ne_zero) witShiftPoly j).im = 0) ∧
      (embedInt (pow_ne_zero 2 two_ne_zero) witShiftPoly ⟨0, by decide⟩).re = (2 : ℝ) ^ 34 * (t - 1)
      ∧ (embedInt (pow_ne_zero 2 two_ne_zero) witShiftPoly ⟨1, by decide⟩).re =
        (2 : ℝ) ^ 34 * (-t - 1) := by
  set u : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![0, 1, 0, -1]
  have hd : (2 ^ 2 : ℕ) ≠ 0 := pow_ne_zero 2 two_ne_zero
  have hu j : embedInt hd u j = root 4 j - (root 4 j) ^ 3 := by
    rw [embedInt_apply, canonicalEmbed_apply]
    simp only [u, Nat.reducePow, Fin.sum_univ_four]
    norm_num
    ring
  have hreal j : (embedInt hd u j).im = 0 := by
    have h4 : (root 4 j) ^ 4 = -1 := root_pow_d (by decide) j
    have hn : root 4 j * starRingEnd ℂ (root 4 j) = 1 := by
      rw [Complex.mul_conj', norm_root]
      simp
    have hne : root 4 j ≠ 0 := fun h => by
      rw [h, zero_mul] at hn
      exact zero_ne_one hn
    have hconj : -(root 4 j) ^ 3 = starRingEnd ℂ (root 4 j) := mul_left_cancel₀ hne (by
      rw [hn]
      linear_combination -h4)
    rw [hu j, sub_eq_add_neg, hconj, Complex.add_conj]
    simp
  have hsq : (embedInt hd u ⟨0, by decide⟩) ^ 2 = 2 := by
    rw [hu ⟨0, by decide⟩]
    linear_combination ((root 4 ⟨0, by decide⟩) ^ 2 - 2) *
      root_pow_d (d := 4) (by decide) ⟨0, by decide⟩
  have ht2 : (embedInt hd u ⟨0, by decide⟩).re ^ 2 = 2 := by
    have h := congrArg Complex.re hsq
    simpa only [sq, Complex.mul_re, hreal, mul_zero, sub_zero, Complex.re_ofNat] using h
  have h1 : embedInt hd u ⟨1, by decide⟩ = -embedInt hd u ⟨0, by decide⟩ := by
    have hr := root_pow_five_pow (m := 2) (by decide) 1 ⟨0, by decide⟩
    have hr1 : root 4 ⟨1, by decide⟩ = -root 4 ⟨0, by decide⟩ := by
      have : root 4 ⟨0, by decide⟩ ^ 5 = -root 4 ⟨0, by decide⟩ := by
        linear_combination root 4 ⟨0, by decide⟩ * root_pow_d (d := 4) (by decide) ⟨0, by decide⟩
      simpa only [Nat.reducePow, Nat.reduceDiv, pow_one, this] using hr.symm
    rw [hu, hu, hr1]
    ring
  have hsh j : embedInt hd witShiftPoly j = ((2 ^ 34 : ℤ) : ℂ) * (embedInt hd u j - 1) := by
    change (embedInt hd) ((2 ^ 34 : ℤ) • (u - 1)) j = _
    rw [map_zsmul, map_sub, map_one, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, zsmul_eq_mul]
  refine ⟨ht2, fun j => by
      simp only [hsh, Complex.mul_im, Complex.intCast_im, zero_mul, Complex.sub_im, Complex.one_im,
        sub_zero, hreal, mul_zero, add_zero],
    by simp only [hsh, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, hreal, sub_zero, mul_zero]
       norm_num,
    by simp only [hsh, h1, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.one_re,
        Complex.sub_im, Complex.neg_im, Complex.one_im, hreal, neg_zero, sub_zero, mul_zero]
       norm_num⟩

private theorem witExp_bounds : Real.exp (1 / 2) < 2 ∧ Real.exp 3 < 27 := by
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hhalf : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  exact ⟨by nlinarith [Real.exp_pos (1 / 2)],
    h3 ▸ (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)).trans_eq (by norm_num)⟩

private theorem witAnalytic_unshifted (r_inv : ℕ) (j : Fin (2 ^ 2 / 2)) :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun _ => 0
    |1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1 / 2)| ≤ 1 / 2 ∧
      expApprox 2 (x j - 1 / 2) *
          (|1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1 / 2)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1 / 2)) +
        (∑ i : Fin (2 ^ 2 / 2), ((x i - 1 / 2) ^ 2 / 2 ^ 2) * Real.exp (x i - 1 / 2)) /
          ∑ i : Fin (2 ^ 2 / 2), Real.exp (x i - 1 / 2) ≤ 3 / 20 := by
  have hpow : (|1 - (7 / 8 : ℝ) ^ 4 * 2| ^ (2 ^ r_inv)) ≤ |1 - (7 / 8 : ℝ) ^ 4 * 2| :=
    pow_le_of_le_one (abs_nonneg _) (by norm_num) (pow_ne_zero _ two_ne_zero)
  simp only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, expApprox, zero_sub]
  have hex : (0 : ℝ) < Real.exp (-(1 / 2)) := Real.exp_pos _
  have hfrac : (((-(1 / 2) : ℝ) ^ 2 / 2 ^ 2) * Real.exp (-(1 / 2)) +
      ((-(1 / 2) : ℝ) ^ 2 / 2 ^ 2) * Real.exp (-(1 / 2))) /
      (Real.exp (-(1 / 2)) + Real.exp (-(1 / 2))) = 1 / 16 := by
    field_simp [hex.ne']
    norm_num
  rw [hfrac]
  norm_num at hpow ⊢
  nlinarith

private theorem witAnalytic_shifted_pos (u : ℝ) (hu1 : 7 / 5 < u) (hu2 : u < 3 / 2) :
    (((u - 3 / 2) ^ 2 / 4) * Real.exp (u - 3 / 2) +
      ((-u - 3 / 2) ^ 2 / 4) * Real.exp (-u - 3 / 2)) /
      (Real.exp (u - 3 / 2) + Real.exp (-u - 3 / 2)) ≤ 17 / 100 ∧
    (3 / 7 : ℝ) ≤ (Real.exp (u - 1) - Real.exp (-u - 1)) /
      (2 * (Real.exp (u - 1) + Real.exp (-u - 1))) := by
  have he : (13 : ℝ) ≤ Real.exp (2 * u) := by
    have hs := Real.sum_le_exp_of_nonneg (x := 2 * u) (by linarith) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    have h2 : (14 / 5 : ℝ) ≤ 2 * u := by linarith
    have hp2 : (14 / 5 : ℝ) ^ 2 ≤ (2 * u) ^ 2 := by nlinarith
    have hp3 : (14 / 5 : ℝ) ^ 3 ≤ (2 * u) ^ 3 := by nlinarith
    have hp4 : (14 / 5 : ℝ) ^ 4 ≤ (2 * u) ^ 4 := by nlinarith
    norm_num at hs hp2 hp3 hp4 ⊢
    linarith
  have hpos1 : 0 < Real.exp (-u - 3 / 2) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (-u - 1) := Real.exp_pos _
  have hrat1 : Real.exp (u - 3 / 2) = Real.exp (2 * u) * Real.exp (-u - 3 / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have hrat2 : Real.exp (u - 1) = Real.exp (2 * u) * Real.exp (-u - 1) := by
    rw [← Real.exp_add]
    ring_nf
  refine ⟨?_, ?_⟩
  · rw [hrat1, div_le_iff₀ (by nlinarith)]
    have hsq1 : (u - 3 / 2) ^ 2 ≤ 1 / 100 := by nlinarith
    have hsq2 : (-u - 3 / 2) ^ 2 ≤ 9 := by nlinarith
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Real.exp (2 * u)) hpos1,
      mul_le_mul_of_nonneg_right hsq1 (mul_pos (by linarith : (0 : ℝ) < Real.exp (2 * u)) hpos1).le]
  · rw [hrat2, le_div_iff₀ (by nlinarith)]
    nlinarith

private theorem witAnalytic_shifted (r_inv : ℕ) (t : ℝ) (ht2 : t ^ 2 = 2) :
    let x' : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then t - 1 else -t - 1
    let Sa := ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x' i - 1 / 2)
    (∀ j, |x' j - 1 / 2| ≤ 3) ∧ (∀ j, -(2 ^ 2 : ℝ) ≤ x' j - 1 / 2) ∧ |1 - Sa| ≤ 1 / 2 ∧
      expApprox 2 (x' ⟨0, by decide⟩ - 1 / 2) * (|1 - Sa| ^ (2 ^ r_inv) / Sa) +
        (∑ i : Fin (2 ^ 2 / 2), ((x' i - 1 / 2) ^ 2 / 2 ^ 2) * Real.exp (x' i - 1 / 2)) /
          ∑ i : Fin (2 ^ 2 / 2), Real.exp (x' i - 1 / 2) ≤ 1 / 4 ∧
      (3 / 7 : ℝ) ≤ |softmax x' ⟨0, by decide⟩ - 1 / 2| := by
  intro x' Sa
  have ht_lo : (7 / 5 : ℝ) < |t| := by nlinarith [sq_abs t, abs_nonneg t]
  have ht_hi : |t| < 3 / 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hx'_bd : ∀ j, |x' j - 1 / 2| ≤ 3 := fun j => by
    fin_cases j <;> simp only [x', Nat.one_ne_zero, ↓reduceIte] <;>
      rw [abs_le] <;> constructor <;> linarith [abs_lt.mp ht_hi]
  have hlow' : ∀ j, -(2 ^ 2 : ℝ) ≤ x' j - 1 / 2 := fun j => by linarith [(abs_le.mp (hx'_bd j)).1]
  have hSa : Sa = 1889 / 2048 := by
    simp only [Sa, Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', expApprox, Fin.val_zero,
      ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
    linear_combination (2 * t ^ 2 + 79) / 256 * ht2
  have h1Sa : |1 - Sa| = 159 / 2048 := by
    rw [hSa]
    norm_num
  have hinv_le : expApprox 2 (x' ⟨0, by decide⟩ - 1 / 2) * (|1 - Sa| ^ (2 ^ r_inv) / Sa) ≤
      159 / 2048 := by
    have hp : |1 - Sa| ^ (2 ^ r_inv) ≤ 159 / 2048 := by
      rw [h1Sa]
      exact pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero _ two_ne_zero)
    have hleSa : expApprox 2 (x' ⟨0, by decide⟩ - 1 / 2) ≤ Sa :=
      Finset.single_le_sum (fun i _ => expApprox_nonneg (hlow' i)) (Finset.mem_univ _)
    have he0 := expApprox_nonneg (hlow' ⟨0, by decide⟩)
    rw [hSa] at hp hleSa ⊢
    nlinarith [pow_nonneg (abs_nonneg (1 - (1889 / 2048 : ℝ))) (2 ^ r_inv)]
  have hp : 0 < Real.exp (t - 1) + Real.exp (-t - 1) := by positivity
  have hpair :
      (∑ i : Fin (2 ^ 2 / 2), ((x' i - 1 / 2) ^ 2 / 2 ^ 2) * Real.exp (x' i - 1 / 2)) /
        ∑ i : Fin (2 ^ 2 / 2), Real.exp (x' i - 1 / 2) ≤ 17 / 100 ∧
      (3 / 7 : ℝ) ≤ |softmax x' ⟨0, by decide⟩ - 1 / 2| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at ht_lo ht_hi
      have haux := witAnalytic_shifted_pos t ht_lo ht_hi
      refine ⟨?_, haux.2.trans (le_trans (le_of_eq ?_) (le_abs_self _))⟩
      · simpa only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero, Fin.val_one,
          Nat.one_ne_zero, ↓reduceIte, sub_sub, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
          show (2 : ℝ) ^ 2 = 4 by norm_num] using haux.1
      · simp only [softmax, Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero,
          Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        field_simp [hp.ne']
        ring
    · rw [abs_of_neg ht] at ht_lo ht_hi
      have haux := witAnalytic_shifted_pos (-t) ht_lo ht_hi
      refine ⟨?_, haux.2.trans (((le_of_eq ?_).trans (le_abs_self _)).trans_eq (abs_neg _))⟩
      · simp only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero, Fin.val_one,
          Nat.one_ne_zero, ↓reduceIte, sub_sub, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
          show (2 : ℝ) ^ 2 = 4 by norm_num]
        simpa only [neg_neg, add_comm] using haux.1
      · simp only [softmax, Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, x', Fin.val_zero,
          Fin.val_one, Nat.one_ne_zero, ↓reduceIte, neg_neg]
        field_simp [hp.ne']
        ring
  exact ⟨hx'_bd, hlow', by linarith, by linarith, hpair.2⟩

private theorem witTail_lt_one (c : ℕ) (hc : c ≤ 1000) :
    (c : ℝ≥0) * Real.toNNReal (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) < 1
    := by
  have he : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 :=
    Real.exp_le_half_pow 18 (by norm_num)
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  have hcR : (c : ℝ) ≤ 1000 := by simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hc
  nlinarith

private theorem witSoftmax_err_le (r_inv : ℕ) (hr : r_inv = 0 ∨ r_inv = 1) :
    ckksSoftmaxErr (witParams 2) 2 r_inv 0 (1 / 2) (1 / 2)
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < (2 : ℝ) ^ 22 ∧
    ckksSoftmaxErr (witParams 2) 2 r_inv 0 3 (1 / 2)
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < (2 : ℝ) ^ 25 := by
  have ⟨he1, he3⟩ := witExp_bounds
  have hp1 := Real.exp_pos (1 / 2 : ℝ)
  have hp3 := Real.exp_pos (3 : ℝ)
  rcases hr with rfl | rfl <;>
    (simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, ckksInvLoopErr, ckksTotalSumsErr,
      dropLevelsErr, dropErr, ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr,
      rescaleNoise, witParams, Fin.sum_univ_one, Fin.prod_univ_zero, Fin.prod_univ_one]
     constructor <;> norm_num <;> nlinarith)

private theorem witShift_eq_one (r_inv : ℕ) (hr : r_inv = 0 ∨ r_inv = 1)
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ 2)))
    (hrot : r_inv ≠ 0 → ∀ e ∈ rotErrLaw.support, ∀ i, |e.coeffs i| ≤ (5 : ℤ))
    (t : ℝ)
    (hsh : (∀ j, (embedInt (pow_ne_zero 2 two_ne_zero) witShiftPoly j).im = 0) ∧
      (embedInt (pow_ne_zero 2 two_ne_zero) witShiftPoly ⟨0, by decide⟩).re =
        (2 : ℝ) ^ 34 * (t - 1) ∧
      (embedInt (pow_ne_zero 2 two_ne_zero) witShiftPoly ⟨1, by decide⟩).re =
        (2 : ℝ) ^ 34 * (-t - 1))
    (hana :
      let x' : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then t - 1 else -t - 1
      let Sa := ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x' i - 1 / 2)
      (∀ j, |x' j - 1 / 2| ≤ 3) ∧ (∀ j, -(2 ^ 2 : ℝ) ≤ x' j - 1 / 2) ∧ |1 - Sa| ≤ 1 / 2 ∧
        expApprox 2 (x' ⟨0, by decide⟩ - 1 / 2) * (|1 - Sa| ^ (2 ^ r_inv) / Sa) +
          (∑ i : Fin (2 ^ 2 / 2), ((x' i - 1 / 2) ^ 2 / 2 ^ 2) * Real.exp (x' i - 1 / 2)) /
            ∑ i : Fin (2 ^ 2 / 2), Real.exp (x' i - 1 / 2) ≤ 1 / 4 ∧
        (3 / 7 : ℝ) ≤ |softmax x' ⟨0, by decide⟩ - 1 / 2|) :
    (ckksSoftmaxDecodeErrorGame (witParams 2) 2 r_inv 0 witCoinPolyLaw
      (witCoinPolyLaw.map (· + witShiftPoly)) (fun _ => witCoinPolyLaw) rotErrLaw
      (1 / 2) (fun _ => 0) (1 / 6)).succProbability = 1 := by
  have hE2 := (witSoftmax_err_le r_inv hr).2
  have he3 := witExp_bounds.2
  obtain ⟨hreal, hr0, hr1⟩ := hsh
  obtain ⟨hx', hlow', hMy', hana', hgap⟩ := hana
  have hxeq : ∀ j : Fin (2 ^ 2 / 2), (0 : ℝ) +
      (embedInt (pow_ne_zero 2 two_ne_zero) witShiftPoly j).re /
        (witParams 2).Δ (0 + 1 + r_inv + 2 + 1) = if j.val = 0 then t - 1 else -t - 1 := by
    intro j
    fin_cases j <;> simp only [zero_add, witParams, Nat.one_ne_zero, ↓reduceIte, hr0, hr1] <;>
      field_simp
  have hprod : ∏ i : Fin r_inv, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val)) ≤ 3 / 2 := by
    rcases hr with rfl | rfl
    · simp
      norm_num
    · simp
      norm_num
  have hΔ0 : (witParams 2).Δ 0 = (2 : ℝ) ^ 34 := rfl
  have hq0 : ((witParams 2).q 0 : ℝ) = (2 : ℝ) ^ 44 := by norm_num [witParams]
  refine succProbability_ckksSoftmaxDecodeErrorGame_shift_eq_one (witParams 2) witCoinPolyLaw
    witCoinPolyLaw (fun _ => witCoinPolyLaw) rotErrLaw (1 / 2) (fun _ => 0) witShiftPoly
    ⟨0, by decide⟩ (M_y := 1 / 2) (E_in := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) hreal
    (fun j => by simpa only [hxeq j] using hx' j)
    (fun j => by simpa only [hxeq j] using hlow' j)
    (fun _ => by simpa only [hxeq] using hMy') (by
      rw [hΔ0, hq0]
      nlinarith [Real.exp_pos (3 : ℝ)]) ?_
    witCoinPolyLaw_supp
    (fun p hp => norm_embedInt_le (pow_ne_zero 2 two_ne_zero) p fun i => by
      exact_mod_cast witCoinPolyLaw_supp p hp i)
    (fun _ => witCoinPolyLaw_supp) (fun _ hne => hrot hne)
  have hsx : softmax (fun _ : Fin (2 ^ 2 / 2) => (0 : ℝ)) ⟨0, by decide⟩ = 1 / 2 := by
    simp only [softmax, Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_two, Real.exp_zero]
    norm_num
  dsimp only at hana' ⊢
  simp only [hxeq, hsx, hΔ0, ↓reduceIte] at hana' ⊢
  linarith

-- Non-degenerate `m = 2` (`d = 4`, 2 slots), `r_exp = 2`, `r_inv = 1`, `c = 1 / 2`, `ε = 1 / 6`:
-- exercises both active relinearization keys (`Fin 4`) and nonzero rotation key (`Fin 1`), giving
-- `< 1` under fair `±1` coin laws (`σ = 1`, `B = 5`) and exact `= 1` under `witShiftPoly`.
private example :
    (ckksSoftmaxDecodeErrorGame (witParams 2) 2 1 0 witCoinPolyLaw witCoinPolyLaw
      (fun _ => witCoinPolyLaw) witCoinPolyLaw (1 / 2) (fun _ => 0) (1 / 6)).succProbability < 1 ∧
    (ckksSoftmaxDecodeErrorGame (witParams 2) 2 1 0 witCoinPolyLaw
      (witCoinPolyLaw.map (· + witShiftPoly)) (fun _ => witCoinPolyLaw) witCoinPolyLaw
      (1 / 2) (fun _ => 0) (1 / 6)).succProbability = 1 := by
  have hE1 := (witSoftmax_err_le 1 (Or.inr rfl)).1
  have he1 := witExp_bounds.1
  have hsum : ∑ k : Fin (1 + 2 + 1), (witParams 2).ksLen (0 + 1 + k.val) = 60 := by decide
  refine ⟨lt_of_le_of_lt (succProbability_ckksSoftmaxDecodeErrorGame_le_of_subgaussian
      (B_in := 5) (witParams 2) witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      (1 / 2) (fun _ => 0) (B := 1 / 2) (M_y := 1 / 2) (ε_out := 1 / 6) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ _ => (witAnalytic_unshifted 1 ⟨0, by decide⟩).1)
      (fun _ => by
        rw [show (witParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl,
          show ((witParams 2).q 0 : ℝ) = (2 : ℝ) ^ 44 by norm_num [witParams], Fin.prod_univ_one]
        norm_num
        linarith)
      (fun j => by
        have ha := (witAnalytic_unshifted 1 j).2
        rw [show (witParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl]
        linarith)
      (fun _ => witSubgaussian) (fun _ => witSubgaussian) (fun _ _ => witSubgaussian)
      (fun _ _ => witSubgaussian))
      (by
        rw [hsum]
        simp only [witParams, Nat.reduceEqDiff, ↓reduceIte, ne_eq, not_false_eq_true, ← add_mul,
          ← Nat.cast_add]
        exact witTail_lt_one _ (by decide)),
    witShift_eq_one 1 (Or.inr rfl) witCoinPolyLaw (fun _ => witCoinPolyLaw_supp) _
      witShiftPoly_embed.2 (witAnalytic_shifted 1 _ witShiftPoly_embed.1)⟩

-- Rotation-free `r_inv = 0` boundary (`m = 2`, `r_exp = 2`, `c = 1 / 2`, `ε = 1 / 6`): accepts any
-- universal unbounded `rotErrLaw`, giving `< 1` under fair `±1` coin laws and exact `= 1` under
-- `witShiftPoly`.
private example (rotErrLaw : PMF (Negacyclic ℤ (2 ^ 2))) :
    (ckksSoftmaxDecodeErrorGame (witParams 2) 2 0 0 witCoinPolyLaw witCoinPolyLaw
      (fun _ => witCoinPolyLaw) rotErrLaw (1 / 2) (fun _ => 0) (1 / 6)).succProbability < 1 ∧
    (ckksSoftmaxDecodeErrorGame (witParams 2) 2 0 0 witCoinPolyLaw
      (witCoinPolyLaw.map (· + witShiftPoly)) (fun _ => witCoinPolyLaw) rotErrLaw
      (1 / 2) (fun _ => 0) (1 / 6)).succProbability = 1 := by
  have hE1 := (witSoftmax_err_le 0 (Or.inl rfl)).1
  have he1 := witExp_bounds.1
  refine ⟨lt_of_le_of_lt (succProbability_ckksSoftmaxDecodeErrorGame_le (witParams 2) witCoinPolyLaw
      witCoinPolyLaw (fun _ => witCoinPolyLaw) rotErrLaw (1 / 2) (fun _ => 0) (B := 1 / 2)
      (M_y := 1 / 2) (E_in := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) (ε_out := 1 / 6) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ h => absurd rfl h)
      (fun _ => by
        rw [show (witParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl,
          show ((witParams 2).q 0 : ℝ) = (2 : ℝ) ^ 44 by norm_num [witParams], Fin.prod_univ_zero]
        norm_num
        linarith)
      (fun j => by
        have ha := (witAnalytic_unshifted 0 j).2
        rw [show (witParams 2).Δ 0 = (2 : ℝ) ^ 34 from rfl]
        linarith)
      _ _ 100 _ (fun _ => toOuterMeasure_polyOfCoeffLaw_mul_le witCoinVal _ 1 5 witSubgaussian)
      (fun _ => toOuterMeasure_embed_poly_le _ witCoinVal 1 witSubgaussian)
      (fun _ _ => toOuterMeasure_polyOfCoeffLaw_mul_le witCoinVal _ 1 5 witSubgaussian)
      (fun _ h => absurd rfl h))
      (by
        simp only [Nat.reduceEqDiff, ↓reduceIte, ne_eq, not_true_eq_false, add_zero, ← mul_assoc,
          ← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul, witParams, ← add_mul, ← Nat.cast_add]
        exact witTail_lt_one _ (by decide)),
    witShift_eq_one 0 (Or.inl rfl) rotErrLaw (fun h => absurd rfl h) _
      witShiftPoly_embed.2 (witAnalytic_shifted 0 _ witShiftPoly_embed.1)⟩

-- Trivial-slot `m = 0` boundary (exact `= 0` for all universal laws/parameters) and single-slot
-- `m = 1` rotation-free boundary (`r_inv = 1`, exact `= 0` for any universal `rotErrLaw`).
private example (P₀ : LeveledParams 0) (r_exp r_inv ℓ : ℕ)
    (sLaw eLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkLaw : Fin (r_inv + r_exp + 1) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rotLaw₀ : PMF (Negacyclic ℤ (2 ^ 0))) (c : ℝ) (x : Fin (2 ^ 0 / 2) → ℝ) (ε : ℝ)
    (rotLaw₁ : PMF (Negacyclic ℤ (2 ^ 1))) :
    (ckksSoftmaxDecodeErrorGame P₀ r_exp r_inv ℓ sLaw eLaw rlkLaw rotLaw₀ c x ε).succProbability =
      0 ∧
    (ckksSoftmaxDecodeErrorGame (witParams 1) 0 1 0 (PMF.pure 0) (PMF.pure 0)
      (fun _ => PMF.pure 0) rotLaw₁ 0 (fun _ => 0) 1).succProbability = 0 := by
  have hz0 : ∀ e ∈ (PMF.pure (0 : Negacyclic ℤ (2 ^ 1))).support,
      ∀ i, |e.coeffs i| ≤ ((witParams 1).kskBound : ℤ) := fun e he i => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp he
    simp [witParams]
  have h0 : (ckksSoftmaxDecodeErrorGame P₀ r_exp r_inv ℓ sLaw eLaw rlkLaw rotLaw₀ c x
      ε).succProbability ≤ 0 := by
    simpa only [↓reduceIte] using succProbability_ckksSoftmaxDecodeErrorGame_le P₀ sLaw eLaw rlkLaw
      rotLaw₀ c x (B := 0) (M_y := 0) (E_in := 0) (ε_out := ε) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun h _ => absurd rfl h) (fun h => absurd rfl h)
      (fun j => Fin.elim0 j) 1 1 1 (fun _ => 1) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun h _ => absurd h (by decide))
  have h1 : (ckksSoftmaxDecodeErrorGame (witParams 1) 0 1 0 (PMF.pure 0) (PMF.pure 0)
      (fun _ => PMF.pure 0) rotLaw₁ 0 (fun _ => 0) 1).succProbability ≤ 0 := by
    have hE : ckksSoftmaxErr (witParams 1) 0 1 0 0 0
        (((2 ^ 1 : ℕ) : ℝ) / 2 + 0) < (2 : ℝ) ^ 20 := by
      simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, ckksInvLoopErr, ckksTotalSumsErr,
        dropLevelsErr, dropErr, ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr,
        rescaleNoise, witParams, Fin.sum_univ_one, Fin.prod_univ_one, Real.exp_zero]
      norm_num
    simpa only [Nat.one_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
      Nat.sub_self, Nat.cast_zero, zero_mul, ite_self] using
      succProbability_ckksSoftmaxDecodeErrorGame_le (r_exp := 0) (r_inv := 1) (ℓ := 0) (witParams 1)
      (PMF.pure 0) (PMF.pure 0) (fun _ => PMF.pure 0) rotLaw₁ 0 (fun _ => 0) (B := 0) (M_y := 0)
      (E_in := 0) (ε_out := 1) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ _ => by simp [expApprox])
      (fun _ => by
        rw [show (witParams 1).Δ 0 = (2 : ℝ) ^ 34 from rfl,
          show ((witParams 1).q 0 : ℝ) = (2 : ℝ) ^ 44 by norm_num [witParams], Fin.prod_univ_one,
          Real.exp_zero]
        norm_num
        linarith)
      (fun _ => by
        simp only [Nat.reducePow, Nat.reduceDiv, Fin.sum_univ_one, expApprox,
          show (witParams 1).Δ 0 = (2 : ℝ) ^ 34 from rfl]
        norm_num
        linarith)
      0 0 100 (fun _ => 0) (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hz0)
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he _ => by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp he
        simp)
      (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hz0)
      (fun h _ => absurd h (by decide))
  exact ⟨le_antisymm h0 zero_le, le_antisymm h1 zero_le⟩

end Cslib.Crypto.RLWE.CKKS
