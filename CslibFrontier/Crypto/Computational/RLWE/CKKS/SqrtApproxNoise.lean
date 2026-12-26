/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SqrtApprox
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games for CKKS Square Root and Inverse Square Root

Probabilistic approximate decoding-error games, tail union bounds, independent sub-Gaussian
specializations, and exact `= 1` polynomial input-noise-shift sharpness for the depth-`2 * r`
leveled CKKS Wilkes--Goldschmidt evaluators `ckksSqrt` and `ckksInvSqrt` from
`CslibFrontier.Crypto.Computational.RLWE.CKKS.SqrtApprox` (background: [CheonKimKimSong2017],
[CheonHanKimKimSong2018], [Hoeffding1963], [Vershynin2018]):

1. CKKS square-root error game (`ckksSqrtDecodeErrorGame`,
   `succProbability_ckksSqrtDecodeErrorGame_le`,
   `succProbability_ckksSqrtDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksSqrtDecodeErrorGame_shift_eq_one`): short-circuits `m = 0` to `pure false`,
   skips relinearization-key sampling at `r = 0` (leaving only input-error charges), samples the
   exact `2 * r - 1` active levels `{ℓ + 1} ∪ {ℓ + 3, ..., ℓ + 2 * r}` (`Fin (2 * r - 1)`,
   excluding unread level `ℓ + 2` via `ckksWindowRelinKeyLaw` with deterministic `PMF.pure 0` at
   window index `1`) for `r = s + 1`, and proves exact `= 1` failure under a real-embedded input
   noise shift for all `r : ℕ`.
2. CKKS inverse-square-root error game (`ckksInvSqrtDecodeErrorGame`,
   `succProbability_ckksInvSqrtDecodeErrorGame_le`,
   `succProbability_ckksInvSqrtDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksInvSqrtDecodeErrorGame_shift_eq_one`): short-circuits `m = 0` to
   `pure false`, skips all sampling at `r = 0` (since `ckksInvSqrt` returns deterministic
   `ckksScalar P ℓ 1`), samples the exact `2 * r - 1` active levels
   `{ℓ + 1} ∪ {ℓ + 3, ..., ℓ + 2 * r}` (`Fin (2 * r - 1)`) for `r = s + 1`, and proves exact
   `= 1` failure under a real-embedded input noise shift when `r ≠ 0`.

## Scope

* All tail bounds reuse `CKKS.RelinWindowNoise` (`ckksWindowRelinKeyLaw`,
  `toOuterMeasure_relinWindow_bind_le`, `embedInt_encode_shift_sub_le`,
  `toOuterMeasure_polyOfCoeffLaw_mul_le`, `toOuterMeasure_embed_poly_le`,
  `toOuterMeasure_shift_embed_bind_le`, `real_embed_shift_slot_eq`, `norm_sub_triangle_of_lt`) and
  `ThresholdFHE.Noise` (`toOuterMeasure_bad_le_zero_of_supp`).
* At `m = 0`, both games return `pure false` without sampling any secret, key, mask, or error,
  and all non-vacuous premises are guarded on `m ≠ 0 →`.
* Because `ckksSqrt` and `ckksInvSqrt` skip the final residual update, level `ℓ + 2` is never read
  for any `r ≥ 1`; `rlkErrLaw`, `δ_rlk`, and `μ_rlk` are indexed over `Fin (2 * r - 1)` mapping
  `0 ↦ ℓ + 1` and `j + 1 ↦ ℓ + 3 + j` (empty at `r = 0`, so `hrlk` and `hsub_rlk` require no
  separate `r ≠ 0 →` guard). At `r = 0`, `ckksSqrt` returns `ct_x` unchanged (guarding
  `hs`/`hsub_s` on `r ≠ 0 →`), while `ckksInvSqrt` returns `ckksScalar P ℓ 1` (skipping all
  sampling and guarding `hc_lo`, `hx_lo`, `hM_b`, `hM_le`, `hs`/`hsub_s`, and `hin`/`hsub_in` on
  `r ≠ 0 →`).
* Sub-Gaussian theorems use uniform `(val_*, μ_*, σ_*)` binder order and impose no positivity guard
  on variance proxies `σ_* : ℝ≥0`; at `σ = 0`, Lean's division yields `2 * exp 0 = 2`.
* Variance-based noise propagation, range reduction, computational RLWE / circular security, and
  runtime bounds are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksSqrtDecodeErrorGame`: approximate decoding-error game for `ckksSqrt`
  under `CKKS.decrypt`.
* `Cslib.Crypto.RLWE.CKKS.ckksInvSqrtDecodeErrorGame`: approximate decoding-error game for
  `ckksInvSqrt` under `CKKS.decrypt`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSqrtDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSqrtDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSqrtDecodeErrorGame_shift_eq_one`: tail union bound,
  sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for `ckksSqrtDecodeErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksInvSqrtDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksInvSqrtDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksInvSqrtDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for
  `ckksInvSqrtDecodeErrorGame`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  pp. 409--437, Springer, 2017.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology -- EUROCRYPT 2018, LNCS,
  pp. 360--384, Springer, 2018.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared Active-Window Helper -/

private theorem toOuterMeasure_wilkesRelin_bind_le {m ℓ s : ℕ} (P : LeveledParams m)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * (s + 1) - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) →
      PMF Bool)
    (δ_s err : ℝ≥0) (δ_rlk : Fin (2 * (s + 1) - 1) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hrlk : ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k)
    (hgood : ∀ s_key rlk, P.ValidRelinKeys s_key rlk →
      (cont s_key rlk).toOuterMeasure ev ≤ err) :
    (secretLaw.bind fun s_key =>
      (ckksWindowRelinKeyLaw P ℓ (2 * s + 1) s_key fun k : Fin (2 * s + 1 + 1) =>
        if h0 : k.val = 0 then rlkErrLaw ⟨0, by omega⟩
        else if k.val = 1 then PMF.pure 0
        else rlkErrLaw ⟨k.val - 1, by omega⟩).bind fun rlk =>
      cont s_key rlk).toOuterMeasure ev ≤
      (δ_s + err + ∑ k : Fin (2 * (s + 1) - 1),
        (P.ksLen (if k.val = 0 then ℓ + 1 else ℓ + 2 + k.val) : ℝ≥0) * δ_rlk k : ℝ≥0) := by
  let δ_win : Fin (2 * s + 1 + 1) → ℝ≥0 := fun k =>
    if h0 : k.val = 0 then δ_rlk ⟨0, by omega⟩
    else if k.val = 1 then 0
    else δ_rlk ⟨k.val - 1, by omega⟩
  have hwin : ∀ k : Fin (2 * s + 1 + 1),
      (if h0 : k.val = 0 then rlkErrLaw ⟨0, by omega⟩
       else if k.val = 1 then PMF.pure 0
       else rlkErrLaw ⟨k.val - 1, by omega⟩).toOuterMeasure
        {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_win k := fun k => by
    dsimp only [δ_win]
    split_ifs with h0 h1
    · exact hrlk ⟨0, by omega⟩
    · exact ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he i => by
        rw [(PMF.mem_support_pure_iff 0 e).mp he]
        simp
    · exact hrlk ⟨k.val - 1, by omega⟩
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw _ ev cont δ_s err δ_win hs hwin
    hgood).trans_eq ?_
  congr 1
  congr 1
  rw [show (∑ k : Fin (2 * (s + 1) - 1),
      (P.ksLen (if k.val = 0 then ℓ + 1 else ℓ + 2 + k.val) : ℝ≥0) * δ_rlk k) =
      ∑ k : Fin (2 * s + 1),
        (P.ksLen (if k.val = 0 then ℓ + 1 else ℓ + 2 + k.val) : ℝ≥0) * δ_rlk ⟨k.val, by omega⟩
    from Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl]
  conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [δ_win, Fin.val_zero, Fin.val_succ, ↓reduceDIte, ↓reduceIte, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, mul_zero, zero_add, Nat.add_sub_cancel, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [↓reduceIte, show k.val + 1 + 1 ≠ 1 by omega,
    show ℓ + 1 + (k.val + 1 + 1) = ℓ + 2 + (k.val + 1) by omega]

/-! ### 2. CKKS Square-Root Decoding-Error Game -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksSqrt`: returns `pure false` at `m = 0`,
skips relinearization-key sampling at `r = 0`, samples the `2 * r - 1` active levels
`{ℓ + 1} ∪ {ℓ + 3, ..., ℓ + 2 * r}` via `ckksWindowRelinKeyLaw` at `r = s + 1` (level `ℓ + 2`
still draws uniform masks via `kskLaw` with deterministic error `PMF.pure 0`, unread and
uncharged), encrypts `x` at level `ℓ + 2 * r`, evaluates `ckksSqrt`, and returns `true` iff some
slot decrypts further than `ε_out` from `Real.sqrt (x j)`. -/
@[expose] noncomputable def ckksSqrtDecodeErrorGame {m : ℕ} (P : LeveledParams m) (r ℓ : ℕ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then
    pure false
  else
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let _ : NeZero (P.q (ℓ + 2 * r)) := ⟨(P.q_pos _).ne'⟩
    do
      let s_key ← secretLaw
      let rlk ← match r, rlkErrLaw with
        | 0, _ => (pure (fun _ => kskEncrypt P.b 0 0 0 0) :
            PMF ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)))
        | s + 1, rlkErrLaw =>
          ckksWindowRelinKeyLaw P ℓ (2 * s + 1) s_key (fun k : Fin (2 * s + 1 + 1) =>
            if h0 : k.val = 0 then rlkErrLaw ⟨0, by omega⟩
            else if k.val = 1 then PMF.pure 0
            else rlkErrLaw ⟨k.val - 1, by omega⟩)
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 2 * r))) (2 ^ m))
      let e_in ← inErrLaw
      let ct_x := encrypt (castPoly (q := P.q (ℓ + 2 * r)) s_key) a
        (encode hm (P.Δ (ℓ + 2 * r)) (fun j => (x j : ℂ))) e_in
      let ct_out := ckksSqrt P rlk r ℓ ct_x
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key) ct_out j - (Real.sqrt (x j) : ℂ)‖))

/-- Tail union bound for `ckksSqrtDecodeErrorGame`: collapses to `0` at `m = 0` and drops the
secret and relinearization-key premises and charges at `r = 0`. -/
theorem succProbability_ckksSqrtDecodeErrorGame_le {m r ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) {M_b E_in ε_out : ℝ}
    (hM_b : ∀ j, |x j - 1| ≤ M_b) (hM_le : m ≠ 0 → M_b ≤ 1)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (1 + M_b) +
      ckksSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        Real.sqrt (x j) * |x j - 1| ^ (2 ^ r) ≤ ε_out)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (2 * r - 1) → ℝ≥0)
    (hs : m ≠ 0 → r ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k) :
    (ckksSqrtDecodeErrorGame P r ℓ secretLaw inErrLaw rlkErrLaw x ε_out).succProbability ≤
      if m = 0 then 0
      else (if r = 0 then 0 else δ_s) + δ_in +
        ∑ k : Fin (2 * r - 1),
          (P.ksLen (if k.val = 0 then ℓ + 1 else ℓ + 2 + k.val) : ℝ≥0) * δ_rlk k := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hm0 : m = 0
  · simp [ckksSqrtDecodeErrorGame, hm0]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [ite_eq_right hm0]
    have hno_of s_key rlk a e_in (hkeys : r ≠ 0 → P.ValidRelinKeys s_key rlk)
        (he_ok : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) e_in j‖ ≤ E_in) :
        ¬ ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksSqrt P rlk r ℓ (encrypt (castPoly (q := P.q (ℓ + 2 * r)) s_key) a
            (encode hm (P.Δ (ℓ + 2 * r)) (fun i => (x i : ℂ))) e_in)) j -
          (Real.sqrt (x j) : ℂ)‖ := by
      rintro ⟨j, hj⟩
      have hE := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 2 * r)).ne'
        (fun i => (x i : ℂ)) e_in 0 he_ok
      simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hE
      have hdec := decrypt_ckksSqrt_error_le P hkeys _ _ x hM_b (hM_le hm0)
        (phase_encrypt (castPoly (q := P.q (ℓ + 2 * r)) s_key) a _ _) hE (hnowrap hm0) j
      linarith [hbudget j]
    unfold ckksSqrtDecodeErrorGame
    rw [dite_eq_right hm0]
    cases r with
    | zero =>
      simp only [↓reduceIte, zero_add, mul_zero,
        Finset.sum_eq_zero (fun (k : Fin 0) _ => k.elim0), add_zero,
        Bind.bind, Pure.pure, PMF.pure_bind]
      refine PMF.toOuterMeasure_bind_le _ _ _ fun s_key =>
        PMF.toOuterMeasure_bind_le _ _ _ fun a =>
          (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ _ {true} (err := 0) (hin hm0)
            fun e_in he_ok => ?_).trans_eq (by simp only [add_zero])
      have hno := hno_of s_key (fun _ => kskEncrypt P.b 0 0 0 0) a e_in
        (fun h => absurd rfl h) he_ok
      simp only [mul_zero, Nat.add_zero] at hno
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq]
      exact (ite_eq_right hno).trans_le zero_le
    | succ s =>
      have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
      rw [ite_eq_right hr]
      refine (toOuterMeasure_wilkesRelin_bind_le P secretLaw rlkErrLaw {true} _ δ_s δ_in δ_rlk
        (hs hm0 hr) (hrlk hm0) fun s_key rlk hkeys => ?_).trans_eq (by
          push_cast
          ac_rfl)
      refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ _ {true} (err := 0) (hin hm0)
          fun e_in he_ok => ?_).trans_eq (by simp only [add_zero])
      have hno := hno_of s_key rlk a e_in (fun _ => hkeys) he_ok
      simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
        hno, ↓reduceIte, zero_le]

/-- Independent sub-Gaussian specialization of `succProbability_ckksSqrtDecodeErrorGame_le`
(uniform `(val_*, μ_*, σ_*)` order; zero-proxy convention on `σ_* : ℝ≥0`). -/
theorem succProbability_ckksSqrtDecodeErrorGame_le_of_subgaussian {m r ℓ B_in : ℕ}
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (2 * r - 1) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (x : Fin (2 ^ m / 2) → ℝ) {M_b ε_out : ℝ}
    (hM_b : ∀ j, |x j - 1| ≤ M_b) (hM_le : m ≠ 0 → M_b ≤ 1)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (1 + M_b) +
      ckksSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) <
        (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        Real.sqrt (x j) * |x j - 1| ^ (2 ^ r) ≤ ε_out)
    (hsub_s : m ≠ 0 → r ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure) :
    (ckksSqrtDecodeErrorGame P r ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_out).succProbability ≤
      if m = 0 then 0
      else
        (if r = 0 then 0
          else (2 ^ m : ℕ) *
            Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))
          + (2 ^ m : ℕ) *
            Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
          ((∑ k : Fin (2 * r - 1), P.ksLen (if k.val = 0 then ℓ + 1 else ℓ + 2 + k.val)) *
            2 ^ m : ℕ) *
            Real.toNNReal (2 *
              Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksSqrtDecodeErrorGame_le P _ _ _ x hM_b hM_le hnowrap hbudget _ _ _
    (fun hm0 hr => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound
      (hsub_s hm0 hr))
    (fun hm0 => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hm0))
    (fun hm0 k => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
      (hsub_rlk hm0 k))).trans_eq ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  · by_cases hr : r = 0
    · simp [hm0, hr]
    · simp only [hm0, hr, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksSqrtDecodeErrorGame` (valid for all
`r : ℕ`, including `r = 0`). Derives `1 ≤ m` from target slot `r₀`, which appears in `hdev`. -/
theorem succProbability_ckksSqrtDecodeErrorGame_shift_eq_one {m r ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {M_b E_in ε_out : ℝ}
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hM_b : ∀ j,
      |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r) - 1| ≤ M_b)
    (hM_le : M_b ≤ 1)
    (hnowrap : P.Δ ℓ * (1 + M_b) +
      ckksSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev :
      let x' := x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re / P.Δ (ℓ + 2 * r)
      ε_out + (ckksSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        Real.sqrt x' * |x' - 1| ^ (2 ^ r)) <
        ‖(Real.sqrt x' : ℂ) - (Real.sqrt (x r₀) : ℂ)‖)
    (hs : r ≠ 0 → ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksSqrtDecodeErrorGame P r ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw x
      ε_out).succProbability = 1 := by
  have hm0 : m ≠ 0 := fun h => (h ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
    x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r)
  have hex_of s_key rlk a e_in (hkeys : r ≠ 0 → P.ValidRelinKeys s_key rlk)
      (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero)
        (encode hm (P.Δ (ℓ + 2 * r)) (fun i => (x i : ℂ)) + e_in) j -
        (P.Δ (ℓ + 2 * r) : ℂ) * ((x j : ℂ) +
          (P.Δ (ℓ + 2 * r) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤
        ((2 ^ m : ℕ) : ℝ) / 2 + E_in) :
      ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksSqrt P rlk r ℓ (encrypt (castPoly (q := P.q (ℓ + 2 * r)) s_key) a
          (encode hm (P.Δ (ℓ + 2 * r)) (fun i => (x i : ℂ))) e_in)) j -
        (Real.sqrt (x j) : ℂ)‖ := by
    have hE' j := by simpa only [← real_embed_shift_slot_eq (hreal j)] using hE j
    have hdec := decrypt_ckksSqrt_error_le P hkeys _ _ x' hM_b hM_le
      (phase_encrypt (castPoly (q := P.q (ℓ + 2 * r)) s_key) a _ _) hE' hnowrap r₀
    exact ⟨r₀, norm_sub_triangle_of_lt hdec hdev⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksSqrtDecodeErrorGame
  rw [dite_eq_right hm0]
  cases r with
  | zero =>
    simp only [Bind.bind, Pure.pure, PMF.pure_bind]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s_key =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + 2 * 0)).ne' inErrLaw shift
          (fun i => (x i : ℂ)) hin _ fun e_in hE => ?_
    have hex := hex_of s_key (fun _ => kskEncrypt P.b 0 0 0 0) a e_in (fun h => absurd rfl h) hE
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not]
    exact (ite_eq_right (not_not.mpr hex)).le
  | succ s =>
    have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
    refine (toOuterMeasure_wilkesRelin_bind_le P secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs hr))
      (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
      fun s_key rlk hkeys => ?_).trans_eq (by
        simp only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero])
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + 2 * (s + 1))).ne' inErrLaw shift
        (fun i => (x i : ℂ)) hin _ fun e_in hE => ?_
    have hex := hex_of s_key rlk a e_in (fun _ => hkeys) hE
    simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
      decide_eq_false_iff_not]
    exact (ite_eq_right (not_not.mpr hex)).le

/-! ### 3. CKKS Inverse-Square-Root Decoding-Error Game -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksInvSqrt`: returns `pure false` at
`m = 0`, skips all sampling at `r = 0` (where `ckksInvSqrt` returns deterministic
`ckksScalar P ℓ 1`), samples the `2 * r - 1` active levels `{ℓ + 1} ∪ {ℓ + 3, ..., ℓ + 2 * r}`
via `ckksWindowRelinKeyLaw` at `r = s + 1` (level `ℓ + 2` still draws uniform masks via `kskLaw`
with deterministic error `PMF.pure 0`, unread and uncharged), encrypts `x` at level `ℓ + 2 * r`,
evaluates `ckksInvSqrt`, and returns `true` iff some slot decrypts further than `ε_out` from
`(Real.sqrt (x j))⁻¹`. -/
@[expose] noncomputable def ckksInvSqrtDecodeErrorGame {m : ℕ} (P : LeveledParams m) (r ℓ : ℕ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then
    pure false
  else
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    match r, rlkErrLaw with
    | 0, _ =>
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) 0
          (ckksInvSqrt P (fun _ => kskEncrypt P.b 0 0 0 0) 0 ℓ 0) j -
          ((Real.sqrt (x j))⁻¹ : ℂ)‖))
    | s + 1, rlkErrLaw =>
      let _ : NeZero (P.q (ℓ + 2 * (s + 1))) := ⟨(P.q_pos _).ne'⟩
      do
      let s_key ← secretLaw
      let rlk ← ckksWindowRelinKeyLaw P ℓ (2 * s + 1) s_key (fun k : Fin (2 * s + 1 + 1) =>
        if h0 : k.val = 0 then rlkErrLaw ⟨0, by omega⟩
        else if k.val = 1 then PMF.pure 0
        else rlkErrLaw ⟨k.val - 1, by omega⟩)
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 2 * (s + 1)))) (2 ^ m))
      let e_in ← inErrLaw
      let ct_x := encrypt (castPoly (q := P.q (ℓ + 2 * (s + 1))) s_key) a
        (encode hm (P.Δ (ℓ + 2 * (s + 1))) (fun j => (x j : ℂ))) e_in
      let ct_out := ckksInvSqrt P rlk (s + 1) ℓ ct_x
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key) ct_out j - ((Real.sqrt (x j))⁻¹ : ℂ)‖))

/-- Tail union bound for `ckksInvSqrtDecodeErrorGame`: collapses to `0` at `m = 0` or `r = 0`,
guarding all sampling and `(0, 2]` radius premises on `r ≠ 0 →` and target positivity on
`r = 0 →` (`hrlk` has no `r`-guard and is empty-indexed over `Fin (2 * r - 1)` when `r = 0`). -/
theorem succProbability_ckksInvSqrtDecodeErrorGame_le {m r ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) {c_lo M_b E_in ε_out : ℝ}
    (hc_lo : m ≠ 0 → r ≠ 0 → 0 < c_lo) (hx_lo : r ≠ 0 → ∀ j, c_lo ≤ x j)
    (hM_b : r ≠ 0 → ∀ j, |x j - 1| ≤ M_b) (hM_le : m ≠ 0 → r ≠ 0 → M_b ≤ 1)
    (hx0 : r = 0 → ∀ j, 0 < x j)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹) +
      ckksInvSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksInvSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (Real.sqrt (x j))⁻¹ * |x j - 1| ^ (2 ^ r) ≤ ε_out)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (2 * r - 1) → ℝ≥0)
    (hs : m ≠ 0 → r ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → r ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k) :
    (ckksInvSqrtDecodeErrorGame P r ℓ secretLaw inErrLaw rlkErrLaw x ε_out).succProbability ≤
      if m = 0 ∨ r = 0 then 0
      else δ_s + δ_in + ∑ k : Fin (2 * r - 1),
        (P.ksLen (if k.val = 0 then ℓ + 1 else ℓ + 2 + k.val) : ℝ≥0) * δ_rlk k := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hm0 : m = 0
  · simp [ckksInvSqrtDecodeErrorGame, hm0]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    unfold ckksInvSqrtDecodeErrorGame
    rw [dite_eq_right hm0]
    cases r with
    | zero =>
      simp only [or_true, ↓reduceIte, ENNReal.coe_zero, Pure.pure, PMF.toOuterMeasure_pure_apply,
        Set.mem_singleton_iff, decide_eq_true_eq]
      have hno : ¬ ∃ j : Fin (2 ^ m / 2),
          ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) 0
            (ckksInvSqrt P (fun _ => kskEncrypt P.b 0 0 0 0) 0 ℓ 0) j -
            ((Real.sqrt (x j))⁻¹ : ℂ)‖ := by
        rintro ⟨j, hj⟩
        have hdec := decrypt_ckksInvSqrt_error_le P (s_key := 0)
          (rlk := fun _ => kskEncrypt P.b 0 0 0 0)
          (r := 0) (ℓ := ℓ) (fun h => absurd rfl h) 0 0 x (c_lo := c_lo) (M_b := M_b)
          (E_in := ((2 ^ m : ℕ) : ℝ) / 2 + E_in) (fun h => absurd rfl h) (fun h => absurd rfl h)
          (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
          (fun h => absurd rfl h) (hnowrap hm0) j (fun _ => hx0 rfl j)
        have h0 : castPoly (q := P.q ℓ) (0 : Negacyclic ℤ (2 ^ m)) = 0 := map_zero _
        rw [h0] at hdec
        linarith [hbudget j]
      exact (ite_eq_right hno).le
    | succ s =>
      have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
      simp only [hm0, hr, or_self, ↓reduceIte]
      refine (toOuterMeasure_wilkesRelin_bind_le P secretLaw rlkErrLaw {true} _ δ_s δ_in δ_rlk
        (hs hm0 hr) (hrlk hm0) fun s_key rlk hkeys => ?_).trans_eq (by
          push_cast
          ac_rfl)
      refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ _ {true} (err := 0) (hin hm0 hr)
          fun e_in he_ok => ?_).trans_eq (by simp only [add_zero])
      have hno : ¬ ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key)
          (ckksInvSqrt P rlk (s + 1) ℓ (encrypt (castPoly (q := P.q (ℓ + 2 * (s + 1))) s_key) a
            (encode hm (P.Δ (ℓ + 2 * (s + 1))) (fun i => (x i : ℂ))) e_in)) j -
          ((Real.sqrt (x j))⁻¹ : ℂ)‖ := by
        rintro ⟨j, hj⟩
        have hE := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 2 * (s + 1))).ne'
          (fun i => (x i : ℂ)) e_in 0 he_ok
        simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hE
        have hdec := decrypt_ckksInvSqrt_error_le P (fun _ => hkeys) _ _ x
          (fun _ => hc_lo hm0 hr) hx_lo hM_b (fun _ => hM_le hm0 hr)
          (fun _ => phase_encrypt (castPoly (q := P.q (ℓ + 2 * (s + 1))) s_key) a _ _)
          (fun _ => hE) (hnowrap hm0) j (fun h => absurd h hr)
        linarith [hbudget j]
      simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
        hno, ↓reduceIte, zero_le]

/-- Independent sub-Gaussian specialization of `succProbability_ckksInvSqrtDecodeErrorGame_le`
(uniform `(val_*, μ_*, σ_*)` order; collapses to `0` at `m = 0` or `r = 0`). -/
theorem succProbability_ckksInvSqrtDecodeErrorGame_le_of_subgaussian {m r ℓ B_in : ℕ}
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (2 * r - 1) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (x : Fin (2 ^ m / 2) → ℝ) {c_lo M_b ε_out : ℝ}
    (hc_lo : m ≠ 0 → r ≠ 0 → 0 < c_lo) (hx_lo : r ≠ 0 → ∀ j, c_lo ≤ x j)
    (hM_b : r ≠ 0 → ∀ j, |x j - 1| ≤ M_b) (hM_le : m ≠ 0 → r ≠ 0 → M_b ≤ 1)
    (hx0 : r = 0 → ∀ j, 0 < x j)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹) +
      ckksInvSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) <
        (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksInvSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        (Real.sqrt (x j))⁻¹ * |x j - 1| ^ (2 ^ r) ≤ ε_out)
    (hsub_s : m ≠ 0 → r ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 → r ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure) :
    (ckksInvSqrtDecodeErrorGame P r ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_out).succProbability ≤
      if m = 0 ∨ r = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin (2 * r - 1), P.ksLen (if k.val = 0 then ℓ + 1 else ℓ + 2 + k.val)) *
          2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksInvSqrtDecodeErrorGame_le P _ _ _ x hc_lo hx_lo hM_b hM_le hx0
    hnowrap hbudget _ _ _
    (fun hm0 hr => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound
      (hsub_s hm0 hr))
    (fun hm0 hr => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hm0 hr))
    (fun hm0 k => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
      (hsub_rlk hm0 k))).trans_eq ?_
  by_cases h : m = 0 ∨ r = 0
  · simp [h]
  · simp only [h, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksInvSqrtDecodeErrorGame` when `r ≠ 0`
(at `r = 0`, `ckksInvSqrt` returns deterministic `ckksScalar P ℓ 1` and ignores `inErrLaw`).
Derives `1 ≤ m` from target slot `r₀`, which appears in `hdev`. -/
theorem succProbability_ckksInvSqrtDecodeErrorGame_shift_eq_one {m r ℓ : ℕ} (hr : r ≠ 0)
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {c_lo M_b E_in ε_out : ℝ}
    (hc_lo : 0 < c_lo)
    (hx_lo : ∀ j, c_lo ≤ x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r))
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hM_b : ∀ j,
      |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r) - 1| ≤ M_b)
    (hM_le : M_b ≤ 1)
    (hnowrap : P.Δ ℓ * (Real.sqrt c_lo)⁻¹ +
      ckksInvSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev :
      let x' := x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re / P.Δ (ℓ + 2 * r)
      ε_out + (ckksInvSqrtErr P M_b r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (Real.sqrt x')⁻¹ * |x' - 1| ^ (2 ^ r)) <
        ‖((Real.sqrt x')⁻¹ : ℂ) - ((Real.sqrt (x r₀))⁻¹ : ℂ)‖)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksInvSqrtDecodeErrorGame P r ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw x
      ε_out).succProbability = 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have hm0 : m ≠ 0 := fun h => (h ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
    x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * (s + 1))
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksInvSqrtDecodeErrorGame
  rw [dite_eq_right hm0]
  refine (toOuterMeasure_wilkesRelin_bind_le P secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
    fun s_key rlk hkeys => ?_).trans_eq (by
      simp only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero])
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + 2 * (s + 1))).ne' inErrLaw shift
      (fun i => (x i : ℂ)) hin _ fun e_in hE => ?_
  have hE' j := by simpa only [← real_embed_shift_slot_eq (hreal j)] using hE j
  have hdec := decrypt_ckksInvSqrt_error_le P (fun _ => hkeys) _ _ x'
    (fun _ => hc_lo) (fun _ => hx_lo) (fun _ => hM_b) (fun _ => hM_le)
    (fun _ => phase_encrypt (castPoly (q := P.q (ℓ + 2 * (s + 1))) s_key) a _ _)
    (fun _ => hE') (by simpa only [Nat.succ_ne_zero, ↓reduceIte] using hnowrap) r₀
    (fun h => absurd h (Nat.succ_ne_zero s))
  have hex : ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (castPoly (q := P.q ℓ) s_key)
      (ckksInvSqrt P rlk (s + 1) ℓ (encrypt (castPoly (q := P.q (ℓ + 2 * (s + 1))) s_key) a
        (encode hm (P.Δ (ℓ + 2 * (s + 1))) (fun i => (x i : ℂ))) e_in)) j -
      ((Real.sqrt (x j))⁻¹ : ℂ)‖ := ⟨r₀, norm_sub_triangle_of_lt hdec hdev⟩
  simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
    decide_eq_false_iff_not]
  exact (ite_eq_right (not_not.mpr hex)).le

/-! ### 4. Closed Non-Degenerate and Boundary Witnesses -/

private noncomputable def witSqrtParams : LeveledParams 1 where
  q k := 2 ^ (50 + 35 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 35
  Δ_pos _ := by positivity
  scale_step k := by
    push_cast
    rw [show 50 + 35 * (k + 1) = 50 + 35 * k + 35 by linarith, pow_add (2 : ℝ) (50 + 35 * k),
      div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linarith
  b := 10
  ksLen k := 5 + 4 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 7
  secretBound := 7
  freshBound := 4

private def witSqrtCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witSqrtCoinLaw (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin d => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witSqrtCoinVal (ω i)

private theorem witSqrtCoinLaw_supp {d : ℕ} :
    ∀ e ∈ (witSqrtCoinLaw d).support, ∀ i, |e.coeffs i| ≤ (7 : ℤ) := by
  intro e he i
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  change |witSqrtCoinVal (ω i)| ≤ 7
  cases ω i <;> decide

private theorem witSqrtCoinLaw_embed_supp {m : ℕ} :
    ∀ e ∈ (witSqrtCoinLaw (2 ^ m)).support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ 2 ^ m * 7 :=
  fun e he j => (norm_embedInt_le (pow_ne_zero m two_ne_zero) e (B := (7 : ℕ))
    (fun i => by exact_mod_cast witSqrtCoinLaw_supp e he i) j).trans_eq (by
      push_cast
      rfl)

private theorem witSqrt_weighted_lt_one (C : ℕ) (hC : C < 2 ^ 31) :
    (C : ℝ≥0) *
      Real.toNNReal (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) < 1 := by
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal',
    max_eq_left (by positivity : (0 : ℝ) ≤ 2 * Real.exp _)]
  have ht : Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 32 := by
    rw [show -((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -(32 : ℝ) by norm_num]
    exact Real.exp_le_half_pow 32 (by norm_num)
  have hC' : (C : ℝ) < (2 : ℝ) ^ 31 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hC
  have hmul : (C : ℝ) * (2 * (1 / 2 : ℝ) ^ 32) < 1 := by
    have : (2 : ℝ) * (1 / 2 : ℝ) ^ 32 = ((2 : ℝ) ^ 31)⁻¹ := by norm_num
    rw [this]
    exact (mul_lt_mul_of_pos_right hC' (by positivity)).trans_eq (by simp)
  nlinarith

private theorem witSqrt_embed_shift_re (j : Fin (2 ^ 1 / 2)) :
    (embedInt (pow_ne_zero 1 two_ne_zero) ((2 ^ 34 : ℤ) • (1 : Negacyclic ℤ (2 ^ 1))) j).re =
      (2 ^ 34 : ℝ) := by
  rw [map_zsmul, map_one]
  norm_num

private theorem witSqrt_embed_shift_im (j : Fin (2 ^ 1 / 2)) :
    (embedInt (pow_ne_zero 1 two_ne_zero) ((2 ^ 34 : ℤ) • (1 : Negacyclic ℤ (2 ^ 1))) j).im =
      0 := by
  rw [map_zsmul, map_one]
  simp

private theorem witSqrt_count_lt :
    2 ^ 1 + 2 ^ 1 +
      (∑ k : Fin (2 * 2 - 1), witSqrtParams.ksLen (if k.val = 0 then 0 + 1 else 0 + 2 + k.val)) *
        2 ^ 1 < 2 ^ 31 := by
  change 2 ^ 1 + 2 ^ 1 +
    (∑ k : Fin 3, (5 + 4 * (if k.val = 0 then 1 else 2 + k.val))) * 2 ^ 1 < 2 ^ 31
  norm_num [Fin.sum_univ_three]

private theorem witSqrt_sqrt_bounds :
    Real.sqrt (3 / 4) ≤ 7 / 8 ∧ 10 / 9 ≤ Real.sqrt (5 / 4) ∧ Real.sqrt (5 / 4) ≤ 2 ∧
      (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) :=
  ⟨Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩,
    Real.le_sqrt_of_sq_le (by norm_num),
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩,
    Real.le_sqrt_of_sq_le (by norm_num)⟩

private theorem witSqrt_inv_bounds :
    (Real.sqrt (3 / 4))⁻¹ ≤ 2 ∧ (8 / 7 : ℝ) ≤ (Real.sqrt (3 / 4))⁻¹ ∧
      (Real.sqrt (5 / 4))⁻¹ ≤ 9 / 10 := by
  obtain ⟨hs34_le, hs54_ge, _, hs34_ge⟩ := witSqrt_sqrt_bounds
  exact ⟨(inv_anti₀ (by norm_num) hs34_ge).trans_eq (by norm_num),
    (show (8 / 7 : ℝ) = (7 / 8 : ℝ)⁻¹ by norm_num).trans_le (inv_anti₀ (by linarith) hs34_le),
    (inv_anti₀ (by norm_num) hs54_ge).trans_eq (by norm_num)⟩

private theorem witSqrt_hsub : ∀ _ : Fin (2 ^ 1),
    HasSubgaussianMGF (fun y => (witSqrtCoinVal y : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure :=
  fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin

-- Closed CKKS square root at `m = 1, d = 2, r = 2` (depth `4`) on `x = ![3 / 4]` with fair `±1`
-- coin laws (`σ = 1, B = 7`): sub-Gaussian `< 1` and exact `= 1` under
-- `shift = (2 ^ 34 : ℤ) • 1`.
private example :
    let law := witSqrtCoinLaw (2 ^ 1)
    let rlk : Fin (2 * 2 - 1) → PMF (Negacyclic ℤ (2 ^ 1)) := fun _ => law
    let shift : Negacyclic ℤ (2 ^ 1) := (2 ^ 34 : ℤ) • 1
    (ckksSqrtDecodeErrorGame witSqrtParams 2 0 law law rlk (fun _ => 3 / 4)
      (1 / 100)).succProbability < 1 ∧
    (ckksSqrtDecodeErrorGame witSqrtParams 2 0 law (law.map (· + shift)) rlk (fun _ => 3 / 4)
      (1 / 100)).succProbability = 1 := by
  intro law rlk shift
  obtain ⟨hs34_le, hs54_ge, hs54_le, _⟩ := witSqrt_sqrt_bounds
  have hEs :
      ckksSqrtErr witSqrtParams (1 / 4) 2 0 (((2 ^ 1 : ℕ) : ℝ) / 2 + 2 ^ 1 * 7) < 2 ^ 15 := by
    simp only [ckksSqrtErr, ckksWilkesLoopErr, mulRescaleErr, dropErr, linCombErr, rescaleNoise,
      rescaleNoiseOfBound, witSqrtParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num
  have hnw : witSqrtParams.Δ 0 * (1 + 1 / 4) +
      ckksSqrtErr witSqrtParams (1 / 4) 2 0 (((2 ^ 1 : ℕ) : ℝ) / 2 + 2 ^ 1 * 7) <
      (witSqrtParams.q 0 : ℝ) / 2 := by
    rw [show witSqrtParams.Δ 0 = (2 : ℝ) ^ 35 from rfl,
      show (witSqrtParams.q 0 : ℝ) = (2 : ℝ) ^ 50 by norm_num [witSqrtParams]]
    linarith
  have hΔ : witSqrtParams.Δ 0 = 2 ^ 35 := rfl
  have hx54 : (3 / 4 : ℝ) + (2 ^ 34 : ℝ) / (2 : ℝ) ^ 35 = 5 / 4 := by norm_num
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (succProbability_ckksSqrtDecodeErrorGame_le_of_subgaussian
      (B_in := 7) (M_b := 1 / 4) witSqrtParams witSqrtCoinVal _ 1 witSqrtCoinVal _ 1
      witSqrtCoinVal _ 1 (fun _ => 3 / 4) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnw)
      (fun _ => by
        have hEs' : ckksSqrtErr witSqrtParams (1 / 4) 2 0 15 < 2 ^ 15 := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat,
            (by norm_num : (2 : ℝ) ^ 1 / 2 + 2 ^ 1 * 7 = 15)] using hEs
        rw [hΔ, show |(3 / 4 : ℝ) - 1| ^ (2 ^ 2) = 1 / 256 by norm_num]
        nlinarith)
      (fun _ _ => witSqrt_hsub) (fun _ => witSqrt_hsub) (fun _ _ => witSqrt_hsub)) ?_
    simp only [(by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), ↓reduceIte,
      show witSqrtParams.secretBound = 7 from rfl, show witSqrtParams.kskBound = 7 from rfl]
    simpa only [← add_mul, ← Nat.cast_add] using witSqrt_weighted_lt_one _ witSqrt_count_lt
  · exact succProbability_ckksSqrtDecodeErrorGame_shift_eq_one (M_b := 1 / 4)
      (E_in := 2 ^ 1 * 7) witSqrtParams law law rlk (fun _ => 3 / 4) shift ⟨0, by decide⟩
      witSqrt_embed_shift_im
      (fun j => by
        rw [witSqrt_embed_shift_re, show witSqrtParams.Δ (0 + 2 * 2) = (2 : ℝ) ^ 35 from rfl, hx54]
        norm_num)
      (by norm_num) hnw
      (by
        dsimp only
        rw [witSqrt_embed_shift_re, show witSqrtParams.Δ (0 + 2 * 2) = (2 : ℝ) ^ 35 from rfl, hΔ,
          hx54, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          show |(5 / 4 : ℝ) - 1| ^ (2 ^ 2) = 1 / 256 by norm_num,
          abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt (5 / 4) - Real.sqrt (3 / 4) by linarith)]
        linarith)
      (fun _ => witSqrtCoinLaw_supp) witSqrtCoinLaw_embed_supp (fun _ => witSqrtCoinLaw_supp)

-- Closed CKKS inverse square root at `m = 1, d = 2, r = 2` (depth `4`) on `x = ![3 / 4]` with fair
-- `±1` coin laws (`σ = 1, B = 7`): sub-Gaussian `< 1` and exact `= 1` under
-- `shift = (2 ^ 34 : ℤ) • 1`.
private example :
    let law := witSqrtCoinLaw (2 ^ 1)
    let rlk : Fin (2 * 2 - 1) → PMF (Negacyclic ℤ (2 ^ 1)) := fun _ => law
    let shift : Negacyclic ℤ (2 ^ 1) := (2 ^ 34 : ℤ) • 1
    (ckksInvSqrtDecodeErrorGame witSqrtParams 2 0 law law rlk (fun _ => 3 / 4)
      (1 / 100)).succProbability < 1 ∧
    (ckksInvSqrtDecodeErrorGame witSqrtParams 2 0 law (law.map (· + shift)) rlk (fun _ => 3 / 4)
      (1 / 100)).succProbability = 1 := by
  intro law rlk shift
  obtain ⟨hinv34_le, hinv34_ge, hinv54_le⟩ := witSqrt_inv_bounds
  have hEi :
      ckksInvSqrtErr witSqrtParams (1 / 4) 2 0 (((2 ^ 1 : ℕ) : ℝ) / 2 + 2 ^ 1 * 7) < 2 ^ 15 := by
    simp only [ckksInvSqrtErr, ckksWilkesLoopErr, mulRescaleErr, dropErr, linCombErr, rescaleNoise,
      rescaleNoiseOfBound, witSqrtParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num
  have hnw : witSqrtParams.Δ 0 * (Real.sqrt (3 / 4))⁻¹ +
      ckksInvSqrtErr witSqrtParams (1 / 4) 2 0 (((2 ^ 1 : ℕ) : ℝ) / 2 + 2 ^ 1 * 7) <
      (witSqrtParams.q 0 : ℝ) / 2 := by
    rw [show witSqrtParams.Δ 0 = (2 : ℝ) ^ 35 from rfl,
      show (witSqrtParams.q 0 : ℝ) = (2 : ℝ) ^ 50 by norm_num [witSqrtParams]]
    linarith
  have hΔ : witSqrtParams.Δ 0 = 2 ^ 35 := rfl
  have hx54 : (3 / 4 : ℝ) + (2 ^ 34 : ℝ) / (2 : ℝ) ^ 35 = 5 / 4 := by norm_num
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (succProbability_ckksInvSqrtDecodeErrorGame_le_of_subgaussian
      (B_in := 7) (c_lo := 3 / 4) (M_b := 1 / 4) witSqrtParams witSqrtCoinVal _ 1 witSqrtCoinVal
      _ 1 witSqrtCoinVal _ 1 (fun _ => 3 / 4) (fun _ _ => by norm_num) (fun _ _ => le_rfl)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun h => absurd h (by decide))
      (fun _ => by
        simp only [(by decide : ¬((2 : ℕ) = 0)), ↓reduceIte]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnw)
      (fun _ => by
        have hEi' : ckksInvSqrtErr witSqrtParams (1 / 4) 2 0 15 < 2 ^ 15 := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat,
            (by norm_num : (2 : ℝ) ^ 1 / 2 + 2 ^ 1 * 7 = 15)] using hEi
        rw [hΔ, show |(3 / 4 : ℝ) - 1| ^ (2 ^ 2) = 1 / 256 by norm_num]
        nlinarith)
      (fun _ _ => witSqrt_hsub) (fun _ _ => witSqrt_hsub) (fun _ _ => witSqrt_hsub)) ?_
    simp only [(by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), or_self, ↓reduceIte,
      show witSqrtParams.secretBound = 7 from rfl, show witSqrtParams.kskBound = 7 from rfl]
    simpa only [← add_mul, ← Nat.cast_add] using witSqrt_weighted_lt_one _ witSqrt_count_lt
  · exact succProbability_ckksInvSqrtDecodeErrorGame_shift_eq_one (by decide) (c_lo := 5 / 4)
      (M_b := 1 / 4) (E_in := 2 ^ 1 * 7) witSqrtParams law law rlk (fun _ => 3 / 4) shift
      ⟨0, by decide⟩ (by norm_num)
      (fun j => by
        rw [witSqrt_embed_shift_re, show witSqrtParams.Δ (0 + 2 * 2) = (2 : ℝ) ^ 35 from rfl, hx54])
      witSqrt_embed_shift_im
      (fun j => by
        rw [witSqrt_embed_shift_re, show witSqrtParams.Δ (0 + 2 * 2) = (2 : ℝ) ^ 35 from rfl, hx54]
        norm_num)
      (by norm_num)
      (by
        rw [show witSqrtParams.Δ 0 = (2 : ℝ) ^ 35 from rfl,
          show (witSqrtParams.q 0 : ℝ) = (2 : ℝ) ^ 50 by norm_num [witSqrtParams]]
        linarith)
      (by
        dsimp only
        rw [witSqrt_embed_shift_re, show witSqrtParams.Δ (0 + 2 * 2) = (2 : ℝ) ^ 35 from rfl, hΔ,
          hx54, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, show |(5 / 4 : ℝ) - 1| ^ (2 ^ 2) = 1 / 256 by norm_num,
          abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ (Real.sqrt (3 / 4))⁻¹ -
            (Real.sqrt (5 / 4))⁻¹ by linarith)]
        linarith)
      witSqrtCoinLaw_supp witSqrtCoinLaw_embed_supp (fun _ => witSqrtCoinLaw_supp)

-- Boundary witnesses: `r = 0` with arbitrary `secretLaw`/`rlkErrLaw` (and arbitrary `inErrLaw` for
-- `ckksInvSqrt`), plus `m = 0` short-circuit `= 0` for both games even at `ε_out = -1`.
private example (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ 1)))
    (rlkErrLaw : Fin (2 * 0 - 1) → PMF (Negacyclic ℤ (2 ^ 1)))
    (s0 e0 : PMF (Negacyclic ℤ (2 ^ 0))) (rlk0 : Fin (2 * 2 - 1) → PMF (Negacyclic ℤ (2 ^ 0)))
    (P0 : LeveledParams 0) :
    (ckksSqrtDecodeErrorGame witSqrtParams 0 0 secretLaw (PMF.pure 0) rlkErrLaw (fun _ => 1)
      (1 / 100)).succProbability = 0 ∧
    (ckksInvSqrtDecodeErrorGame witSqrtParams 0 0 secretLaw inErrLaw rlkErrLaw (fun _ => 1)
      (1 / 100)).succProbability = 0 ∧
    (ckksSqrtDecodeErrorGame P0 2 0 s0 e0 rlk0 Fin.elim0 (-1)).succProbability = 0 ∧
    (ckksInvSqrtDecodeErrorGame P0 2 0 s0 e0 rlk0 Fin.elim0 (-1)).succProbability = 0 := by
  have hp0 : (PMF.pure (0 : Negacyclic ℤ (2 ^ 1))).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ 1 / 2), ‖embedInt (pow_ne_zero 1 two_ne_zero) e j‖ ≤ (0 : ℝ)} ≤
      (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he j => by
      rw [(PMF.mem_support_pure_iff 0 e).mp he]
      simp
  refine ⟨le_antisymm ?_ (by simp), le_antisymm ?_ (by simp), ?_, ?_⟩
  · simpa only [(by decide : (1 : ℕ) ≠ 0), ↓reduceIte, mul_zero, Nat.zero_sub,
      Finset.sum_eq_zero (fun (k : Fin 0) _ => k.elim0), add_zero, ENNReal.coe_zero] using
      succProbability_ckksSqrtDecodeErrorGame_le (ℓ := 0) witSqrtParams secretLaw (PMF.pure 0)
        rlkErrLaw (fun _ => 1) (M_b := 0) (E_in := 0) (ε_out := 1 / 100) (fun _ => by norm_num)
        (fun _ => by norm_num)
        (fun _ => by norm_num [ckksSqrtErr, witSqrtParams])
        (fun _ => by norm_num [ckksSqrtErr, witSqrtParams])
        0 0 Fin.elim0 (fun _ h => absurd rfl h) (fun _ => hp0) (fun _ k => k.elim0)
  · simpa only [or_true, ↓reduceIte, ENNReal.coe_zero] using
      succProbability_ckksInvSqrtDecodeErrorGame_le witSqrtParams secretLaw inErrLaw rlkErrLaw
        (fun _ => 1) (c_lo := 0) (M_b := 0) (E_in := 0) (ε_out := 1 / 100)
        (fun _ h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun _ h => absurd rfl h) (fun _ _ => by norm_num)
        (fun _ => by norm_num [ckksInvSqrtErr, witSqrtParams])
        (fun _ => by norm_num [ckksInvSqrtErr, witSqrtParams])
        0 0 Fin.elim0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ k => k.elim0)
  · rw [ckksSqrtDecodeErrorGame, dite_eq_left rfl]
    exact Game.succProbability_pure_false
  · rw [ckksInvSqrtDecodeErrorGame, dite_eq_left rfl]
    exact Game.succProbability_pure_false

end Cslib.Crypto.RLWE.CKKS
