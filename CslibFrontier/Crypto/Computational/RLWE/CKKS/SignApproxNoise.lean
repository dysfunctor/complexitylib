/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SignApprox
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Homomorphic CKKS Sign, Comparison, and ReLU

Probabilistic approximate decoding-error companion to
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApprox.lean`, reusing
`ckksWindowRelinKeyLaw`, `toOuterMeasure_relinWindow_bind_le`, `embedInt_encode_shift_sub_le`,
`toOuterMeasure_polyOfCoeffLaw_mul_le`, `toOuterMeasure_embed_poly_le`, and
`toOuterMeasure_shift_embed_bind_le` from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/RelinWindowNoise.lean` to analyze all three leveled
cubic Newton–Schulz protocols (background: [CheonKimKimSong2017], [Hoeffding1963],
[LeeLeeLeeKimNo2021], [Vershynin2018]):

1. **Iterative sign (`ckksIterSignErrorGame`)**: `3 * k` active relinearization levels
   `[ℓ + 1, ℓ + 3 * k]` and one input ciphertext `ct_x`, with `succProbability_*_le`,
   `_le_of_subgaussian`, and `_noiseShift_eq_one`. At `k = 0`, `ckksIterSign` is the identity, so
   no relinearization keys or secret-norm bound are needed (`hs`/`hsub_s` guarded on `k ≠ 0 →`,
   bound `if k = 0 then 0 else δ_s`).
2. **Homomorphic comparison (`ckksCompareErrorGame`)**: `3 * (k + 1)` active relinearization
   levels `[ℓ + 1, ℓ + 3 * (k + 1)]` and two independent input ciphertexts `(ct_a, ct_b)` with
   independent uniform masks and error laws `(inErrLawA, inErrLawB)`, yielding a four-source tail
   union bound `δ_s + δ_a + δ_b + ∑ rlk`, sub-Gaussian specialization over four distinct finite
   coordinate carriers, and exact `= 1` noise-shift failure shifting `e_a` by `shift • 1`.
3. **Homomorphic ReLU (`ckksReluErrorGame`)**: `1 + 3 * (k + 1)` active relinearization levels
   `[ℓ + 1, ℓ + 1 + 3 * (k + 1)]` and one input ciphertext `ct_x`, yielding a gap-free uniform
   probabilistic error bound against `max (x r) 0` on all of `[-1, 1]` plus exact `= 1`
   noise-shift failure.

## Scope

* All bounds feed entrywise `ℓ_∞` tail events into the deterministic worst-case bounds
  `decrypt_ckksIterSign_error_le`, `decrypt_ckksCompare_error_le`, and `decrypt_ckksRelu_error_le`.
* Variance-based error propagation, computational hardness assumptions, circular security, and
  runtime certificates are out of scope.
* **Zero-proxy convention:** none of the `_le_of_subgaussian` theorems require positivity of the
  variance proxy parameters (`σ_s, σ_in, σ_a, σ_b, σ_rlk : ℝ≥0`); at `σ = 0`, Lean's division
  yields the valid trivial tail `2 * exp 0 = 2`.
* **Empty-active-slot regime:** `ckksIterSignErrorGame` and `ckksCompareErrorGame` filter slots by
  `δ ≤ |x r|` and `δ ≤ |a r - b r|`, so when no active slot exists both games return `PMF.pure
  false` (`succProbability = 0`) unconditionally with all remaining premises guarded on
  `(∃ r, ...) →` (gap-free `ckksReluErrorGame` has no slot filter).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksIterSignErrorGame`: decoding-error game for `ckksIterSign`.
* `Cslib.Crypto.RLWE.CKKS.ckksCompareErrorGame`: decoding-error game for `ckksCompare`.
* `Cslib.Crypto.RLWE.CKKS.ckksReluErrorGame`: decoding-error game for `ckksRelu`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksIterSignErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksIterSignErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksIterSignErrorGame_noiseShift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift failure for `ckksIterSign`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksCompareErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksCompareErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksCompareErrorGame_noiseShift_eq_one`: four-source
  tail union bound, sub-Gaussian specialization, and exact `= 1` noise-shift failure for
  `ckksCompare`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksReluErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksReluErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksReluErrorGame_noiseShift_eq_one`: gap-free tail
  union bound, sub-Gaussian specialization, and exact `= 1` noise-shift failure for `ckksRelu`.

## References

Background references only.

* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology -- ASIACRYPT 2017, Lecture Notes in Computer
  Science, vol. 10624, pp. 409--437, Springer, 2017][CheonKimKimSong2017].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Joon-Woo Lee, Eunsang Lee, Yongwoo Lee, Young-Sik Kim, and Jong-Seon No,
  *High-Precision Bootstrapping of RNS-CKKS Homomorphic Encryption Using Optimal Minimax
  Polynomial Approximation and Inverse Sine Function*, Advances in Cryptology -- EUROCRYPT 2021,
  Lecture Notes in Computer Science, pp. 618--647, Springer International Publishing,
  2021][LeeLeeLeeKimNo2021].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open Cslib.ForMathlib.Polynomial.Chebyshev ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Iterative Homomorphic Sign (`ckksIterSignErrorGame`) -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksIterSign`: samples an integer secret
`s_key`, `3 * k` active relinearization keys at levels `[ℓ + 1, ℓ + 3 * k]`, a uniform input mask
`a` modulo `P.q (ℓ + 3 * k)`, and an integer input error `e_in`; encrypts `x`, runs
`ckksIterSign P rlk k ℓ`, decrypts at level `ℓ`, and returns `true` iff some slot with `δ ≤ |x r|`
exceeds `ε_target` from `if 0 < x r then 1 else -1`. -/
@[expose] noncomputable def ckksIterSignErrorGame {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (k ℓ : ℕ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (3 * k) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (δ ε_target : ℝ) : Game :=
  let _ : NeZero (P.q (ℓ + 3 * k)) := ⟨(P.q_pos _).ne'⟩
  do
    let s_key ← secretLaw
    let rlk ←
      if hk : k = 0 then
        PMF.pure fun n =>
          kskEncrypt P.b (castPoly (q := P.q n) s_key) ((castPoly (q := P.q n) s_key) ^ 2) 0 0
      else
        ckksWindowRelinKeyLaw P ℓ (3 * k - 1) s_key fun j => rlkErrLaw (j.cast (by omega))
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 3 * k))) (2 ^ m))
    let e_in ← inErrLaw
    let ct_x := encrypt (castPoly (q := P.q (ℓ + 3 * k)) s_key) a
      (encode hm (P.Δ (ℓ + 3 * k)) (fun r => (x r : ℂ))) e_in
    let ct_out := ckksIterSign P rlk k ℓ ct_x
    pure (decide (∃ r : Fin (2 ^ m / 2), δ ≤ |x r| ∧
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out r - ((if 0 < x r then 1 else -1 : ℝ) : ℂ)‖))

private theorem embedInt_encode_add_real_le {m lvl : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (x : Fin (2 ^ m / 2) → ℝ) (e : Negacyclic ℤ (2 ^ m)) {E : ℝ}
    (he : ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E)
    (r : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm (P.Δ lvl) (fun j => (x j : ℂ)) + e) r -
      (P.Δ lvl : ℂ) * (x r : ℂ)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E := by
  simpa only [map_zero, Pi.zero_apply, mul_zero, add_zero] using
    embedInt_encode_shift_sub_le hm (P.Δ_pos lvl).ne' (fun j => (x j : ℂ)) e 0 he r

private theorem real_shift_slot_eq {m : ℕ} {Δ : ℝ} (x : Fin (2 ^ m / 2) → ℝ) (shift : ℤ)
    (r : Fin (2 ^ m / 2)) :
    (x r : ℂ) + (Δ : ℂ)⁻¹ *
      embedInt (pow_ne_zero m two_ne_zero) (shift • (1 : Negacyclic ℤ (2 ^ m))) r =
      ((x r + (shift : ℝ) / Δ : ℝ) : ℂ) := by
  simp only [zsmul_eq_mul, mul_one, map_intCast, Pi.intCast_apply]
  push_cast
  ring

private theorem toOuterMeasure_real_shift_bind_le {m lvl : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (shift : ℤ) (x : Fin (2 ^ m / 2) → ℝ) {E : ℝ}
    (herr : errLaw.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E} ≤ 0)
    (cont : Negacyclic ℤ (2 ^ m) → PMF Bool)
    (hgood : ∀ e_in, (∀ r : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm (P.Δ lvl) (fun j => (x j : ℂ)) + e_in) r -
        (P.Δ lvl : ℂ) * ((x r + (shift : ℝ) / P.Δ lvl : ℝ) : ℂ)‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 + E) → (cont e_in).toOuterMeasure {false} ≤ 0) :
    (errLaw.bind fun e₀ => cont (e₀ + shift • (1 : Negacyclic ℤ (2 ^ m)))).toOuterMeasure {false} ≤
      0 := by
  simpa only [PMF.bind_map, Function.comp_def] using
    toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos lvl).ne' errLaw (shift • 1) (fun j => (x j : ℂ))
      (fun e he => not_not.mp (Set.disjoint_left.mp
        ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp (nonpos_iff_eq_zero.mp herr)) he))
      cont fun e_in hE => hgood e_in fun r => by simpa only [real_shift_slot_eq] using hE r

private theorem toOuterMeasure_singleIn_le {m : ℕ} (P : LeveledParams m)
    (ℓ numLevels ℓ_in : ℕ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (numLevels + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (badIn : Set (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → ((n : ℕ) → KeySwitchKey (2 ^ m) (P.q n) (P.ksLen n)) →
      Negacyclic (ZMod (P.q ℓ_in)) (2 ^ m) → Negacyclic ℤ (2 ^ m) → PMF Bool)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (numLevels + 1) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk j)
    (hgood : ∀ s_key rlk a e_in, P.ValidRelinKeys s_key rlk → e_in ∉ badIn →
      (cont s_key rlk a e_in).toOuterMeasure ev ≤ 0) :
    let _ : NeZero (P.q ℓ_in) := ⟨(P.q_pos ℓ_in).ne'⟩
    (do
      let s_key ← secretLaw
      let rlk ← ckksWindowRelinKeyLaw P ℓ numLevels s_key rlkErrLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_in)) (2 ^ m))
      let e_in ← inErrLaw
      cont s_key rlk a e_in).toOuterMeasure ev ≤
      ((δ_s + δ_in +
        ∑ j : Fin (numLevels + 1), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j : ℝ≥0) : ℝ≥0∞) := by
  let _ : NeZero (P.q ℓ_in) := ⟨(P.q_pos ℓ_in).ne'⟩
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw ev
    (fun s_key rlk => do
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_in)) (2 ^ m))
      let e_in ← inErrLaw
      cont s_key rlk a e_in)
    δ_s δ_in δ_rlk hs hrlk fun s_key rlk hkeys => by
      simp only [pmf_norm]
      exact Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        (Probability.PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev 0
          fun e_in _ he_ok => hgood s_key rlk a e_in hkeys he_ok).trans
          (by simpa only [add_zero] using hin)).trans_eq (by
    push_cast
    ring)

/-- Windowed secret, relinearization-key, and single-input tail-peeling wrapper that skips the
secret and relinearization-key bounds when `k = 0`. -/
private theorem toOuterMeasure_ckksWindowSingleIn_or_zero_bind_le {m : ℕ} (P : LeveledParams m)
    (ℓ k ℓ_in : ℕ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (3 * k) → PMF (Negacyclic ℤ (2 ^ m)))
    (badIn : Set (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → ((n : ℕ) → KeySwitchKey (2 ^ m) (P.q n) (P.ksLen n)) →
      Negacyclic (ZMod (P.q ℓ_in)) (2 ^ m) → Negacyclic ℤ (2 ^ m) → PMF Bool)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (3 * k) → ℝ≥0)
    (hs : k ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk j)
    (hgood : ∀ s_key rlk a e_in, (k ≠ 0 → P.ValidRelinKeys s_key rlk) → e_in ∉ badIn →
      (cont s_key rlk a e_in).toOuterMeasure ev ≤ 0) :
    let _ : NeZero (P.q ℓ_in) := ⟨(P.q_pos ℓ_in).ne'⟩
    (do
      let s_key ← secretLaw
      let rlk ←
        if hk : k = 0 then
          PMF.pure fun n =>
            kskEncrypt P.b (castPoly (q := P.q n) s_key) ((castPoly (q := P.q n) s_key) ^ 2) 0 0
        else
          ckksWindowRelinKeyLaw P ℓ (3 * k - 1) s_key fun j => rlkErrLaw (j.cast (by omega))
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_in)) (2 ^ m))
      let e_in ← inErrLaw
      cont s_key rlk a e_in).toOuterMeasure ev ≤
      (((if k = 0 then 0 else δ_s) + δ_in +
        ∑ j : Fin (3 * k), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  let _ : NeZero (P.q ℓ_in) := ⟨(P.q_pos ℓ_in).ne'⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceDIte, ↓reduceIte, zero_add, Nat.mul_zero, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, pmf_norm, PMF.pure_bind]
    exact Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s_key =>
      Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (Probability.PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev 0
        fun e_in _ he_ok => hgood s_key _ a e_in (fun h => absurd rfl h) he_ok).trans
        (by simpa only [add_zero] using hin)
  · simp only [hk0, ↓reduceDIte, ↓reduceIte]
    have hidx : 3 * k - 1 + 1 = 3 * k := by omega
    have hsum : ∑ j : Fin (3 * k - 1 + 1),
          (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk (j.cast hidx) =
        ∑ j : Fin (3 * k), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j :=
      Finset.sum_equiv (finCongr hidx) (by simp) (by simp)
    refine (toOuterMeasure_singleIn_le P ℓ (3 * k - 1) ℓ_in secretLaw inErrLaw
      (fun j => rlkErrLaw (j.cast hidx)) badIn ev cont δ_s δ_in (fun j => δ_rlk (j.cast hidx))
      (hs hk0) hin (fun j => hrlk (j.cast hidx))
      fun s_key rlk a e_in hkeys he_ok => hgood s_key rlk a e_in (fun _ => hkeys) he_ok).trans_eq
      (by rw [hsum])

/-- Tail union bound for `ckksIterSignErrorGame` (`k = k₁ + k₂` cubic steps): guards all
active-slot premises on `∃ r, δ ≤ |x r|` (returning `0` when no slot is active) and guards `hs` on
`k₁ + k₂ ≠ 0 →` since `ckksIterSign` is the identity at `0` steps. -/
theorem succProbability_ckksIterSignErrorGame_le {m k₁ k₂ ℓ : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (3 * (k₁ + k₂)) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in δ ε_target : ℝ}
    (hx : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) → ∀ r, |x r| ≤ 1)
    (hnowrap : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) →
      P.Δ ℓ + ckksIterSignErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hk₁ : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) →
      ckksIterSignErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (2 / 3) * (3 / 4) ^ (2 ^ k₂) ≤ ε_target)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (3 * (k₁ + k₂)) → ℝ≥0)
    (hs : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) → k₁ + k₂ ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) → inErrLaw.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_in} ≤ δ_in)
    (hrlk : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) →
      ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk j) :
    (ckksIterSignErrorGame hm P (k₁ + k₂) ℓ secretLaw inErrLaw rlkErrLaw x δ
      ε_target).succProbability ≤
      if ∃ r : Fin (2 ^ m / 2), δ ≤ |x r| then
        (if k₁ + k₂ = 0 then 0 else δ_s) + δ_in +
          ∑ j : Fin (3 * (k₁ + k₂)), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j
      else 0 := by
  classical
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold ckksIterSignErrorGame
  by_cases hact : ∃ r : Fin (2 ^ m / 2), δ ≤ |x r|
  · simp only [hact, ↓reduceIte]
    exact toOuterMeasure_ckksWindowSingleIn_or_zero_bind_le P ℓ (k₁ + k₂) (ℓ + 3 * (k₁ + k₂))
      secretLaw inErrLaw rlkErrLaw _ {true} _ δ_s δ_in δ_rlk (hs hact) (hin hact) (hrlk hact)
      fun s_key rlk a e_in hkeys he_ok => by
        have hE := embedInt_encode_add_real_le (lvl := ℓ + 3 * (k₁ + k₂)) hm P x e_in
          (not_not.mp he_ok)
        suffices hno : ¬ ∃ r : Fin (2 ^ m / 2), δ ≤ |x r| ∧
            ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
              (ckksIterSign P rlk (k₁ + k₂) ℓ
                (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂))) s_key) a
                  (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in)) r -
              ((if 0 < x r then 1 else -1 : ℝ) : ℂ)‖ by
          simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
            decide_eq_true_eq, hno, ↓reduceIte, le_rfl]
        rintro ⟨r, hxr, hr⟩
        have hdec := decrypt_ckksIterSign_error_le P s_key rlk k₁ k₂ ℓ hkeys
          (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂))) s_key) a
            (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in)
          (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂))) (fun r => (x r : ℂ)) + e_in)
          x (phase_encrypt _ _ _ _) (hx hact) hE (hnowrap hact) (hk₁ hact) r hxr
        linarith [hbudget hact]
  · simp only [hact, ↓reduceIte, ENNReal.coe_zero]
    let _ : NeZero (P.q (ℓ + 3 * (k₁ + k₂))) := ⟨(P.q_pos _).ne'⟩
    have hno (s_key : Negacyclic ℤ (2 ^ m))
        (rlk : (n : ℕ) → KeySwitchKey (2 ^ m) (P.q n) (P.ksLen n))
        (a : Negacyclic (ZMod (P.q (ℓ + 3 * (k₁ + k₂)))) (2 ^ m))
        (e_in : Negacyclic ℤ (2 ^ m)) :
        (PMF.pure (decide (∃ r : Fin (2 ^ m / 2), δ ≤ |x r| ∧
          ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
            (ckksIterSign P rlk (k₁ + k₂) ℓ (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂)))
              s_key) a (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in)) r -
            ((if 0 < x r then 1 else -1 : ℝ) : ℂ)‖))).toOuterMeasure {true} ≤ 0 := by
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
        decide_eq_true_eq, ite_eq_right_iff, nonpos_iff_eq_zero]
      exact fun ⟨r, hxr, _⟩ => (hact ⟨r, hxr⟩).elim
    simp only [pmf_norm]
    refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s_key => ?_
    by_cases hk0 : k₁ + k₂ = 0
    · simp only [hk0, ↓reduceDIte]
      refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        Probability.PMF.toOuterMeasure_bind_le inErrLaw _ _ fun e_in => ?_
      simpa only [hk0] using hno s_key
        (fun n => kskEncrypt P.b (castPoly (q := P.q n) s_key)
          ((castPoly (q := P.q n) s_key) ^ 2) 0 0) a e_in
    · simp only [hk0, ↓reduceDIte]
      exact Probability.PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
        Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        Probability.PMF.toOuterMeasure_bind_le inErrLaw _ _ fun e_in => hno s_key rlk a e_in

/-- Independent sub-Gaussian specialization of `succProbability_ckksIterSignErrorGame_le` across
distinct finite coordinate carriers, guarding active-slot premises on `∃ r, δ ≤ |x r|` and
`hsub_s` on `k₁ + k₂ ≠ 0 →`. -/
theorem succProbability_ckksIterSignErrorGame_le_of_subgaussian {m k₁ k₂ ℓ : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_in : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (3 * (k₁ + k₂)) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (x : Fin (2 ^ m / 2) → ℝ) {δ ε_target : ℝ}
    (hsub_s : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) → k₁ + k₂ ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) →
      ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) →
      ∀ j i, HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk j i).toMeasure)
    (hx : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) → ∀ r, |x r| ≤ 1)
    (hnowrap : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) →
      P.Δ ℓ + ckksIterSignErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hk₁ : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : (∃ r : Fin (2 ^ m / 2), δ ≤ |x r|) →
      ckksIterSignErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        (2 / 3) * (3 / 4) ^ (2 ^ k₂) ≤ ε_target) :
    (ckksIterSignErrorGame hm P (k₁ + k₂) ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun j => (Probability.PMF.pi (μ_rlk j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x δ ε_target).succProbability ≤
      if ∃ r : Fin (2 ^ m / 2), δ ≤ |x r| then
        (if k₁ + k₂ = 0 then 0 else (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ j : Fin (3 * (k₁ + k₂)), P.ksLen (ℓ + 1 + j.val)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))
      else 0 := by
  classical
  refine (succProbability_ckksIterSignErrorGame_le hm P _ _ _ x hx hnowrap hk₁ hbudget _ _ _
    (fun hact hk0 => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound
      (hsub_s hact hk0))
    (fun hact => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hact))
    (fun hact j => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk j) σ_rlk P.kskBound
      (hsub_rlk hact j))).trans_eq ?_
  by_cases hact : ∃ r : Fin (2 ^ m / 2), δ ≤ |x r| <;> simp only [hact, ↓reduceIte, ← mul_assoc,
    ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` noise-shift failure for `ckksIterSignErrorGame`: shifting `inErrLaw` by
`shift • 1` moves `x r` to `x r + shift / Δ`, forcing failure probability `1` at the true sign
target whenever the shifted input exceeds `ε_target` from `if 0 < x r₀ then 1 else -1`. -/
theorem succProbability_ckksIterSignErrorGame_noiseShift_eq_one {m k₁ k₂ ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (3 * (k₁ + k₂)) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : ℤ) {E_in δ ε_target : ℝ}
    (hx' : ∀ r, |x r + (shift : ℝ) / P.Δ (ℓ + 3 * (k₁ + k₂))| ≤ 1)
    (hnowrap : P.Δ ℓ + ckksIterSignErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) <
      (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (r₀ : Fin (2 ^ m / 2))
    (hr₀ : δ ≤ |x r₀|) (hr₀' : δ ≤ |x r₀ + (shift : ℝ) / P.Δ (ℓ + 3 * (k₁ + k₂))|)
    (hdev : ε_target + ckksIterSignErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (2 / 3) * (3 / 4) ^ (2 ^ k₂) <
      ‖((if 0 < x r₀ + (shift : ℝ) / P.Δ (ℓ + 3 * (k₁ + k₂)) then 1 else -1 : ℝ) : ℂ) -
        ((if 0 < x r₀ then 1 else -1 : ℝ) : ℂ)‖)
    (hs : k₁ + k₂ ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_in} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0) :
    (ckksIterSignErrorGame
      (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
      P (k₁ + k₂) ℓ secretLaw (inErrLaw.map (· + shift • (1 : Negacyclic ℤ (2 ^ m)))) rlkErrLaw
      x δ ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksIterSignErrorGame
  have hbody (s_key : Negacyclic ℤ (2 ^ m))
      (rlk : (n : ℕ) → KeySwitchKey (2 ^ m) (P.q n) (P.ksLen n))
      (hkeys : k₁ + k₂ ≠ 0 → P.ValidRelinKeys s_key rlk) :
      let _ : NeZero (P.q (ℓ + 3 * (k₁ + k₂))) := ⟨(P.q_pos _).ne'⟩
      (do
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 3 * (k₁ + k₂)))) (2 ^ m))
        let e_in ← inErrLaw.map (· + shift • (1 : Negacyclic ℤ (2 ^ m)))
        pure (decide (∃ r : Fin (2 ^ m / 2), δ ≤ |x r| ∧
          ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
            (ckksIterSign P rlk (k₁ + k₂) ℓ (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂)))
              s_key) a (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in)) r -
            ((if 0 < x r then 1 else -1 : ℝ) : ℂ)‖))).toOuterMeasure {false} ≤ 0 := by
    let _ : NeZero (P.q (ℓ + 3 * (k₁ + k₂))) := ⟨(P.q_pos _).ne'⟩
    simp only [pmf_norm]
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      toOuterMeasure_real_shift_bind_le (lvl := ℓ + 3 * (k₁ + k₂)) hm P inErrLaw shift x hin
        (fun e_in => PMF.pure (decide (∃ r : Fin (2 ^ m / 2), δ ≤ |x r| ∧
          ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
            (ckksIterSign P rlk (k₁ + k₂) ℓ (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂)))
              s_key) a (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in)) r -
            ((if 0 < x r then 1 else -1 : ℝ) : ℂ)‖)))
        fun e_in hE => ?_
    have hdec := decrypt_ckksIterSign_error_le P s_key rlk k₁ k₂ ℓ hkeys
      (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂))) s_key) a
        (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in)
      _ (fun r => x r + (shift : ℝ) / P.Δ (ℓ + 3 * (k₁ + k₂)))
      (phase_encrypt _ _ _ _) hx' hE hnowrap hk₁ r₀ hr₀'
    have hex : ∃ r : Fin (2 ^ m / 2), δ ≤ |x r| ∧
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksIterSign P rlk (k₁ + k₂) ℓ (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂)))
            s_key) a (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in)) r -
          ((if 0 < x r then 1 else -1 : ℝ) : ℂ)‖ :=
      ⟨r₀, hr₀, norm_sub_triangle_of_lt hdec (by rwa [add_assoc] at hdev)⟩
    simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
      decide_eq_false_iff_not, hex, not_true_eq_false, ↓reduceIte, le_rfl]
  by_cases hk0 : k₁ + k₂ = 0
  · simp only [hk0, ↓reduceDIte, pmf_norm, PMF.pure_bind]
    refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s_key => ?_
    have h := hbody s_key
      (fun n => kskEncrypt P.b (castPoly (q := P.q n) s_key)
        ((castPoly (q := P.q n) s_key) ^ 2) 0 0)
      (fun h => absurd hk0 h)
    simpa only [hk0, pmf_norm] using h
  · simp only [hk0, ↓reduceDIte]
    have hidx : 3 * (k₁ + k₂) - 1 + 1 = 3 * (k₁ + k₂) := by omega
    refine (toOuterMeasure_relinWindow_bind_le P secretLaw (fun j => rlkErrLaw (j.cast hidx))
      {false} _ 0 0 (fun _ => 0) (hs hk0) (fun j => hrlk (j.cast hidx))
      fun s_key rlk hkeys => hbody s_key rlk (fun _ => hkeys)).trans_eq (by simp)

/-! ### 2. Homomorphic Comparison (`ckksCompareErrorGame`) -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksCompare`: samples an integer secret
`s_key`, `3 * (k + 1)` active relinearization keys at levels `[ℓ + 1, ℓ + 3 * (k + 1)]`, and two
independent input encryptions `(ct_a, ct_b)` with independent uniform masks and error laws
`(inErrLawA, inErrLawB)`; evaluates `ckksCompare P rlk k ℓ ct_a ct_b`, decrypts at level `ℓ`, and
returns `true` iff some slot with `δ ≤ |a r - b r|` exceeds `ε_target` from
`if b r < a r then 1 else 0`. -/
@[expose] noncomputable def ckksCompareErrorGame {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (k ℓ : ℕ) (secretLaw inErrLawA inErrLawB : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (3 * (k + 1)) → PMF (Negacyclic ℤ (2 ^ m)))
    (a b : Fin (2 ^ m / 2) → ℝ) (δ ε_target : ℝ) : Game :=
  let _ : NeZero (P.q (ℓ + 3 * (k + 1))) := ⟨(P.q_pos _).ne'⟩
  do
    let s_key ← secretLaw
    let rlk ← ckksWindowRelinKeyLaw P ℓ (3 * k + 2) s_key rlkErrLaw
    let ma ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 3 * (k + 1)))) (2 ^ m))
    let ea ← inErrLawA
    let mb ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 3 * (k + 1)))) (2 ^ m))
    let eb ← inErrLawB
    let ct_a := encrypt (castPoly (q := P.q (ℓ + 3 * (k + 1))) s_key) ma
      (encode hm (P.Δ (ℓ + 3 * (k + 1))) (fun r => (a r : ℂ))) ea
    let ct_b := encrypt (castPoly (q := P.q (ℓ + 3 * (k + 1))) s_key) mb
      (encode hm (P.Δ (ℓ + 3 * (k + 1))) (fun r => (b r : ℂ))) eb
    let ct_out := ckksCompare P rlk k ℓ ct_a ct_b
    pure (decide (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r| ∧
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out r - ((if b r < a r then 1 else 0 : ℝ) : ℂ)‖))

private theorem toOuterMeasure_twoIn_le {m : ℕ} (P : LeveledParams m) (ℓ numLevels : ℕ)
    (secretLaw inErrLawA inErrLawB : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (numLevels + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (badA badB : Set (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) →
      Negacyclic (ZMod (P.q (ℓ + (numLevels + 1)))) (2 ^ m) → Negacyclic ℤ (2 ^ m) →
      Negacyclic (ZMod (P.q (ℓ + (numLevels + 1)))) (2 ^ m) → Negacyclic ℤ (2 ^ m) → PMF Bool)
    (δ_s δ_a δ_b : ℝ≥0) (δ_rlk : Fin (numLevels + 1) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (ha : inErrLawA.toOuterMeasure badA ≤ δ_a)
    (hb : inErrLawB.toOuterMeasure badB ≤ δ_b)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk j)
    (hgood : ∀ s_key rlk ma ea mb eb,
      P.ValidRelinKeys s_key rlk → ea ∉ badA → eb ∉ badB →
      (cont s_key rlk ma ea mb eb).toOuterMeasure ev ≤ 0) :
    let _ : NeZero (P.q (ℓ + (numLevels + 1))) := ⟨(P.q_pos _).ne'⟩
    (do
      let s_key ← secretLaw
      let rlk ← ckksWindowRelinKeyLaw P ℓ numLevels s_key rlkErrLaw
      let ma ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + (numLevels + 1)))) (2 ^ m))
      let ea ← inErrLawA
      let mb ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + (numLevels + 1)))) (2 ^ m))
      let eb ← inErrLawB
      cont s_key rlk ma ea mb eb).toOuterMeasure ev ≤
      ((δ_s + δ_a + δ_b +
        ∑ j : Fin (numLevels + 1), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j : ℝ≥0) :
        ℝ≥0∞) := by
  let _ : NeZero (P.q (ℓ + (numLevels + 1))) := ⟨(P.q_pos _).ne'⟩
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw ev
    (fun s_key rlk => do
      let ma ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + (numLevels + 1)))) (2 ^ m))
      let ea ← inErrLawA
      let mb ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + (numLevels + 1)))) (2 ^ m))
      let eb ← inErrLawB
      cont s_key rlk ma ea mb eb)
    δ_s (δ_a + δ_b) δ_rlk hs hrlk fun s_key rlk hkeys => by
      simp only [pmf_norm]
      refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ma =>
        (Probability.PMF.toOuterMeasure_bind_le_add inErrLawA _ badA ev (δ_b : ℝ≥0∞)
          fun ea _ hea =>
            Probability.PMF.toOuterMeasure_bind_le _ _ _ fun mb =>
              (Probability.PMF.toOuterMeasure_bind_le_add inErrLawB _ badB ev 0
                fun eb _ heb => hgood s_key rlk ma ea mb eb hkeys hea heb).trans
                (by simpa only [add_zero] using hb)).trans
          (by simpa only [ENNReal.coe_add] using add_le_add ha le_rfl)).trans_eq (by
    push_cast
    ring)

/-- Four-source tail union bound for `ckksCompareErrorGame` (`k₁ + k₂` sign steps followed by one
`compStepCoeffs` step): guards all active-slot premises on `∃ r, δ ≤ |a r - b r|` (returning `0`
when no slot is active). -/
theorem succProbability_ckksCompareErrorGame_le {m k₁ k₂ ℓ : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (secretLaw inErrLawA inErrLawB : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (3 * (k₁ + k₂ + 1)) → PMF (Negacyclic ℤ (2 ^ m)))
    (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b δ ε_target : ℝ}
    (hab : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) → ∀ r, |a r - b r| ≤ 1)
    (hnowrap : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      P.Δ ℓ + ckksCompareErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + E_a + (((2 ^ m : ℕ) : ℝ) / 2 + E_b)) < (P.q ℓ : ℝ) / 2)
    (hk₁ : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      ckksCompareErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + E_a + (((2 ^ m : ℕ) : ℝ) / 2 + E_b)) / P.Δ ℓ +
        (1 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)) ≤ ε_target)
    (δ_s δ_a δ_b : ℝ≥0) (δ_rlk : Fin (3 * (k₁ + k₂ + 1)) → ℝ≥0)
    (hs : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (ha : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) → inErrLawA.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_a} ≤ δ_a)
    (hb : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) → inErrLawB.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_b} ≤ δ_b)
    (hrlk : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk j) :
    (ckksCompareErrorGame hm P (k₁ + k₂) ℓ secretLaw inErrLawA inErrLawB rlkErrLaw a b δ
      ε_target).succProbability ≤
      if ∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r| then
        δ_s + δ_a + δ_b +
          ∑ j : Fin (3 * (k₁ + k₂ + 1)), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j
      else 0 := by
  classical
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold ckksCompareErrorGame
  by_cases hact : ∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|
  · simp only [hact, ↓reduceIte]
    refine toOuterMeasure_twoIn_le P ℓ (3 * (k₁ + k₂) + 2) secretLaw inErrLawA inErrLawB rlkErrLaw
      _ _ {true} _ δ_s δ_a δ_b δ_rlk (hs hact) (ha hact) (hb hact) (hrlk hact)
      fun s_key rlk ma ea mb eb hkeys hea heb => ?_
    have hEa := embedInt_encode_add_real_le (lvl := ℓ + 3 * (k₁ + k₂ + 1)) hm P a ea
      (not_not.mp hea)
    have hEb := embedInt_encode_add_real_le (lvl := ℓ + 3 * (k₁ + k₂ + 1)) hm P b eb
      (not_not.mp heb)
    have hno : ¬ ∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r| ∧
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksCompare P rlk (k₁ + k₂) ℓ
            (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) ma
              (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (a r : ℂ))) ea)
            (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) mb
              (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (b r : ℂ))) eb)) r -
          ((if b r < a r then 1 else 0 : ℝ) : ℂ)‖ := by
      rintro ⟨r, hxr, hr⟩
      let ct_a := encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) ma
        (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (a r : ℂ))) ea
      let ct_b := encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) mb
        (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (b r : ℂ))) eb
      have hdec := decrypt_ckksCompare_error_le P s_key rlk k₁ k₂ ℓ hkeys ct_a ct_b
        (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (a r : ℂ)) + ea)
        (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (b r : ℂ)) + eb) a b
        (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) (hab hact) hEa hEb (hnowrap hact)
        (hk₁ hact) r hxr
      linarith [hbudget hact]
    simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      hno, ↓reduceIte, le_rfl]
  · simp only [hact, ↓reduceIte, ENNReal.coe_zero]
    let _ : NeZero (P.q (ℓ + 3 * (k₁ + k₂ + 1))) := ⟨(P.q_pos _).ne'⟩
    refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s_key =>
      Probability.PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ma =>
      Probability.PMF.toOuterMeasure_bind_le inErrLawA _ _ fun ea =>
      Probability.PMF.toOuterMeasure_bind_le _ _ _ fun mb =>
      Probability.PMF.toOuterMeasure_bind_le inErrLawB _ _ fun eb => ?_
    have hno : ¬ ∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r| ∧
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksCompare P rlk (k₁ + k₂) ℓ
            (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) ma
              (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (a r : ℂ))) ea)
            (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) mb
              (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (b r : ℂ))) eb)) r -
          ((if b r < a r then 1 else 0 : ℝ) : ℂ)‖ := fun ⟨r, hxr, _⟩ => hact ⟨r, hxr⟩
    simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      hno, ↓reduceIte, le_rfl]

/-- Independent sub-Gaussian specialization of `succProbability_ckksCompareErrorGame_le` across
four distinct finite coordinate carriers, guarding active-slot premises on
`∃ r, δ ≤ |a r - b r|`. -/
theorem succProbability_ckksCompareErrorGame_le_of_subgaussian {m k₁ k₂ ℓ : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) {Ω_s Ω_a Ω_b Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_a B_b : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_a : Ω_a → ℤ) (μ_a : Fin (2 ^ m) → PMF Ω_a) (σ_a : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : Fin (2 ^ m) → PMF Ω_b) (σ_b : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (3 * (k₁ + k₂ + 1)) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (a b : Fin (2 ^ m / 2) → ℝ) {δ ε_target : ℝ}
    (hsub_s : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_a : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      ∀ i, HasSubgaussianMGF (fun y => (val_a y : ℝ)) (σ_a ^ 2) (μ_a i).toMeasure)
    (hsub_b : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      ∀ i, HasSubgaussianMGF (fun y => (val_b y : ℝ)) (σ_b ^ 2) (μ_b i).toMeasure)
    (hsub_rlk : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      ∀ j i, HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk j i).toMeasure)
    (hab : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) → ∀ r, |a r - b r| ≤ 1)
    (hnowrap : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      P.Δ ℓ + ckksCompareErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_a : ℝ) +
          (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_b : ℝ))) < (P.q ℓ : ℝ) / 2)
    (hk₁ : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r|) →
      ckksCompareErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_a : ℝ) +
          (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_b : ℝ))) / P.Δ ℓ +
        (1 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)) ≤ ε_target) :
    (ckksCompareErrorGame hm P (k₁ + k₂) ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun i => val_a (ω i))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun i => val_b (ω i))
      (fun j => (Probability.PMF.pi (μ_rlk j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      a b δ ε_target).succProbability ≤
      if ∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r| then
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))) +
        ((∑ j : Fin (3 * (k₁ + k₂ + 1)), P.ksLen (ℓ + 1 + j.val)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))
      else 0 := by
  classical
  refine (succProbability_ckksCompareErrorGame_le hm P _ _ _ _ a b hab hnowrap hk₁ hbudget _ _ _ _
    (fun hact => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s hact))
    (fun hact => toOuterMeasure_embed_poly_le μ_a val_a σ_a (hsub_a hact))
    (fun hact => toOuterMeasure_embed_poly_le μ_b val_b σ_b (hsub_b hact))
    (fun hact j => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk j) σ_rlk P.kskBound
      (hsub_rlk hact j))).trans_eq ?_
  by_cases hact : ∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r| <;> simp only [hact, ↓reduceIte,
    ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` noise-shift failure for `ckksCompareErrorGame`: shifting `inErrLawA` by
`shift • 1` moves `a r` to `a r + shift / Δ`, forcing failure probability `1` at the true
comparison bit whenever the shifted comparison bit deviates past `ε_target`. -/
theorem succProbability_ckksCompareErrorGame_noiseShift_eq_one {m k₁ k₂ ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLawA inErrLawB : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (3 * (k₁ + k₂ + 1)) → PMF (Negacyclic ℤ (2 ^ m)))
    (a b : Fin (2 ^ m / 2) → ℝ) (shift : ℤ) {E_a E_b δ ε_target : ℝ}
    (hab' : ∀ r, |(a r + (shift : ℝ) / P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) - b r| ≤ 1)
    (hnowrap : P.Δ ℓ + ckksCompareErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + E_a + (((2 ^ m : ℕ) : ℝ) / 2 + E_b)) < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (r₀ : Fin (2 ^ m / 2))
    (hr₀ : δ ≤ |a r₀ - b r₀|)
    (hr₀' : δ ≤ |(a r₀ + (shift : ℝ) / P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) - b r₀|)
    (hdev : ε_target + ckksCompareErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + E_a + (((2 ^ m : ℕ) : ℝ) / 2 + E_b)) / P.Δ ℓ +
        (1 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)) <
      ‖((if b r₀ < a r₀ + (shift : ℝ) / P.Δ (ℓ + 3 * (k₁ + k₂ + 1)) then 1 else 0 : ℝ) : ℂ) -
        ((if b r₀ < a r₀ then 1 else 0 : ℝ) : ℂ)‖)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (ha : inErrLawA.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_a} ≤ 0)
    (hb : inErrLawB.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_b} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0) :
    (ckksCompareErrorGame
      (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
      P (k₁ + k₂) ℓ secretLaw (inErrLawA.map (· + shift • (1 : Negacyclic ℤ (2 ^ m))))
      inErrLawB rlkErrLaw a b δ ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksCompareErrorGame
  let _ : NeZero (P.q (ℓ + 3 * (k₁ + k₂ + 1))) := ⟨(P.q_pos _).ne'⟩
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
    hs hrlk fun s_key rlk hkeys => by
      simp only [pmf_norm]
      refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ma =>
        toOuterMeasure_real_shift_bind_le (lvl := ℓ + 3 * (k₁ + k₂ + 1)) hm P inErrLawA shift a ha
          (fun ea =>
            (PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 3 * (k₁ + k₂ + 1)))) (2 ^ m))).bind
              fun mb => inErrLawB.bind fun eb =>
                PMF.pure (decide (∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r| ∧
                  ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
                    (castPoly (q := P.q ℓ) s_key)
                    (ckksCompare P rlk (k₁ + k₂) ℓ
                      (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) ma
                        (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (a r : ℂ))) ea)
                      (encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) mb
                        (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (b r : ℂ))) eb)) r -
                    ((if b r < a r then 1 else 0 : ℝ) : ℂ)‖)))
          fun ea hEa =>
          Probability.PMF.toOuterMeasure_bind_le _ _ _ fun mb =>
            (Probability.PMF.toOuterMeasure_bind_le_add inErrLawB _
              {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_b}
              {false} 0 fun eb _ heb => by
                let ct_a := encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) ma
                  (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (a r : ℂ))) ea
                let ct_b := encrypt (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) mb
                  (encode hm (P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) (fun r => (b r : ℂ))) eb
                have hEb :=
                  embedInt_encode_add_real_le (lvl := ℓ + 3 * (k₁ + k₂ + 1)) hm P b eb
                    (not_not.mp heb)
                have hdec := decrypt_ckksCompare_error_le P s_key rlk k₁ k₂ ℓ hkeys ct_a ct_b
                  _ _ (fun r => a r + (shift : ℝ) / P.Δ (ℓ + 3 * (k₁ + k₂ + 1))) b
                  (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) hab' hEa hEb hnowrap hk₁ r₀ hr₀'
                have hex : ∃ r : Fin (2 ^ m / 2), δ ≤ |a r - b r| ∧
                    ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
                      (castPoly (q := P.q ℓ) s_key) (ckksCompare P rlk (k₁ + k₂) ℓ ct_a ct_b) r -
                      ((if b r < a r then 1 else 0 : ℝ) : ℂ)‖ :=
                  ⟨r₀, hr₀, norm_sub_triangle_of_lt hdec (by rwa [add_assoc] at hdev)⟩
                dsimp only [ct_a, ct_b] at hex
                simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
                  decide_eq_false_iff_not, hex, not_true_eq_false, ↓reduceIte, le_rfl]).trans
              (by simpa only [add_zero] using hb)).trans_eq (by simp)

/-! ### 3. Homomorphic ReLU (`ckksReluErrorGame`) -/

open Classical in
/-- Probabilistic gap-free approximate decoding-error game for `ckksRelu`: samples an integer
secret `s_key`, `1 + 3 * (k + 1)` active relinearization keys at levels
`[ℓ + 1, ℓ + 1 + 3 * (k + 1)]`, a uniform input mask `a` modulo `P.q (ℓ + 1 + 3 * (k + 1))`, and
an integer input error `e_in`; encrypts `x`, evaluates `ckksRelu P rlk k ℓ`, decrypts at level
`ℓ`, and returns `true` iff some slot exceeds `ε_target` from `max (x r) 0`. -/
@[expose] noncomputable def ckksReluErrorGame {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (k ℓ : ℕ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (1 + 3 * (k + 1)) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (ε_target : ℝ) : Game :=
  let _ : NeZero (P.q (ℓ + 1 + 3 * (k + 1))) := ⟨(P.q_pos _).ne'⟩
  do
    let s_key ← secretLaw
    let rlk ← ckksWindowRelinKeyLaw P ℓ (3 * (k + 1)) s_key
      fun j => rlkErrLaw (j.cast (by omega))
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k + 1)))) (2 ^ m))
    let e_in ← inErrLaw
    let ct_x := encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) s_key) a
      (encode hm (P.Δ (ℓ + 1 + 3 * (k + 1))) (fun r => (x r : ℂ))) e_in
    let ct_out := ckksRelu P rlk k ℓ ct_x
    pure (decide (∃ r : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out r - ((max (x r) 0 : ℝ) : ℂ)‖))

/-- Gap-free three-source tail union bound for `ckksReluErrorGame` across all of `[-1, 1]`. -/
theorem succProbability_ckksReluErrorGame_le {m k₁ k₂ ℓ : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (1 + 3 * (k₁ + k₂ + 1)) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in δ ε_target : ℝ}
    (hx : ∀ r, |x r| ≤ 1)
    (hnowrap : P.Δ ℓ + ckksReluErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : ckksReluErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
      (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))) ≤ ε_target)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (1 + 3 * (k₁ + k₂ + 1)) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_in} ≤ δ_in)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk j) :
    (ckksReluErrorGame hm P (k₁ + k₂) ℓ secretLaw inErrLaw rlkErrLaw x ε_target).succProbability ≤
      δ_s + δ_in +
        ∑ j : Fin (1 + 3 * (k₁ + k₂ + 1)), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold ckksReluErrorGame
  have hidx : 3 * (k₁ + k₂ + 1) + 1 = 1 + 3 * (k₁ + k₂ + 1) := by omega
  have hsum : ∑ j : Fin (3 * (k₁ + k₂ + 1) + 1),
        (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk (j.cast hidx) =
      ∑ j : Fin (1 + 3 * (k₁ + k₂ + 1)), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j :=
    Finset.sum_equiv (finCongr hidx) (by simp) (by simp)
  refine (toOuterMeasure_singleIn_le P ℓ (3 * (k₁ + k₂ + 1)) (ℓ + 1 + 3 * (k₁ + k₂ + 1))
    secretLaw inErrLaw (fun j => rlkErrLaw (j.cast hidx)) _ {true} _ δ_s δ_in
    (fun j => δ_rlk (j.cast hidx)) hs hin (fun j => hrlk (j.cast hidx))
    fun s_key rlk a e_in hkeys he_ok => ?_).trans_eq (by rw [hsum])
  have hE := embedInt_encode_add_real_le (lvl := ℓ + 1 + 3 * (k₁ + k₂ + 1)) hm P x e_in
    (not_not.mp he_ok)
  have hno : ¬ ∃ r : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksRelu P rlk (k₁ + k₂) ℓ
          (encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) s_key) a
            (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) (fun r => (x r : ℂ))) e_in))
        r - ((max (x r) 0 : ℝ) : ℂ)‖ := by
    rintro ⟨r, hr⟩
    have hdec := decrypt_ckksRelu_error_le P s_key rlk k₁ k₂ ℓ hkeys
      (encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) s_key) a
        (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) (fun r => (x r : ℂ))) e_in)
      (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) (fun r => (x r : ℂ)) + e_in)
      x (phase_encrypt _ _ _ _) hx hE hnowrap hk₁ r
    linarith
  simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
    hno, ↓reduceIte, le_rfl]

/-- Independent sub-Gaussian specialization of `succProbability_ckksReluErrorGame_le` across
distinct finite coordinate carriers. -/
theorem succProbability_ckksReluErrorGame_le_of_subgaussian {m k₁ k₂ ℓ : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_in : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (1 + 3 * (k₁ + k₂ + 1)) → Fin (2 ^ m) → PMF Ω_rlk)
    (σ_rlk : ℝ≥0)
    (hsub_s : ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : ∀ j i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk j i).toMeasure)
    (x : Fin (2 ^ m / 2) → ℝ) {δ ε_target : ℝ}
    (hx : ∀ r, |x r| ≤ 1)
    (hnowrap : P.Δ ℓ + ckksReluErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : ckksReluErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
      (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))) ≤ ε_target) :
    (ckksReluErrorGame hm P (k₁ + k₂) ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun j => (Probability.PMF.pi (μ_rlk j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_target).succProbability ≤
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
      ((∑ j : Fin (1 + 3 * (k₁ + k₂ + 1)), P.ksLen (ℓ + 1 + j.val)) * 2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksReluErrorGame_le hm P _ _ _ x hx hnowrap hk₁ hbudget _ _ _
    (toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound hsub_s)
    (toOuterMeasure_embed_poly_le μ_in val_in σ_in hsub_in)
    (fun j => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk j) σ_rlk P.kskBound
      (hsub_rlk j))).trans_eq ?_
  simp only [← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` noise-shift failure for `ckksReluErrorGame`: shifting `inErrLaw` by `shift • 1`
moves `x r` to `x r + shift / Δ`, forcing failure probability `1` at the true `max (x r₀) 0` target
whenever the shifted ReLU value deviates past `ε_target`. -/
theorem succProbability_ckksReluErrorGame_noiseShift_eq_one {m k₁ k₂ ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (1 + 3 * (k₁ + k₂ + 1)) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : ℤ) {E_in δ ε_target : ℝ}
    (hx' : ∀ r, |x r + (shift : ℝ) / P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))| ≤ 1)
    (hnowrap : P.Δ ℓ + ckksReluErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (r₀ : Fin (2 ^ m / 2))
    (hdev : ε_target + ckksReluErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))) <
      ‖((max (x r₀ + (shift : ℝ) / P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) 0 : ℝ) : ℂ) -
        ((max (x r₀) 0 : ℝ) : ℂ)‖)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure
      {e | ¬ ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e r‖ ≤ E_in} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0) :
    (ckksReluErrorGame
      (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
      P (k₁ + k₂) ℓ secretLaw (inErrLaw.map (· + shift • (1 : Negacyclic ℤ (2 ^ m)))) rlkErrLaw
      x ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksReluErrorGame
  have hidx : 3 * (k₁ + k₂ + 1) + 1 = 1 + 3 * (k₁ + k₂ + 1) := by omega
  let _ : NeZero (P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) := ⟨(P.q_pos _).ne'⟩
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw (fun j => rlkErrLaw (j.cast hidx))
    {false} _ 0 0 (fun _ => 0) hs (fun j => hrlk (j.cast hidx)) fun s_key rlk hkeys => by
      simp only [pmf_norm]
      exact Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        toOuterMeasure_real_shift_bind_le (lvl := ℓ + 1 + 3 * (k₁ + k₂ + 1)) hm P inErrLaw shift x
          hin (fun e_in => PMF.pure (decide (∃ r : Fin (2 ^ m / 2),
            ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
              (ckksRelu P rlk (k₁ + k₂) ℓ
                (encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) s_key) a
                  (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) (fun r => (x r : ℂ))) e_in)) r -
              ((max (x r) 0 : ℝ) : ℂ)‖)))
          fun e_in hE => by
            let ct_x := encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) s_key) a
              (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) (fun r => (x r : ℂ))) e_in
            have hdec := decrypt_ckksRelu_error_le P s_key rlk k₁ k₂ ℓ hkeys ct_x
              _ (fun r => x r + (shift : ℝ) / P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1)))
              (phase_encrypt _ _ _ _) hx' hE hnowrap hk₁ r₀
            have hex : ∃ r : Fin (2 ^ m / 2),
                ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
                  (castPoly (q := P.q ℓ) s_key) (ckksRelu P rlk (k₁ + k₂) ℓ ct_x) r -
                  ((max (x r) 0 : ℝ) : ℂ)‖ :=
              ⟨r₀, norm_sub_triangle_of_lt hdec (by rwa [add_assoc] at hdev)⟩
            dsimp only [ct_x] at hex
            simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
              decide_eq_false_iff_not, hex, not_true_eq_false, ↓reduceIte, le_rfl]).trans_eq
    (by simp)

/-! ### 4. Closed Non-Degenerate Concrete Witnesses -/

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witCoin (ω i)

private noncomputable def witParams : LeveledParams 2 where
  q k := 2 ^ (34 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    push_cast
    rw [show 34 + 30 * (k + 1) = 34 + 30 * k + 30 by ring, pow_add]
    field_simp
    ring
  b := 16
  ksLen k := 3 + 2 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by
    show 34 + 30 * k ≤ (3 + 2 * k) * 16
    omega)
  kskBound := 6
  secretBound := 6
  freshBound := 6

private theorem witCoin_supp_le :
    witCoinLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (6 : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => ?_).le
  rw [witCoinLaw, PMF.support_map] at he
  obtain ⟨ω, -, rfl⟩ := he
  refine not_not.mpr fun i => ?_
  cases h : ω i <;> simp [h, witCoin]

private theorem witCoin_embed_supp_le :
    witCoinLaw.toOuterMeasure {e | ¬ ∀ r : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) e r‖ ≤ ((2 ^ 2 : ℕ) : ℝ) * (6 : ℝ)} ≤ 0 := by
  refine (MeasureTheory.OuterMeasure.mono _ ?_).trans witCoin_supp_le
  intro e he hall
  exact he fun r => norm_embedInt_le (pow_ne_zero 2 two_ne_zero) e
    (fun i => by exact_mod_cast hall i) r

private theorem wit_exp_neg24_le :
    Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 1000 := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  calc Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
      ≤ Real.exp ((10 : ℕ) * (-1 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
    _ = (Real.exp (-1)) ^ 10 := by rw [Real.exp_natCast_mul]
    _ ≤ (1 / 2 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le h1 10
    _ ≤ 1 / 1000 := by norm_num

private theorem wit_nowrap {E : ℝ} (hE : E < 2 ^ 24) :
    witParams.Δ 0 + E < (witParams.q 0 : ℝ) / 2 := by
  simp only [witParams, Nat.cast_pow, Nat.cast_ofNat]
  linarith

private theorem wit_div_lt {E : ℝ} (hE : E < 2 ^ 24) : E / witParams.Δ 0 < 1 / 64 := by
  rw [div_lt_iff₀ (witParams.Δ_pos 0)]
  simp only [witParams]
  linarith

private noncomputable def witSlots (u w : ℝ) : Fin (2 ^ 2 / 2) → ℝ :=
  fun j => if j.val = 0 then u else w

-- Witness 1 (Iterative Sign): `< 1` sub-Gaussian bound (`k₁ = 0, k₂ = 2, δ = 3/4`) AND exact `= 1`
-- noise-shift failure at the true sign target (`shift = -(3 * 2^29)`, moving `3/4` to `-3/4`).
private example :
    (ckksIterSignErrorGame (by decide) witParams 2 0 witCoinLaw witCoinLaw (fun _ => witCoinLaw)
      (witSlots (3 / 4) (5 / 8)) (3 / 4) (1 / 4)).succProbability < 1 ∧
      (ckksIterSignErrorGame (by decide) witParams 2 0 witCoinLaw
        (witCoinLaw.map (· + (-(3 * (2 ^ 29 : ℤ))) • 1)) (fun _ => witCoinLaw)
        (witSlots (3 / 4) (5 / 8)) (3 / 4) (1 / 4)).succProbability = 1 := by
  have herr : ckksIterSignErr witParams 2 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + (2 ^ 2 : ℕ) * (6 : ℝ)) <
      2 ^ 24 := by
    simp only [ckksIterSignErr, ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr,
      giantHeadErr, dropErr, mulRescaleErr, rescaleNoise, chebQuot, chebRem, witParams,
      signStepCoeffs, Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
    norm_num
  have hx : ∀ r, |witSlots (3 / 4) (5 / 8) r| ≤ 1 := fun r => by
    fin_cases r <;> simp [witSlots] <;> norm_num
  have hx' : ∀ r, |witSlots (3 / 4) (5 / 8) r +
      ((-(3 * (2 ^ 29 : ℤ)) : ℤ) : ℝ) / witParams.Δ (0 + 3 * (0 + 2))| ≤ 1 := fun r => by
    fin_cases r <;> simp [witSlots, witParams] <;> norm_num
  have hlt := succProbability_ckksIterSignErrorGame_le_of_subgaussian (m := 2) (k₁ := 0) (k₂ := 2)
    (ℓ := 0) (by decide) witParams 6 witCoin _ 1 witCoin _ 1 witCoin _ 1 (witSlots (3 / 4) (5 / 8))
    (δ := 3 / 4) (ε_target := 1 / 4)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => hx) (fun _ => wit_nowrap herr)
    (fun _ => by norm_num) (fun _ => by linarith [wit_div_lt herr])
  refine ⟨hlt.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_ckksIterSignErrorGame_noiseShift_eq_one (k₁ := 0) (k₂ := 2) (ℓ := 0)
      witParams witCoinLaw witCoinLaw (fun _ => witCoinLaw) (witSlots (3 / 4) (5 / 8))
      (-(3 * (2 ^ 29 : ℤ))) (E_in := (2 ^ 2 : ℕ) * (6 : ℝ)) (δ := 3 / 4) (ε_target := 1 / 4)
      hx' (wit_nowrap herr) (by norm_num) ⟨0, by decide⟩ (by norm_num [witSlots])
      (by norm_num [witSlots, witParams]) ?_ (fun _ => witCoin_supp_le) witCoin_embed_supp_le
      (fun _ => witCoin_supp_le)⟩
  · have hact : ∃ r : Fin (2 ^ 2 / 2), (3 / 4 : ℝ) ≤ |witSlots (3 / 4) (5 / 8) r| :=
      ⟨⟨0, by decide⟩, by norm_num [witSlots]⟩
    simp only [hact, show (0 + 2 : ℕ) ≠ 0 by decide, ↓reduceIte, witParams,
      Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one]
    rw [Real.coe_toNNReal _ (by positivity)]
    have he := wit_exp_neg24_le
    norm_num at he ⊢
    linarith
  · have hdiv := wit_div_lt herr
    have hneq : ‖((if 0 < witSlots (3 / 4) (5 / 8) ⟨0, by decide⟩ +
        ((-(3 * (2 ^ 29 : ℤ)) : ℤ) : ℝ) / witParams.Δ (0 + 3 * (0 + 2)) then 1 else -1 : ℝ) : ℂ) -
      ((if 0 < witSlots (3 / 4) (5 / 8) ⟨0, by decide⟩ then 1 else -1 : ℝ) : ℂ)‖ = 2 := by
      norm_num [witSlots, witParams]
    rw [hneq]
    norm_num
    linarith

-- Witness 2 (Comparison): `< 1` sub-Gaussian bound (`k₁ = 0, k₂ = 1, δ = 1/2`) AND exact `= 1`
-- noise-shift failure at the true comparison bit (`shift = -2^30`, flipping `a₀ - b₀ = 1/2` to
-- `-1/2`).
private example :
    (ckksCompareErrorGame (by decide) witParams 1 0 witCoinLaw witCoinLaw witCoinLaw
      (fun _ => witCoinLaw) (witSlots (3 / 4) (5 / 8)) (witSlots (1 / 4) (1 / 8))
      (1 / 2) (1 / 8)).succProbability < 1 ∧
      (ckksCompareErrorGame (by decide) witParams 1 0 witCoinLaw
        (witCoinLaw.map (· + (-(2 ^ 30 : ℤ)) • 1)) witCoinLaw (fun _ => witCoinLaw)
        (witSlots (3 / 4) (5 / 8)) (witSlots (1 / 4) (1 / 8))
        (1 / 2) (1 / 8)).succProbability = 1 := by
  have herr : ckksCompareErr witParams 1 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + (2 ^ 2 : ℕ) * (6 : ℝ) +
        (((2 ^ 2 : ℕ) : ℝ) / 2 + (2 ^ 2 : ℕ) * (6 : ℝ))) < 2 ^ 24 := by
    simp only [ckksCompareErr, ckksIterSignErr, ckksChebBSGSErr, bsgsRecErr, linCombErr,
      babyTableErr, giantHeadErr, dropErr, mulRescaleErr, rescaleNoise, chebQuot, chebRem,
      witParams, signStepCoeffs, compStepCoeffs, Finset.sum_fin_eq_sum_range, Nat.reduceAdd,
      Nat.reduceMul, Nat.reducePow, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
    norm_num
  have hab : ∀ r, |witSlots (3 / 4) (5 / 8) r - witSlots (1 / 4) (1 / 8) r| ≤ 1 := fun r => by
    fin_cases r <;> simp [witSlots] <;> norm_num
  have hab' : ∀ r, |(witSlots (3 / 4) (5 / 8) r +
      ((-(2 ^ 30 : ℤ) : ℤ) : ℝ) / witParams.Δ (0 + 3 * (0 + 1 + 1))) -
      witSlots (1 / 4) (1 / 8) r| ≤ 1 := fun r => by
    fin_cases r <;> simp [witSlots, witParams] <;> norm_num
  have hlt := succProbability_ckksCompareErrorGame_le_of_subgaussian (m := 2) (k₁ := 0) (k₂ := 1)
    (ℓ := 0) (by decide) witParams 6 6 witCoin _ 1 witCoin _ 1 witCoin _ 1 witCoin _ 1
    (witSlots (3 / 4) (5 / 8)) (witSlots (1 / 4) (1 / 8)) (δ := 1 / 2) (ε_target := 1 / 8)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => hab) (fun _ => wit_nowrap herr) (fun _ => by norm_num)
    (fun _ => by linarith [wit_div_lt herr])
  refine ⟨hlt.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_ckksCompareErrorGame_noiseShift_eq_one (k₁ := 0) (k₂ := 1) (ℓ := 0)
      witParams witCoinLaw witCoinLaw witCoinLaw (fun _ => witCoinLaw)
      (witSlots (3 / 4) (5 / 8)) (witSlots (1 / 4) (1 / 8)) (-(2 ^ 30 : ℤ))
      (E_a := (2 ^ 2 : ℕ) * (6 : ℝ)) (E_b := (2 ^ 2 : ℕ) * (6 : ℝ)) (δ := 1 / 2) (ε_target := 1 / 8)
      hab' (wit_nowrap herr) (by norm_num) ⟨0, by decide⟩ (by norm_num [witSlots])
      (by norm_num [witSlots, witParams]) ?_ witCoin_supp_le witCoin_embed_supp_le
      witCoin_embed_supp_le (fun _ => witCoin_supp_le)⟩
  · have hact : ∃ r : Fin (2 ^ 2 / 2),
        (1 / 2 : ℝ) ≤ |witSlots (3 / 4) (5 / 8) r - witSlots (1 / 4) (1 / 8) r| :=
      ⟨⟨0, by decide⟩, by norm_num [witSlots]⟩
    simp only [hact, ↓reduceIte, witParams, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ,
      Finset.sum_range_zero, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one]
    rw [Real.coe_toNNReal _ (by positivity)]
    have he := wit_exp_neg24_le
    norm_num at he ⊢
    linarith
  · have hdiv := wit_div_lt herr
    have hneq : ‖((if witSlots (1 / 4) (1 / 8) ⟨0, by decide⟩ <
        witSlots (3 / 4) (5 / 8) ⟨0, by decide⟩ +
          ((-(2 ^ 30 : ℤ) : ℤ) : ℝ) / witParams.Δ (0 + 3 * (0 + 1 + 1)) then 1 else 0 : ℝ) : ℂ) -
      ((if witSlots (1 / 4) (1 / 8) ⟨0, by decide⟩ <
        witSlots (3 / 4) (5 / 8) ⟨0, by decide⟩ then 1 else 0 : ℝ) : ℂ)‖ = 1 := by
      norm_num [witSlots, witParams]
    rw [show ((-2 ^ 30 : ℤ) : ℝ) = ((-(2 ^ 30 : ℤ) : ℤ) : ℝ) by norm_num]
    rw [hneq]
    norm_num
    linarith

-- Witness 3 (ReLU): `< 1` gap-free sub-Gaussian bound (`k₁ = 1, k₂ = 0, δ = 4/11`) AND exact `= 1`
-- noise-shift failure at the true `max x 0` target (`shift = -2^30`, moving `3/4` to `-1/4`).
private example :
    (ckksReluErrorGame (by decide) witParams 1 0 witCoinLaw witCoinLaw (fun _ => witCoinLaw)
      (witSlots (1 / 4) (3 / 4)) (1 / 4)).succProbability < 1 ∧
      (ckksReluErrorGame (by decide) witParams 1 0 witCoinLaw
        (witCoinLaw.map (· + (-(2 ^ 30 : ℤ)) • 1)) (fun _ => witCoinLaw)
        (witSlots (1 / 4) (3 / 4)) (1 / 4)).succProbability = 1 := by
  have herr : ckksReluErr witParams 1 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + (2 ^ 2 : ℕ) * (6 : ℝ)) <
      2 ^ 24 := by
    simp only [ckksReluErr, dropLevelsErr, ckksCompareErr, ckksIterSignErr, ckksChebBSGSErr,
      bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr, mulRescaleErr, rescaleNoise,
      chebQuot, chebRem, witParams, signStepCoeffs, compStepCoeffs, Finset.sum_fin_eq_sum_range,
      Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.cast_ofNat]
    norm_num
  have hx : ∀ r, |witSlots (1 / 4) (3 / 4) r| ≤ 1 := fun r => by
    fin_cases r <;> simp [witSlots] <;> norm_num
  have hx' : ∀ r, |witSlots (1 / 4) (3 / 4) r +
      ((-(2 ^ 30 : ℤ) : ℤ) : ℝ) / witParams.Δ (0 + 1 + 3 * (1 + 0 + 1))| ≤ 1 := fun r => by
    fin_cases r <;> simp [witSlots, witParams] <;> norm_num
  have hlt := succProbability_ckksReluErrorGame_le_of_subgaussian (m := 2) (k₁ := 1) (k₂ := 0)
    (ℓ := 0) (by decide) witParams 6 witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (witSlots (1 / 4) (3 / 4)) (δ := 4 / 11) (ε_target := 1 / 4) hx (wit_nowrap herr)
    (by norm_num) (by
      have hmax : max (4 / 11 : ℝ) ((2 / 3) * (3 / 4) ^ (2 ^ (0 + 1))) = 3 / 8 := by
        rw [max_eq_right (by norm_num : (4 / 11 : ℝ) ≤ (2 / 3) * (3 / 4) ^ (2 ^ (0 + 1)))]
        norm_num
      rw [hmax]
      linarith [wit_div_lt herr])
  refine ⟨hlt.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_ckksReluErrorGame_noiseShift_eq_one (k₁ := 1) (k₂ := 0) (ℓ := 0)
      witParams witCoinLaw witCoinLaw (fun _ => witCoinLaw) (witSlots (1 / 4) (3 / 4))
      (-(2 ^ 30 : ℤ)) (E_in := (2 ^ 2 : ℕ) * (6 : ℝ)) (δ := 4 / 11) (ε_target := 1 / 4)
      hx' (wit_nowrap herr) (by norm_num) ⟨1, by decide⟩ ?_ witCoin_supp_le witCoin_embed_supp_le
      (fun _ => witCoin_supp_le)⟩
  · simp only [witParams, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one]
    rw [Real.coe_toNNReal _ (by positivity)]
    have he := wit_exp_neg24_le
    norm_num at he ⊢
    linarith
  · have hdiv := wit_div_lt herr
    have hneq : ‖((max (witSlots (1 / 4) (3 / 4) ⟨1, by decide⟩ +
        ((-2 ^ 30 : ℤ) : ℝ) / witParams.Δ (0 + 1 + 3 * (1 + 0 + 1))) 0 : ℝ) : ℂ) -
      ((max (witSlots (1 / 4) (3 / 4) ⟨1, by decide⟩) 0 : ℝ) : ℂ)‖ = 3 / 4 := by
      norm_num [witSlots, witParams]
    rw [hneq]
    norm_num
    linarith

-- Witness 4 (`k = 0` and empty-active-slot boundaries): with unbounded `secretLaw = PMF.pure
-- ![100, -100, 100, -100]`, `k₁ = k₂ = 0` pays zero secret tail `δ_s = 0` (`< 1`), and equal
-- inputs `a = b` with `δ = 1/2` give exact `succProbability = 0` with zero active-slot premises.
private example :
    let bigS := PMF.pure (Negacyclic.ofCoeffs ![100, -100, 100, -100] : Negacyclic ℤ (2 ^ 2))
    (ckksIterSignErrorGame (by decide) witParams 0 0 bigS witCoinLaw (fun j => Fin.elim0 j)
      (witSlots (3 / 4) (-(3 / 4))) (3 / 4) (3 / 4)).succProbability < 1 ∧
      (ckksCompareErrorGame (by decide) witParams 1 0 bigS bigS bigS (fun _ => bigS)
        (witSlots (3 / 4) (1 / 4)) (witSlots (3 / 4) (1 / 4)) (1 / 2) 0).succProbability = 0 := by
  intro bigS
  have herr : ckksIterSignErr witParams 0 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + (2 ^ 2 : ℕ) * (6 : ℝ)) <
      2 ^ 24 := by
    simp only [ckksIterSignErr]
    norm_num
  have hle := succProbability_ckksIterSignErrorGame_le (m := 2) (k₁ := 0) (k₂ := 0) (ℓ := 0)
    (by decide) witParams bigS witCoinLaw (fun j => Fin.elim0 j) (witSlots (3 / 4) (-(3 / 4)))
    (E_in := (2 ^ 2 : ℕ) * (6 : ℝ)) (δ := 3 / 4) (ε_target := 3 / 4)
    (fun _ r => by
      fin_cases r <;> simp [witSlots] <;> norm_num) (fun _ => wit_nowrap herr)
    (fun _ => by norm_num) (fun _ => by
      have hdiv := wit_div_lt herr
      norm_num at hdiv ⊢
      linarith) 0 0 (fun j => Fin.elim0 j)
    (fun _ h => absurd rfl h) (fun _ => witCoin_embed_supp_le) (fun _ j => Fin.elim0 j)
  have hno : ¬ ∃ r : Fin (2 ^ 2 / 2),
      (1 / 2 : ℝ) ≤ |witSlots (3 / 4) (1 / 4) r - witSlots (3 / 4) (1 / 4) r| := by
    rintro ⟨r, hr⟩
    fin_cases r <;> norm_num [witSlots] at hr
  have hcmp := succProbability_ckksCompareErrorGame_le (m := 2) (k₁ := 0) (k₂ := 1) (ℓ := 0)
    (by decide) witParams bigS bigS bigS (fun _ => bigS)
    (witSlots (3 / 4) (1 / 4)) (witSlots (3 / 4) (1 / 4))
    (E_a := 0) (E_b := 0) (δ := 1 / 2) (ε_target := 0)
    (fun h => (hno h).elim) (fun h => (hno h).elim) (fun h => (hno h).elim) (fun h => (hno h).elim)
    0 0 0 (fun _ => 0)
    (fun h => (hno h).elim) (fun h => (hno h).elim) (fun h => (hno h).elim) (fun h => (hno h).elim)
  simp only [hno, ↓reduceIte, nonpos_iff_eq_zero] at hcmp
  exact ⟨hle.trans_lt (by simp), hcmp⟩

end Cslib.Crypto.RLWE.CKKS
