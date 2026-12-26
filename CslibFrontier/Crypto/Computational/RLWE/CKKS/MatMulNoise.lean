/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MatMul
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games for CKKS Matrix Multiplication

Probabilistic approximate decoding-error games, general-law tail union bounds, independent
sub-Gaussian specializations, and exact `= 1` polynomial input-noise-shift sharpness for depth-3
fully packed homomorphic CKKS square matrix multiplication (`ckksMatMul`) on top of
`CslibFrontier.Crypto.Computational.RLWE.CKKS.MatMul` (background: [JiangKimLauterSong2018],
[CheonKimKimSong2017], [Hoeffding1963], [Vershynin2018]):

1. **Active rotation-key law and decoding-error game** (`ckksMatMulRotKeyLaw`,
   `ckksMatMulErrorGame`): at `r = 0`, `ckksMatMulErrorGame` returns `pure false` without sampling
   any secret, evaluation key, mask, or input error. At `0 < r`, it samples the secret `s_key`,
   a single active relinearization key at level `ℓ + 1` via `ckksWindowRelinKeyLaw P ℓ 0`, active
   Galois rotation keys only on `castDiags hr (sigmaDiags r ∪ tauDiags r)` at levels `ℓ + 3` and
   `ℓ + 2` via `ckksMatMulRotKeyLaw` (filling unused offsets with arbitrary caller-supplied
   `dummyTop` and `dummyMid`), and two independent uniform-mask encryptions `(ct_A, ct_B)` at level
   `ℓ + 3`. It returns `true` iff some matrix entry `(i, j)` decrypts further than `ε_out` from
   `(A * B) i j`.
2. **Tail union bound and sub-Gaussian specialization** (`succProbability_ckksMatMulErrorGame_le`,
   `succProbability_ckksMatMulErrorGame_le_of_subgaussian`): peels secret, relinearization-key,
   active rotation-key, and independent input-error tail bounds into `decrypt_ckksMatMul_error_le`,
   guarding all premises on `0 < r →` and yielding `0` at `r = 0`. Specializes all error sources to
   independent coordinate-product sub-Gaussian laws via `toOuterMeasure_polyOfCoeffLaw_mul_le` and
   `toOuterMeasure_embed_poly_le`.
3. **Exact `= 1` polynomial noise-shift sharpness**
   (`succProbability_ckksMatMulErrorGame_shift_eq_one`): shifts `aErrLaw` by any integer polynomial
   `shift : Negacyclic ℤ (2 ^ m)` (deriving `0 < r` and `1 ≤ m` from the target index pair
   `i₀ j₀ : Fin r`) via `toOuterMeasure_shift_embed_bind_le`, forcing exact failure probability `1`
   whenever `(A' * B) i₀ j₀` separates from `(A * B) i₀ j₀` beyond `ε_out + E / P.Δ ℓ`.

## Scope

* All probabilistic bounds feed entrywise `ℓ_∞` tail events (and canonical-embedding `ℓ_∞` input
  error events) into the deterministic worst-case envelope `decrypt_ckksMatMul_error_le` for fully
  packed square matrices (`hr : r * r = 2 ^ m / 2`).
* At `r = 0` (`m = 0`), `ckksMatMulErrorGame` returns `pure false` and every premise of
  `succProbability_ckksMatMulErrorGame_le` and
  `succProbability_ckksMatMulErrorGame_le_of_subgaussian` is guarded by `0 < r →`. At `r = 1`
  (`m = 1`), `sigmaDiags 1 ∪ tauDiags 1 = {0}` still has cardinality `1` because
  `sparseDiagLinear` applies `automorphKeySwitch` to every offset in `S` including `0`; thus
  `ckksMatMulErrorGame` samples one active rotation key at level `ℓ + 3`, one at level `ℓ + 2`,
  and one relinearization key at level `ℓ + 1`.
* Sub-Gaussian variance proxies `σ_* : ℝ≥0` impose no positivity guard. At `σ = 0`, Lean's division
  yields the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* `dummyTop` and `dummyMid` carry zero assumptions on off-`S_rot` entries. Variance-based noise
  propagation, computational RLWE security, circular security, and runtime certificates are out of
  scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksMatMulRotKeyLaw`: active-offset rotation-key sampling law on
  `castDiags hr (sigmaDiags r ∪ tauDiags r)`, padded off-support with a caller-supplied `dummy`.
* `Cslib.Crypto.RLWE.CKKS.ckksMatMulErrorGame`: probabilistic approximate decoding-error game for
  depth-3 leveled CKKS matrix multiplication (`ckksMatMul`).

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksMatMulErrorGame_le`: tail union bound for
  `ckksMatMulErrorGame`, guarded on `0 < r →` and collapsing to `0` at `r = 0`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksMatMulErrorGame_le_of_subgaussian`: independent
  sub-Gaussian specialization across secret, relinearization key, active rotation keys, and both
  input errors.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksMatMulErrorGame_shift_eq_one`: exact `= 1` failure
  probability under an integer noise shift on `aErrLaw` separating `(A' * B) i₀ j₀` from
  `(A * B) i₀ j₀`.

## References

Background references only.

* [Xiaoqian Jiang, Miran Kim, Kristin Lauter, and Yongsoo Song, *Secure Outsourced Matrix
  Computation and Application to Neural Networks*, Proceedings of the 2018 ACM SIGSAC Conference on
  Computer and Communications Security (CCS '18), pp. 1209--1222, ACM,
  2018][JiangKimLauterSong2018].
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

/-! ### 1. Active Rotation-Key Law and Decoding-Error Game -/

/-- Sampling distribution of level-`k` power-of-5 rotation keys restricted to the active matrix
multiplication offsets `castDiags hr (sigmaDiags r ∪ tauDiags r)`: draws one key-switching key per
active offset via `Probability.PMF.pi` and `kskLaw` with uniform masks and integer errors reduced
modulo `P.q k`, and fills all off-support entries with `dummy`. -/
@[expose] noncomputable def ckksMatMulRotKeyLaw {m r : ℕ} (P : LeveledParams m) (k : ℕ)
    (hr : r * r = 2 ^ m / 2) (s_key : Negacyclic ℤ (2 ^ m))
    (rotErrLaw : {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} →
      PMF (Negacyclic ℤ (2 ^ m)))
    (dummy : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    PMF (Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :=
  let _ : NeZero (P.q k) := ⟨(P.q_pos k).ne'⟩
  let sk : Negacyclic (ZMod (P.q k)) (2 ^ m) := castPoly s_key
  (Probability.PMF.pi fun δ :
      {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} =>
    kskLaw (P.ksLen k) P.b ((rotErrLaw δ).map (castPoly (q := P.q k))) sk
      (galoisAutomorph (5 ^ δ.val.val) (Odd.pow odd_five) sk)).map
    fun ks δ => if h : δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) then ks ⟨δ, h⟩ else dummy δ

/-- Probabilistic approximate decoding-error game for depth-3 leveled CKKS matrix multiplication
`ckksMatMul`. At `r = 0`, returns `pure false` without sampling any keys, masks, or errors. At
`0 < r`, samples `s_key`, the single active relinearization key at level `ℓ + 1` via
`ckksWindowRelinKeyLaw P ℓ 0`, active rotation keys on
`castDiags hr (sigmaDiags r ∪ tauDiags r)` at levels `ℓ + 3` and `ℓ + 2` via
`ckksMatMulRotKeyLaw`, and two independent uniform-mask encryptions of `A` and `B` at level
`ℓ + 3`, returning `true` iff some entry `(i, j)` exceeds `ε_out` from `(A * B) i j`. -/
@[expose] noncomputable def ckksMatMulErrorGame {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2)
    (secretLaw aErrLaw bErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotTopErrLaw rotMidErrLaw :
      {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} →
        PMF (Negacyclic ℤ (2 ^ m)))
    (dummyTop : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (diags : MatMulDiags m r)
    (A B : Matrix (Fin r) (Fin r) ℂ) (ε_out : ℝ) : Game :=
  if hr0 : r = 0 then
    pure false
  else
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => by
      subst hm0
      have := Nat.mul_pos hr_pos hr_pos
      omega
    let _ : NeZero (P.q (ℓ + 3)) := ⟨(P.q_pos (ℓ + 3)).ne'⟩
    do
      let s_key ← secretLaw
      let rlkFn ← ckksWindowRelinKeyLaw P ℓ 0 s_key (fun _ => rlkErrLaw)
      let rotTop ← ckksMatMulRotKeyLaw P (ℓ + 3) hr s_key rotTopErrLaw dummyTop
      let rotMid ← ckksMatMulRotKeyLaw P (ℓ + 2) hr s_key rotMidErrLaw dummyMid
      let a_A ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))
      let e_A ← aErrLaw
      let a_B ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))
      let e_B ← bErrLaw
      let ct_A := encrypt (castPoly (q := P.q (ℓ + 3)) s_key) a_A
        (encode hm (P.Δ (ℓ + 3)) (matToVec A ∘ (finCongr hr).symm)) e_A
      let ct_B := encrypt (castPoly (q := P.q (ℓ + 3)) s_key) a_B
        (encode hm (P.Δ (ℓ + 3)) (matToVec B ∘ (finCongr hr).symm)) e_B
      let keys : MatMulKeys P ℓ := ⟨rotTop, rotMid, rlkFn (ℓ + 1)⟩
      let ct_C := ckksMatMul P ℓ hr keys diags ct_A ct_B
      pure (@decide (∃ i j : Fin r,
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          ct_C (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖)
        (Classical.propDecidable _))

/-! ### 2. Shared Private Key-Sampling Bound -/

private theorem toOuterMeasure_ckksMatMulRotKeyLaw_bind_le {m r : ℕ} (P : LeveledParams m)
    (k : ℕ) (hr : r * r = 2 ^ m / 2) (s_key : Negacyclic ℤ (2 ^ m))
    (rotErrLaw : {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} →
      PMF (Negacyclic ℤ (2 ^ m)))
    (dummy : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (ev : Set Bool)
    (cont : (Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) → PMF Bool)
    (δ_rot : {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} → ℝ≥0)
    (errRest : ℝ≥0)
    (hrot : ∀ δ, (rotErrLaw δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rot δ)
    (hgood : ∀ rot, (∀ δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r),
      ∃ e : Fin (P.ksLen k) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q k) s_key)
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q k) s_key))
          (rot δ) e ∧ ∀ j i, |(e j).coeffs i| ≤ (P.kskBound : ℤ)) →
      (cont rot).toOuterMeasure ev ≤ errRest) :
    ((ckksMatMulRotKeyLaw P k hr s_key rotErrLaw dummy).bind cont).toOuterMeasure ev ≤
      ((∑ δ, (P.ksLen k : ℝ≥0) * δ_rot δ) + errRest : ℝ≥0) := by
  let _ : NeZero (P.q k) := ⟨(P.q_pos k).ne'⟩
  simp only [ckksMatMulRotKeyLaw, pmf_norm, PMF.bind_map]
  exact toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBound rotErrLaw _ _ δ_rot hrot ev _
    fun ks hks => hgood _ fun δ hδ => by
      simpa only [dite_eq_left hδ] using hks ⟨δ, hδ⟩

private theorem toOuterMeasure_ckksMatMulKeys_bind_le {m r ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2)
    (secretLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotTopErrLaw rotMidErrLaw :
      {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} →
        PMF (Negacyclic ℤ (2 ^ m)))
    (dummyTop : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) →
      ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) →
      (Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3))) →
      (Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2))) → PMF Bool)
    (δ_s δ_rlk errRest : ℝ≥0)
    (δ_top δ_mid : {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk)
    (htop : ∀ δ, (rotTopErrLaw δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_top δ)
    (hmid : ∀ δ, (rotMidErrLaw δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_mid δ)
    (hgood : ∀ s_key rlkFn rotTop rotMid,
      ValidMatMulKeys P ℓ hr s_key ⟨rotTop, rotMid, rlkFn (ℓ + 1)⟩ →
      (cont s_key rlkFn rotTop rotMid).toOuterMeasure ev ≤ errRest) :
    (secretLaw.bind fun s_key =>
      (ckksWindowRelinKeyLaw P ℓ 0 s_key (fun _ => rlkErrLaw)).bind fun rlkFn =>
        (ckksMatMulRotKeyLaw P (ℓ + 3) hr s_key rotTopErrLaw dummyTop).bind fun rotTop =>
          (ckksMatMulRotKeyLaw P (ℓ + 2) hr s_key rotMidErrLaw dummyMid).bind fun rotMid =>
            cont s_key rlkFn rotTop rotMid).toOuterMeasure ev ≤
      (δ_s + (P.ksLen (ℓ + 1) : ℝ≥0) * δ_rlk +
        (∑ δ, (P.ksLen (ℓ + 3) : ℝ≥0) * δ_top δ) +
        (∑ δ, (P.ksLen (ℓ + 2) : ℝ≥0) * δ_mid δ) + errRest : ℝ≥0) := by
  let S_top : ℝ≥0 := ∑ δ, (P.ksLen (ℓ + 3) : ℝ≥0) * δ_top δ
  let S_mid : ℝ≥0 := ∑ δ, (P.ksLen (ℓ + 2) : ℝ≥0) * δ_mid δ
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw (fun _ => rlkErrLaw) ev _
    δ_s (S_top + (S_mid + errRest)) (fun _ => δ_rlk) hs (fun _ => hrlk)
    fun s_key rlkFn hrel => ?_).trans_eq (by
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, add_zero, add_zero]
      dsimp only [S_top, S_mid]
      push_cast
      ac_rfl)
  refine toOuterMeasure_ckksMatMulRotKeyLaw_bind_le P (ℓ + 3) hr s_key rotTopErrLaw dummyTop
    ev _ δ_top (S_mid + errRest) htop fun rotTop hrotTop => ?_
  exact toOuterMeasure_ckksMatMulRotKeyLaw_bind_le P (ℓ + 2) hr s_key rotMidErrLaw dummyMid
    ev _ δ_mid errRest hmid fun rotMid hrotMid =>
    hgood s_key rlkFn rotTop rotMid
      ⟨fun _ => hrel.secret_le, hrotTop, hrotMid, fun _ => hrel.rlk_valid (ℓ + 1)⟩

/-! ### 3. Tail Union Bound, Sub-Gaussian Specialization, and Shift Sharpness -/

/-- Tail union bound for `ckksMatMulErrorGame`. All hypotheses are guarded on `0 < r →`, and the
failure probability bound is `0` at `r = 0`. -/
theorem succProbability_ckksMatMulErrorGame_le {m r ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2)
    (secretLaw aErrLaw bErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotTopErrLaw rotMidErrLaw :
      {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} →
        PMF (Negacyclic ℤ (2 ^ m)))
    (dummyTop : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (diags : MatMulDiags m r)
    (A B : Matrix (Fin r) (Fin r) ℂ) {ε_diag M_A M_B E_A E_B ε_out : ℝ}
    (hdiags : 0 < r → ValidMatMulDiags P ℓ hr ε_diag diags)
    (hM_A : 0 < r → ∀ i j : Fin r, ‖A i j‖ ≤ M_A)
    (hM_B : 0 < r → ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hnowrap : 0 < r → P.Δ ℓ * ((r : ℝ) * (M_A * M_B)) +
      ckksMatMulErr P ℓ r M_A M_B (((2 ^ m : ℕ) : ℝ) / 2 + E_A)
        (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag < (P.q ℓ : ℝ) / 2)
    (hbudget : 0 < r → ckksMatMulErr P ℓ r M_A M_B (((2 ^ m : ℕ) : ℝ) / 2 + E_A)
      (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag / P.Δ ℓ ≤ ε_out)
    (δ_s δ_A δ_B δ_rlk : ℝ≥0)
    (δ_top δ_mid : {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} → ℝ≥0)
    (hs : 0 < r →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hA : 0 < r → aErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_A} ≤ δ_A)
    (hB : 0 < r → bErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_B} ≤ δ_B)
    (hrlk : 0 < r →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk)
    (htop : 0 < r → ∀ δ,
      (rotTopErrLaw δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_top δ)
    (hmid : 0 < r → ∀ δ,
      (rotMidErrLaw δ).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_mid δ) :
    (ckksMatMulErrorGame P ℓ hr secretLaw aErrLaw bErrLaw rlkErrLaw rotTopErrLaw rotMidErrLaw
      dummyTop dummyMid diags A B ε_out).succProbability ≤
      if r = 0 then 0
      else δ_s + δ_A + δ_B + (P.ksLen (ℓ + 1) : ℝ≥0) * δ_rlk +
        (∑ δ, (P.ksLen (ℓ + 3) : ℝ≥0) * δ_top δ) +
        (∑ δ, (P.ksLen (ℓ + 2) : ℝ≥0) * δ_mid δ) := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hr0 : r = 0
  · simp [ckksMatMulErrorGame, hr0, pmf_norm]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => by
      subst hm0
      have := Nat.mul_pos hr_pos hr_pos
      omega
    rw [ite_eq_right hr0]
    unfold ckksMatMulErrorGame
    rw [dite_eq_right hr0]
    simp only [pmf_norm]
    refine (toOuterMeasure_ckksMatMulKeys_bind_le P hr secretLaw rlkErrLaw rotTopErrLaw
      rotMidErrLaw dummyTop dummyMid {true} _ δ_s δ_rlk (δ_A + δ_B) δ_top δ_mid
      (hs hr_pos) (hrlk hr_pos) (htop hr_pos) (hmid hr_pos)
      fun s_key rlkFn rotTop rotMid hkeys => ?_).trans_eq
      (by
        push_cast
        ac_rfl)
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_A =>
      (PMF.toOuterMeasure_bind_le_add aErrLaw _ _ {true} δ_B fun e_A _ heA => ?_).trans
        (add_le_add (hA hr_pos) le_rfl)
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_B =>
      (PMF.toOuterMeasure_bind_le_add bErrLaw _ _ {true} 0 fun e_B _ heB => ?_).trans
        (by simpa only [add_zero] using hB hr_pos)
    have hEA := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 3)).ne'
      (fun x => matToVec A ((finCongr hr).symm x)) e_A 0 (not_not.mp heA)
    have hEB := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 3)).ne'
      (fun x => matToVec B ((finCongr hr).symm x)) e_B 0 (not_not.mp heB)
    simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hEA hEB
    let ct_A := encrypt (castPoly (q := P.q (ℓ + 3)) s_key) a_A
      (encode hm (P.Δ (ℓ + 3)) (fun x => matToVec A ((finCongr hr).symm x))) e_A
    let ct_B := encrypt (castPoly (q := P.q (ℓ + 3)) s_key) a_B
      (encode hm (P.Δ (ℓ + 3)) (fun x => matToVec B ((finCongr hr).symm x))) e_B
    have hno : ¬ ∃ i j : Fin r,
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksMatMul P ℓ hr ⟨rotTop, rotMid, rlkFn (ℓ + 1)⟩ diags ct_A ct_B)
          (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖ := by
      rintro ⟨i, j, hij⟩
      have hdec := decrypt_ckksMatMul_error_le P ℓ hr s_key ⟨rotTop, rotMid, rlkFn (ℓ + 1)⟩ diags
        hkeys (hdiags hr_pos) ct_A ct_B _ _ A B
        (fun _ => phase_encrypt _ _ _ _) (fun _ => phase_encrypt _ _ _ _)
        (hM_A hr_pos) (hM_B hr_pos) hEA hEB hnowrap i j
      linarith [hbudget hr_pos]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (ite_eq_right hno).le

/-- Independent sub-Gaussian specialization of `succProbability_ckksMatMulErrorGame_le` across
secret, both input errors, relinearization key, and active rotation keys at levels `ℓ + 3` and
`ℓ + 2` (all guarded on `0 < r →`). -/
theorem succProbability_ckksMatMulErrorGame_le_of_subgaussian {m r ℓ B_A B_B : ℕ}
    (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    {Ω_s Ω_A Ω_B Ω_rlk Ω_top Ω_mid : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_A] [MeasurableSpace Ω_A] [MeasurableSingletonClass Ω_A]
    [Finite Ω_B] [MeasurableSpace Ω_B] [MeasurableSingletonClass Ω_B]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [Finite Ω_top] [MeasurableSpace Ω_top] [MeasurableSingletonClass Ω_top]
    [Finite Ω_mid] [MeasurableSpace Ω_mid] [MeasurableSingletonClass Ω_mid]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_A : Ω_A → ℤ) (μ_A : Fin (2 ^ m) → PMF Ω_A) (σ_A : ℝ≥0)
    (val_B : Ω_B → ℤ) (μ_B : Fin (2 ^ m) → PMF Ω_B) (σ_B : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (val_top : Ω_top → ℤ)
    (μ_top : {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} →
      Fin (2 ^ m) → PMF Ω_top) (σ_top : ℝ≥0)
    (val_mid : Ω_mid → ℤ)
    (μ_mid : {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} →
      Fin (2 ^ m) → PMF Ω_mid) (σ_mid : ℝ≥0)
    (dummyTop : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (diags : MatMulDiags m r)
    (A B : Matrix (Fin r) (Fin r) ℂ) {ε_diag M_A M_B ε_out : ℝ}
    (hdiags : 0 < r → ValidMatMulDiags P ℓ hr ε_diag diags)
    (hM_A : 0 < r → ∀ i j : Fin r, ‖A i j‖ ≤ M_A)
    (hM_B : 0 < r → ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hnowrap : 0 < r → P.Δ ℓ * ((r : ℝ) * (M_A * M_B)) +
      ckksMatMulErr P ℓ r M_A M_B
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_A : ℝ))
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_B : ℝ)) ε_diag < (P.q ℓ : ℝ) / 2)
    (hbudget : 0 < r → ckksMatMulErr P ℓ r M_A M_B
      (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_A : ℝ))
      (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_B : ℝ)) ε_diag / P.Δ ℓ ≤ ε_out)
    (hsub_s : 0 < r → ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_A : 0 < r → ∀ i, HasSubgaussianMGF (fun y => (val_A y : ℝ)) (σ_A ^ 2) (μ_A i).toMeasure)
    (hsub_B : 0 < r → ∀ i, HasSubgaussianMGF (fun y => (val_B y : ℝ)) (σ_B ^ 2) (μ_B i).toMeasure)
    (hsub_rlk : 0 < r → ∀ i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk i).toMeasure)
    (hsub_top : 0 < r → ∀ δ i,
      HasSubgaussianMGF (fun y => (val_top y : ℝ)) (σ_top ^ 2) (μ_top δ i).toMeasure)
    (hsub_mid : 0 < r → ∀ δ i,
      HasSubgaussianMGF (fun y => (val_mid y : ℝ)) (σ_mid ^ 2) (μ_mid δ i).toMeasure) :
    (ckksMatMulErrorGame P ℓ hr
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_A).map fun ω => Negacyclic.ofCoeffs fun i => val_A (ω i))
      ((Probability.PMF.pi μ_B).map fun ω => Negacyclic.ofCoeffs fun i => val_B (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      (fun δ => (Probability.PMF.pi (μ_top δ)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_top (ω i))
      (fun δ => (Probability.PMF.pi (μ_mid δ)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_mid (ω i))
      dummyTop dummyMid diags A B ε_out).succProbability ≤
      if r = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_A + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_A : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_B : ℝ) ^ 2))) +
        (P.ksLen (ℓ + 1) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
        ((sigmaDiags r ∪ tauDiags r).card * P.ksLen (ℓ + 3) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_top : ℝ) ^ 2))) +
        ((sigmaDiags r ∪ tauDiags r).card * P.ksLen (ℓ + 2) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_mid : ℝ) ^ 2))) := by
  refine (succProbability_ckksMatMulErrorGame_le P hr _ _ _ _ _ _ dummyTop dummyMid diags A B
    hdiags hM_A hM_B hnowrap hbudget _ _ _ _ _ _
    (fun h => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s h))
    (fun h => toOuterMeasure_embed_poly_le μ_A val_A σ_A (hsub_A h))
    (fun h => toOuterMeasure_embed_poly_le μ_B val_B σ_B (hsub_B h))
    (fun h => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk μ_rlk σ_rlk P.kskBound (hsub_rlk h))
    (fun h δ =>
      toOuterMeasure_polyOfCoeffLaw_mul_le val_top (μ_top δ) σ_top P.kskBound (hsub_top h δ))
    (fun h δ =>
      toOuterMeasure_polyOfCoeffLaw_mul_le val_mid (μ_mid δ) σ_mid P.kskBound
        (hsub_mid h δ))).trans_eq ?_
  by_cases hr0 : r = 0
  · simp [hr0]
  · simp only [hr0, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    have hcard : ∀ (inst : Fintype {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)}),
        (@Finset.univ _ inst).card = (sigmaDiags r ∪ tauDiags r).card := fun inst => by
      rw [@Finset.card_univ _ inst]
      exact (Fintype.card_congr (Equiv.refl _)).trans
        (by rw [Fintype.card_coe, castDiags, Finset.card_map])
    rw [hcard]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksMatMulErrorGame`: shifting `aErrLaw` by
`shift : Negacyclic ℤ (2 ^ m)` replaces `A i j` with
`A' i j = A i j + (P.Δ (ℓ + 3))⁻¹ * embedInt shift (finCongr hr (finProdFinEquiv (i, j)))`,
forcing failure probability `1` whenever `(A' * B) i₀ j₀` separates from `(A * B) i₀ j₀` beyond
`ε_out + ckksMatMulErr ... / P.Δ ℓ`. Both `0 < r` and `1 ≤ m` are derived from `i₀ : Fin r`. -/
theorem succProbability_ckksMatMulErrorGame_shift_eq_one {m r ℓ : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2)
    (secretLaw aErrLaw bErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotTopErrLaw rotMidErrLaw :
      {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)} →
        PMF (Negacyclic ℤ (2 ^ m)))
    (dummyTop : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (diags : MatMulDiags m r)
    (A B : Matrix (Fin r) (Fin r) ℂ) (shift : Negacyclic ℤ (2 ^ m)) (i₀ j₀ : Fin r)
    {ε_diag M_A M_B E_A E_B ε_out : ℝ}
    (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (hM_A : ∀ i j : Fin r,
      ‖A i j + (P.Δ (ℓ + 3) : ℂ)⁻¹ *
        embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))‖ ≤ M_A)
    (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hnowrap : P.Δ ℓ * ((r : ℝ) * (M_A * M_B)) +
      ckksMatMulErr P ℓ r M_A M_B (((2 ^ m : ℕ) : ℝ) / 2 + E_A)
        (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag < (P.q ℓ : ℝ) / 2)
    (hdev : ε_out + ckksMatMulErr P ℓ r M_A M_B (((2 ^ m : ℕ) : ℝ) / 2 + E_A)
        (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag / P.Δ ℓ <
      ‖(Matrix.of (fun i j : Fin r => A i j + (P.Δ (ℓ + 3) : ℂ)⁻¹ *
          embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))) * B)
        i₀ j₀ - (A * B) i₀ j₀‖)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hA : ∀ e ∈ aErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_A)
    (hB : ∀ e ∈ bErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_B)
    (hrlk : ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ))
    (htop : ∀ δ, ∀ e ∈ (rotTopErrLaw δ).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ))
    (hmid : ∀ δ, ∀ e ∈ (rotMidErrLaw δ).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksMatMulErrorGame P ℓ hr secretLaw (aErrLaw.map (· + shift)) bErrLaw rlkErrLaw
      rotTopErrLaw rotMidErrLaw dummyTop dummyMid diags A B ε_out).succProbability = 1 := by
  have hr_pos : 0 < r := i₀.pos
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => by
    subst hm0
    have := Nat.mul_pos hr_pos hr_pos
    omega
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksMatMulErrorGame
  rw [dite_eq_right hr0]
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure]
  refine (toOuterMeasure_ckksMatMulKeys_bind_le P hr secretLaw rlkErrLaw rotTopErrLaw rotMidErrLaw
    dummyTop dummyMid {false} _ 0 0 0 (fun _ => 0) (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hrlk)
    (fun δ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (htop δ))
    (fun δ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hmid δ))
    fun s_key rlkFn rotTop rotMid hkeys => ?_).trans_eq (by simp)
  let keys : MatMulKeys P ℓ := ⟨rotTop, rotMid, rlkFn (ℓ + 1)⟩
  let A' : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => A i j +
    (P.Δ (ℓ + 3) : ℂ)⁻¹ *
      embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_A =>
    toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + 3)).ne' aErrLaw shift
      (matToVec A ∘ (finCongr hr).symm) hA _ fun e_A hEA => ?_
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_B =>
    (PMF.toOuterMeasure_bind_le_add bErrLaw _ _ {false} 0 fun e_B _ heB => ?_).trans
      (by simpa only [add_zero, ENNReal.coe_zero] using
        ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hB)
  have hEA' (idx : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero)
          (encode hm (P.Δ (ℓ + 3)) (matToVec A ∘ (finCongr hr).symm) + e_A) idx -
        (P.Δ (ℓ + 3) : ℂ) * matToVec A' ((finCongr hr).symm idx)‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 + E_A := by
    obtain ⟨⟨i, j⟩, hij⟩ := finProdFinEquiv.surjective ((finCongr hr).symm idx)
    have hidx : finCongr hr (finProdFinEquiv (i, j)) = idx := by
      rw [hij, Equiv.apply_symm_apply]
    simpa only [Function.comp_apply, ← hij, matToVec_finProdFinEquiv, hidx, A', Matrix.of_apply]
      using hEA idx
  have hEB := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 3)).ne'
    (matToVec B ∘ (finCongr hr).symm) e_B 0 (not_not.mp heB)
  simp only [add_zero, map_zero, Pi.zero_apply, mul_zero, Function.comp_apply] at hEB
  let ct_A := encrypt (castPoly (q := P.q (ℓ + 3)) s_key) a_A
    (encode hm (P.Δ (ℓ + 3)) (matToVec A ∘ (finCongr hr).symm)) e_A
  let ct_B := encrypt (castPoly (q := P.q (ℓ + 3)) s_key) a_B
    (encode hm (P.Δ (ℓ + 3)) (matToVec B ∘ (finCongr hr).symm)) e_B
  have hdec := decrypt_ckksMatMul_error_le P ℓ hr s_key keys diags hkeys hdiags ct_A ct_B _ _
    A' B (fun _ => phase_encrypt _ _ _ _) (fun _ => phase_encrypt _ _ _ _)
    hM_A hM_B hEA' hEB (fun _ => hnowrap) i₀ j₀
  have hex : ∃ i j : Fin r, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (castPoly (q := P.q ℓ) s_key) (ckksMatMul P ℓ hr keys diags ct_A ct_B)
      (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖ :=
    ⟨i₀, j₀, norm_sub_triangle_of_lt hdec hdev⟩
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not]
  exact (ite_eq_right (not_not.mpr hex)).le

/-! ### 4. Non-Degenerate, Shift-Sharpness, `r = 1`, and `r = 0` Witnesses -/

private def witMMCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witMMCoinLaw (m : ℕ) : PMF (Negacyclic ℤ (2 ^ m)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ m) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witMMCoinVal (ω i)

private theorem witMMCoinLaw_supp {m : ℕ} (p : Negacyclic ℤ (2 ^ m))
    (hp : p ∈ (witMMCoinLaw m).support) (i : Fin (2 ^ m)) : |p.coeffs i| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [witMMCoinVal]
  cases ω i <;> decide

private theorem witMMCoinLaw_embed_supp {m : ℕ} (p : Negacyclic ℤ (2 ^ m))
    (hp : p ∈ (witMMCoinLaw m).support) (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) p j‖ ≤ ((2 ^ m : ℕ) : ℝ) * (5 : ℕ) :=
  norm_embedInt_le (pow_ne_zero m two_ne_zero) p
    (fun i => by exact_mod_cast witMMCoinLaw_supp p hp i) j

private noncomputable def witMMParams (m : ℕ) : LeveledParams m where
  q k := 2 ^ (50 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (50 + 30 * (k + 1)) = (2 : ℝ) ^ (50 + 30 * k) * (2 : ℝ) ^ 30 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 5 + 3 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 5
  secretBound := 5
  freshBound := 40

private theorem witMMParams_q_div (m k : ℕ) :
    ((witMMParams m).q k : ℝ) / ((witMMParams m).q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 30 := by
  have h := (witMMParams m).scale_step k
  dsimp only [witMMParams] at h ⊢
  field_simp at h ⊢
  linarith

private theorem witMM_embedInt_zsmul {m : ℕ} (c : ℤ) (j : Fin (2 ^ m / 2)) :
    embedInt (pow_ne_zero m two_ne_zero) (c • (1 : Negacyclic ℤ (2 ^ m))) j = (c : ℂ) := by
  rw [map_zsmul, map_one]
  simp

private theorem witMM_exp_tail_le :
    Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 2 ^ 18 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h1.le
  rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = (18 : ℕ) * (-1 : ℝ) by norm_num,
    Real.exp_natCast_mul]
  exact (pow_le_pow_left₀ (by positivity) hinv 18).trans (by norm_num)

private theorem witMM_err_ratio_lt {m r : ℕ} {M_A M_B E : ℝ}
    (hE : E / (witMMParams m).Δ 0 ≤ 1 / 8)
    (hM : (r : ℝ) * (M_A * M_B) ≤ 10) :
    (witMMParams m).Δ 0 * ((r : ℝ) * (M_A * M_B)) + E < ((witMMParams m).q 0 : ℝ) / 2 := by
  have hpos : 0 < (witMMParams m).Δ 0 := (witMMParams m).Δ_pos 0
  have hE_bd : E ≤ (witMMParams m).Δ 0 / 8 := by linarith [(div_le_iff₀ hpos).mp hE]
  simp only [witMMParams, Nat.cast_pow, Nat.cast_ofNat] at hE_bd ⊢
  norm_num at hE_bd ⊢
  nlinarith

private theorem witMM2_budgets :
    let P := witMMParams 3
    let E_in : ℝ := ((2 ^ 3 : ℕ) : ℝ) / 2 + ((2 ^ 3 : ℕ) : ℝ) * (5 : ℕ)
    ckksMatMulErr P 0 2 1 1 E_in E_in (((2 ^ 3 : ℕ) : ℝ) / 2) / P.Δ 0 ≤ 1 / 8 ∧
    ckksMatMulErr P 0 2 2 1 E_in E_in (((2 ^ 3 : ℕ) : ℝ) / 2) / P.Δ 0 ≤ 1 / 8 := by
  intro P E_in
  constructor <;> (
    dsimp only [E_in, ckksMatMulErr, mulRescaleErr, rescaleNoise, sparseDiagLinearRescaleErr,
      sparseDiagLinearErr]
    rw [witMMParams_q_div 3 2, witMMParams_q_div 3 1, witMMParams_q_div 3 0]
    simp only [P, witMMParams]
    norm_num)

private theorem witMM1_budgets :
    let P := witMMParams 1
    let E_in : ℝ := ((2 ^ 1 : ℕ) : ℝ) / 2 + ((2 ^ 1 : ℕ) : ℝ) * (5 : ℕ)
    ckksMatMulErr P 0 1 3 2 E_in E_in (((2 ^ 1 : ℕ) : ℝ) / 2) / P.Δ 0 ≤ 1 / 8 ∧
    ckksMatMulErr P 0 1 4 2 E_in E_in (((2 ^ 1 : ℕ) : ℝ) / 2) / P.Δ 0 ≤ 1 / 8 := by
  intro P E_in
  constructor <;> (
    dsimp only [E_in, ckksMatMulErr, mulRescaleErr, rescaleNoise, sparseDiagLinearRescaleErr,
      sparseDiagLinearErr]
    rw [witMMParams_q_div 1 2, witMMParams_q_div 1 1, witMMParams_q_div 1 0]
    simp only [P, witMMParams]
    norm_num)

-- Witness 1 (non-degenerate `r = 2`, `m = 3`): non-commuting `A = [[1, 0], [1, -1]]`,
-- `B = [[1, -1], [0, 1]]` with arbitrary off-support dummy keys, fair `±1` coin laws (`σ = 1`,
-- `B = 5`, `ε_out = 1 / 8`): strictly `< 1` via sub-Gaussian union bound (`888` active coordinates)
-- and exact `= 1` under `aErrLaw` shift `+(2 ^ 29) • 1` (`(A' * B - A * B) 0 0 = 1 / 2`).
private example
    (dummyTop : Fin (2 ^ 3 / 2) → KeySwitchKey (2 ^ 3) ((witMMParams 3).q 3)
      ((witMMParams 3).ksLen 3))
    (dummyMid : Fin (2 ^ 3 / 2) → KeySwitchKey (2 ^ 3) ((witMMParams 3).q 2)
      ((witMMParams 3).ksLen 2)) :
    let P := witMMParams 3
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let A : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![1, -1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := ![![1, -1], ![0, 1]]
    let diags := encodeMatMulDiags (m := 3) (by decide) P 0 hr
    A * B ≠ B * A ∧
      (ckksMatMulErrorGame P 0 hr (witMMCoinLaw 3) (witMMCoinLaw 3) (witMMCoinLaw 3)
        (witMMCoinLaw 3) (fun _ => witMMCoinLaw 3) (fun _ => witMMCoinLaw 3)
        dummyTop dummyMid diags A B (1 / 8)).succProbability < 1 ∧
      (ckksMatMulErrorGame P 0 hr (witMMCoinLaw 3)
        ((witMMCoinLaw 3).map (· + (2 ^ 29 : ℤ) • (1 : Negacyclic ℤ (2 ^ 3))))
        (witMMCoinLaw 3) (witMMCoinLaw 3) (fun _ => witMMCoinLaw 3) (fun _ => witMMCoinLaw 3)
        dummyTop dummyMid diags A B (1 / 8)).succProbability = 1 := by
  intro P hr A B diags
  obtain ⟨hbud1, hbud2⟩ := witMM2_budgets
  have hnc : A * B ≠ B * A := by
    intro h
    have h00 : (A * B) 0 0 = (B * A) 0 0 := by rw [h]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    norm_num [A, B] at h00
  have hMB : ∀ i j : Fin 2, ‖B i j‖ ≤ (1 : ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hsg : ∀ _ : Fin (2 ^ 3),
      HasSubgaussianMGF (fun y => (witMMCoinVal y : ℝ)) (1 ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hcard : (sigmaDiags 2 ∪ tauDiags 2).card = 4 := by decide
  refine ⟨hnc, lt_of_le_of_lt
    (succProbability_ckksMatMulErrorGame_le_of_subgaussian (B_A := 5) (B_B := 5) P hr
      witMMCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
      dummyTop dummyMid diags A B
      (fun _ => validMatMulDiags_encodeMatMulDiags (m := 3) (by decide) P 0 hr)
      (fun _ i j => by fin_cases i <;> fin_cases j <;> norm_num [A])
      (fun _ => hMB) (fun _ => witMM_err_ratio_lt hbud1 (by norm_num)) (fun _ => hbud1)
      (fun _ => hsg) (fun _ => hsg) (fun _ => hsg) (fun _ => hsg)
      (fun _ _ => hsg) (fun _ _ => hsg)) ?_, ?_⟩
  · have he := witMM_exp_tail_le
    rw [hcard, ← NNReal.coe_lt_coe]
    simp only [P, witMMParams, Nat.reduceEqDiff, ↓reduceIte]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_num at he ⊢
    linarith
  · refine succProbability_ckksMatMulErrorGame_shift_eq_one P hr (witMMCoinLaw 3)
      (witMMCoinLaw 3) (witMMCoinLaw 3) (witMMCoinLaw 3) (fun _ => witMMCoinLaw 3)
      (fun _ => witMMCoinLaw 3) dummyTop dummyMid diags A B ((2 ^ 29 : ℤ) • 1) 0 0
      (validMatMulDiags_encodeMatMulDiags (m := 3) (by decide) P 0 hr)
      (fun i j => by
        rw [witMM_embedInt_zsmul]
        fin_cases i <;> fin_cases j <;> norm_num [A, P, witMMParams])
      hMB (witMM_err_ratio_lt hbud2 (by norm_num)) ?_
      witMMCoinLaw_supp witMMCoinLaw_embed_supp witMMCoinLaw_embed_supp
      witMMCoinLaw_supp (fun _ => witMMCoinLaw_supp) (fun _ => witMMCoinLaw_supp)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.of_apply, witMM_embedInt_zsmul, A, B, P, witMMParams] at hbud2 ⊢
    norm_num at hbud2 ⊢
    linarith

-- Witness 2 (`r = 1`, `m = 1` scalar boundary): active offset set `{0}` has cardinality `1`
-- (since `sparseDiagLinear` still key-switches offset `0`); strictly `< 1` via sub-Gaussian
-- union bound (`72` active coordinates) and exact `= 1` under shift `+(2 ^ 29) • 1`.
private example
    (dummyTop : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) ((witMMParams 1).q 3)
      ((witMMParams 1).ksLen 3))
    (dummyMid : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) ((witMMParams 1).q 2)
      ((witMMParams 1).ksLen 2)) :
    let P := witMMParams 1
    let hr : 1 * 1 = 2 ^ 1 / 2 := rfl
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 3
    let B : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 2
    let diags := encodeMatMulDiags (m := 1) (by decide) P 0 hr
    (sigmaDiags 1 ∪ tauDiags 1).card = 1 ∧
      (ckksMatMulErrorGame P 0 hr (witMMCoinLaw 1) (witMMCoinLaw 1) (witMMCoinLaw 1)
        (witMMCoinLaw 1) (fun _ => witMMCoinLaw 1) (fun _ => witMMCoinLaw 1)
        dummyTop dummyMid diags A B (1 / 8)).succProbability < 1 ∧
      (ckksMatMulErrorGame P 0 hr (witMMCoinLaw 1)
        ((witMMCoinLaw 1).map (· + (2 ^ 29 : ℤ) • (1 : Negacyclic ℤ (2 ^ 1))))
        (witMMCoinLaw 1) (witMMCoinLaw 1) (fun _ => witMMCoinLaw 1) (fun _ => witMMCoinLaw 1)
        dummyTop dummyMid diags A B (1 / 8)).succProbability = 1 := by
  intro P hr A B diags
  obtain ⟨hbud1, hbud2⟩ := witMM1_budgets
  have hcard : (sigmaDiags 1 ∪ tauDiags 1).card = 1 := by decide
  have hsg : ∀ _ : Fin (2 ^ 1),
      HasSubgaussianMGF (fun y => (witMMCoinVal y : ℝ)) (1 ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  refine ⟨hcard, lt_of_le_of_lt
    (succProbability_ckksMatMulErrorGame_le_of_subgaussian (B_A := 5) (B_B := 5) P hr
      witMMCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
      witMMCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
      dummyTop dummyMid diags A B
      (fun _ => validMatMulDiags_encodeMatMulDiags (m := 1) (by decide) P 0 hr)
      (fun _ _ _ => by simp [A]) (fun _ _ _ => by simp [B])
      (fun _ => witMM_err_ratio_lt hbud1 (by norm_num)) (fun _ => hbud1)
      (fun _ => hsg) (fun _ => hsg) (fun _ => hsg) (fun _ => hsg)
      (fun _ _ => hsg) (fun _ _ => hsg)) ?_, ?_⟩
  · have he := witMM_exp_tail_le
    rw [hcard, ← NNReal.coe_lt_coe]
    simp only [P, witMMParams, Nat.reduceEqDiff, ↓reduceIte]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_num at he ⊢
    linarith
  · refine succProbability_ckksMatMulErrorGame_shift_eq_one P hr (witMMCoinLaw 1)
      (witMMCoinLaw 1) (witMMCoinLaw 1) (witMMCoinLaw 1) (fun _ => witMMCoinLaw 1)
      (fun _ => witMMCoinLaw 1) dummyTop dummyMid diags A B ((2 ^ 29 : ℤ) • 1) 0 0
      (validMatMulDiags_encodeMatMulDiags (m := 1) (by decide) P 0 hr)
      (fun _ _ => by
        rw [witMM_embedInt_zsmul]
        simp only [A, P, witMMParams]
        norm_num)
      (fun _ _ => by simp [B]) (witMM_err_ratio_lt hbud2 (by norm_num)) ?_
      witMMCoinLaw_supp witMMCoinLaw_embed_supp witMMCoinLaw_embed_supp
      witMMCoinLaw_supp (fun _ => witMMCoinLaw_supp) (fun _ => witMMCoinLaw_supp)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.of_apply, witMM_embedInt_zsmul, A, B, P, witMMParams] at hbud2 ⊢
    norm_num at hbud2 ⊢
    linarith

-- Witness 3 (`r = 0`, `m = 0` degenerate boundary): returns `pure false` (`succProbability = 0`)
-- for arbitrary parameters, laws, dummy keys, diagonals, and even `ε_out = -1`.
private example (P : LeveledParams 0) (ℓ : ℕ)
    (secretLaw aErrLaw bErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rotTopErrLaw rotMidErrLaw :
      {δ : Fin (2 ^ 0 / 2) // δ ∈ castDiags rfl (sigmaDiags 0 ∪ tauDiags 0)} →
        PMF (Negacyclic ℤ (2 ^ 0)))
    (dummyTop : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (diags : MatMulDiags 0 0) (A B : Matrix (Fin 0) (Fin 0) ℂ) :
    (ckksMatMulErrorGame P ℓ rfl secretLaw aErrLaw bErrLaw rlkErrLaw rotTopErrLaw rotMidErrLaw
      dummyTop dummyMid diags A B (-1)).succProbability ≤ 0 := by
  have h := succProbability_ckksMatMulErrorGame_le P rfl secretLaw aErrLaw bErrLaw rlkErrLaw
    rotTopErrLaw rotMidErrLaw dummyTop dummyMid diags A B
    (ε_diag := 0) (M_A := 0) (M_B := 0) (E_A := 0) (E_B := 0) (ε_out := -1)
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    100 100 100 100 (fun _ => 100) (fun _ => 100)
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
  simpa only [↓reduceIte] using h

end Cslib.Crypto.RLWE.CKKS
