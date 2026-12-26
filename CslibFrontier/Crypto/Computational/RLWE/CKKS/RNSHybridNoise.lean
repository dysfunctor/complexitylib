/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSHybrid
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Bounds for CKKS RNS-CRT Hybrid Key-Switching

Probabilistic approximate decoding-error games, tail union bounds, independent sub-Gaussian
specializations, and exact `= 1` input-noise-shift sharpness for unscaled (`t = 1`) RNS-CRT
special-modulus (`B.Q * P`) hybrid key-switching, relinearized multiplication with rescaling, and
odd Galois slot automorphisms in packed CKKS over `Negacyclic (ZMod B.Q) (2 ^ m)` (background:
[BajardEynardHasanZucca2017], [CheonHanKimKimSong2018], [CheonKimKimSong2017],
[GentryHaleviSmart2012], [GentryHaleviSmart2012b], [HaleviPolyakovShoup2019], [Hoeffding1963],
[Vershynin2018]):

1. **RNS-CRT hybrid key-switching (`ckksRNSHybridKSDecodeErrorGame`,
   `succProbability_ckksRNSHybridKSDecodeErrorGame_le`,
   `succProbability_ckksRNSHybridKSDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksRNSHybridKSDecodeErrorGame_shift_eq_one`)**: samples secrets `s₁, s₂`,
   uniform masks, input error `e`, and `k` RNS-CRT hybrid key errors `e_ksk`, switches `s₁ → s₂`
   via `rnsHybridKSKEncrypt B 1 P` and `rnsHybridKeySwitch B 1 P`, and checks `CKKS.decrypt` at
   scale `Δ` against `(Δ : ℂ)⁻¹ * embedInt msg`.
2. **Relinearized multiplication and rescaling (`ckksRNSHybridMulRescaleDecodeErrorGame`,
   `succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_le`,
   `succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_shift_eq_one`)**: evaluates
   `CKKS.rescale B.Q q' (rnsHybridRelin B 1 P rlk (tensorMul ct₁ ct₂))` and checks `CKKS.decrypt`
   at scale `Δ_out` against `(Δ_out : ℂ)⁻¹ * ((q' : ℝ) / (B.Q : ℝ) : ℝ) * embedInt (msg₁ * msg₂)`.
3. **Galois rotation key-switching (`ckksRNSHybridRotDecodeErrorGame`,
   `succProbability_ckksRNSHybridRotDecodeErrorGame_le`,
   `succProbability_ckksRNSHybridRotDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksRNSHybridRotDecodeErrorGame_shift_eq_one`)**: applies
   `rnsHybridAutomorphKeySwitch B 1 P g hg` (`τ_g(s) → s`) for any `Odd g` (automatically coprime
   to `2 ^ m` via `Odd.coprime_two_right.pow_right m`, with no separate `Nat.Coprime` premise) and
   checks `CKKS.decrypt` at scale `Δ` against `(Δ : ℂ)⁻¹ * embedInt (galoisAutomorph g hg msg)`.

## Scope

* **Boundary regimes (`m = 0`, `k = 0`, `P = 1`)**: at `m = 0`, `Fin (2 ^ 0 / 2)` is
  empty, so all three games return `false` unconditionally (`succProbability = 0`) with modulus,
  scale, budget, and tail hypotheses guarded by `1 ≤ m →`. At `k = 0`, `B.Q = 1`, so
  `ZMod B.Q` is a `Subsingleton` and the switched ciphertext collapses identically regardless of
  secret, input-error, and key-error draws; all tail, sub-Gaussian, and support hypotheses carry
  `k ≠ 0 →` guards (on `ckksRNSHybridMulRescaleDecodeErrorGame`, `hnowrap` at `1 ≤ m` already
  forces `1 ≤ (2 ^ m) * (1 + 2 ^ m * B_s) / 2 < q' / 2`, so `q' ≥ 3`). On key-switching and
  rotation, `rnsHybridKSNoiseBound` is independent of `s` at `P = 1`, so the target-secret tail
  `hs` is guarded by `P ≠ 1 →` (dropped via `if P = 1 then 0 else δ_s`). On key-switching, `s₁Law`
  is completely unconstrained.
* **Derived instances and zero-proxy convention**: `NeZero B.Q` and `NeZero (B.Q * P)` are derived
  internally from `B.Q_ne_zero` and `[NeZero P]`. All three `_shift_eq_one` theorems omit `1 ≤ m`,
  deriving it from `r₀ : Fin (2 ^ m / 2)`. Sub-Gaussian parameters `σ_* : ℝ≥0` take no positivity
  guard; at `σ = 0`, Lean's division yields `exp 0 = 1`, giving the trivial tail `2` per coordinate.
* **Relation to sibling modules**: CKKS (`t = 1`) companion to
  `CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSHybridNoise` (BGV/BFV) and
  `CslibFrontier.Crypto.Computational.RLWE.CKKS.RNSNoise` (unscaled pure-RNS CKKS without `P`).
  Multi-digit `dnum` partitioning, pure-RNS `ModUp` base extension, variance-based analysis,
  RLWE/circular security, and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksRNSHybridKSDecodeErrorGame`: CKKS approximate decoding-error game for
  unscaled (`t = 1`) `rnsHybridKeySwitch`.
* `Cslib.Crypto.RLWE.CKKS.ckksRNSHybridMulRescaleDecodeErrorGame`: CKKS approximate decoding-error
  game for `tensorMul`, unscaled `rnsHybridRelin`, and `CKKS.rescale`.
* `Cslib.Crypto.RLWE.CKKS.ckksRNSHybridRotDecodeErrorGame`: CKKS approximate decoding-error game
  for unscaled `rnsHybridAutomorphKeySwitch` (`Odd g`).

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSHybridKSDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSHybridKSDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSHybridKSDecodeErrorGame_shift_eq_one`: union
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for key-switching.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_shift_eq_one`:
  four-tail union bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for
  mul+rescale.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSHybridRotDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSHybridRotDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSHybridRotDecodeErrorGame_shift_eq_one`: union
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for Galois rotation.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography --
  SAC 2016, Lecture Notes in Computer Science, pp. 423–442, Springer, 2017.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology -- EUROCRYPT 2018, Lecture Notes in
  Computer Science, pp. 360–384, Springer International Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  Springer, 2017, pp. 409–437.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237,
  Springer, 2012, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS 7417,
  Springer, 2012, pp. 850–867.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology -- CT-RSA 2019, Lecture Notes in Computer
  Science, pp. 83–105, Springer, 2019.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.ThresholdFHE Cslib.Negacyclic
open Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared Private Helpers -/

private theorem encrypt_add_shift {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (msg shift e : Negacyclic ℤ d) :
    CKKS.encrypt s a msg e = CKKS.encrypt s a (msg + shift) (e - shift) := by
  rw [CKKS.encrypt_eq, CKKS.encrypt_eq]
  congr 1
  simp only [map_add, map_sub]
  ring

private theorem negacyclic_eq_of_eq_one {d q : ℕ} (hq : q = 1) (x y : Negacyclic (ZMod q) d) :
    x = y := by
  subst hq
  exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

private theorem ciphertext_eq_of_eq_one {d q : ℕ} (hq : q = 1) (x y : Ciphertext d q) : x = y := by
  cases x
  cases y
  congr 1 <;> exact negacyclic_eq_of_eq_one hq _ _

private theorem decrypt_additive_err_le {m q B_e B_ks : ℕ} (hm : 1 ≤ m) {Δ B_msg : ℝ} (hΔ : 0 < Δ)
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q)
    (v_msg e_in q_err : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly (v_msg + (e_in - q_err)))
    (he : ∀ i, |e_in.coeffs i| ≤ (B_e : ℤ)) (hks : ∀ i, |q_err.coeffs i| ≤ (B_ks : ℤ))
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) v_msg r‖ ≤ B_msg)
    (hnowrap : B_msg + ((2 ^ m : ℕ) : ℝ) * ((B_e + B_ks : ℕ) : ℝ) < (q : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) Δ s ct r -
      (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) v_msg r‖ ≤
      (((2 ^ m : ℕ) : ℝ) * ((B_e + B_ks : ℕ) : ℝ)) / Δ := by
  let hd := pow_ne_zero m two_ne_zero
  have herr (idx : Fin (2 ^ m / 2)) :
      ‖embedInt hd (v_msg + (e_in - q_err)) idx - embedInt hd v_msg idx‖ ≤
        ((2 ^ m : ℕ) : ℝ) * ((B_e + B_ks : ℕ) : ℝ) := by
    rw [map_add, Pi.add_apply, add_sub_cancel_left]
    refine norm_embedInt_le hd (e_in - q_err) (B := ((B_e + B_ks : ℕ) : ℝ)) (fun i => ?_) idx
    have hi : |(e_in - q_err).coeffs i| ≤ ((B_e + B_ks : ℕ) : ℤ) := by
      simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
        (abs_sub _ _).trans (add_le_add (he i) (hks i))
    exact_mod_cast hi
  have hnw (i : Fin (2 ^ m)) : |((v_msg + (e_in - q_err)).coeffs i : ℝ)| < (q : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx hm (Δ := 1) zero_le_one _ _ hmsg
      (fun idx => by simpa only [Complex.ofReal_one, one_mul] using herr idx) i).trans_lt
      (by linarith)
  exact decrypt_approx_error_le hd hΔ s ct _ (fun idx => (Δ : ℂ)⁻¹ * embedInt hd v_msg idx) hph hnw
    (fun idx => by
      have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
      simpa only [← mul_assoc, mul_inv_cancel₀ hΔC, one_mul] using herr idx) r

private theorem shift_exceeds_of_close {m q : ℕ} {Δ E ε : ℝ}
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q)
    (v_m v_s : Negacyclic ℤ (2 ^ m)) (scale : ℂ) (r₀ : Fin (2 ^ m / 2))
    (hdec : ‖decrypt (pow_ne_zero m two_ne_zero) Δ s ct r₀ -
      (Δ : ℂ)⁻¹ * (scale * embedInt (pow_ne_zero m two_ne_zero) (v_m + v_s) r₀)‖ ≤ E / Δ)
    (hshift : ε + E / Δ <
      ‖(Δ : ℂ)⁻¹ * (scale * embedInt (pow_ne_zero m two_ne_zero) v_s r₀)‖) :
    ε < ‖decrypt (pow_ne_zero m two_ne_zero) Δ s ct r₀ -
      (Δ : ℂ)⁻¹ * (scale * embedInt (pow_ne_zero m two_ne_zero) v_m r₀)‖ := by
  have htri := norm_sub_le
    (decrypt (pow_ne_zero m two_ne_zero) Δ s ct r₀ -
      (Δ : ℂ)⁻¹ * (scale * embedInt (pow_ne_zero m two_ne_zero) v_m r₀))
    (decrypt (pow_ne_zero m two_ne_zero) Δ s ct r₀ -
      (Δ : ℂ)⁻¹ * (scale * embedInt (pow_ne_zero m two_ne_zero) (v_m + v_s) r₀))
  rw [sub_sub_sub_cancel_left] at htri
  rw [map_add, Pi.add_apply, mul_add, mul_add] at htri hdec
  rw [add_sub_cancel_left] at htri
  linarith

open Classical in
private theorem toOuterMeasure_bind_pure_empty {α β γ δ' ε' : Type*}
    (p₁ : PMF α) (p₂ : PMF β) (p₃ : PMF γ) (p₄ : PMF δ') (p₅ : PMF ε')
    {n : ℕ} (hn : n = 0) (f : α → β → γ → δ' → ε' → Fin n → Prop) :
    (p₁.bind fun a => p₂.bind fun b => p₃.bind fun c => p₄.bind fun d => p₅.bind fun e =>
      PMF.pure (decide (∃ r : Fin n, f a b c d e r))).toOuterMeasure {true} ≤ 0 :=
  PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
  PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
  PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists]
    exact fun r => (hn ▸ r).elim0

private theorem mapPoly_real_complex {d : ℕ} (p : Negacyclic ℤ d) :
    mapPoly Complex.ofRealHom (mapPoly (Int.castRingHom ℝ) p) =
      mapPoly (Int.castRingHom ℂ) p :=
  Negacyclic.ext (funext fun i => by simp [coeffs_mapPoly])

private theorem decrypt_mulRescale_err_le {m q q' B_s B₁ B₂ B_ks : ℕ} [NeZero q] (hm : 1 ≤ m)
    {Δ_out M₁ M₂ : ℝ} (hΔ : 0 < Δ_out) (s msg₁ msg₂ e₁ e₂ q_err : Negacyclic ℤ (2 ^ m))
    (ct_relin : Ciphertext (2 ^ m) q)
    (hph : ct_relin.phase (castPoly s) =
      castPoly ((msg₁ + e₁) * (msg₂ + e₂) - q_err))
    (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he₁ : ∀ i, |e₁.coeffs i| ≤ (B₁ : ℤ)) (he₂ : ∀ i, |e₂.coeffs i| ≤ (B₂ : ℤ))
    (hks : ∀ i, |q_err.coeffs i| ≤ (B_ks : ℤ))
    (hM₁ : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg₁ r‖ ≤ M₁)
    (hM₂ : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg₂ r‖ ≤ M₂)
    (hnowrap : ((q' : ℝ) / (q : ℝ)) * (M₁ * M₂) +
      (((q' : ℝ) / (q : ℝ)) * (M₁ * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        M₂ * (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) +
        (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * (B_ks : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)) < (q' : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) Δ_out (castPoly s) (CKKS.rescale q q' ct_relin) r -
      (Δ_out : ℂ)⁻¹ * ((((q' : ℝ) / (q : ℝ) : ℝ) : ℂ) *
        embedInt (pow_ne_zero m two_ne_zero) (msg₁ * msg₂) r)‖ ≤
      (((q' : ℝ) / (q : ℝ)) * (M₁ * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        M₂ * (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) +
        (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * (B_ks : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)) / Δ_out := by
  let hd := pow_ne_zero m two_ne_zero
  let ρ : ℝ := (q' : ℝ) / (q : ℝ)
  have hρ0 : 0 ≤ ρ := by positivity
  let ev (p : Negacyclic ℤ (2 ^ m)) := embedInt hd p
  let E_pre := M₁ * ((2 ^ m : ℕ) * B₂) + M₂ * ((2 ^ m : ℕ) * B₁) +
    ((2 ^ m : ℕ) * B₁) * ((2 ^ m : ℕ) * B₂) + (2 ^ m : ℕ) * (B_ks : ℝ)
  obtain ⟨v', e_rs, hv'_ph, hv'_eq, _, hrs_bd⟩ := rescale_phase_error_le (q' := q') hd s ct_relin
    ((msg₁ + e₁) * (msg₂ + e₂) - q_err) hph
  have hpre (j : Fin (2 ^ m / 2)) :
      ‖ev ((msg₁ + e₁) * (msg₂ + e₂) - q_err) j - ev (msg₁ * msg₂) j‖ ≤ E_pre := by
    have hsp : ev ((msg₁ + e₁) * (msg₂ + e₂) - q_err) j - ev (msg₁ * msg₂) j =
        ev msg₁ j * ev e₂ j + ev msg₂ j * ev e₁ j + ev e₁ j * ev e₂ j - ev q_err j := by
      simp only [ev, map_sub, map_mul, map_add, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
      ring
    rw [hsp]
    have h1 := norm_embedInt_le hd e₁ (B := (B₁ : ℝ)) (fun i => by exact_mod_cast he₁ i) j
    have h2 := norm_embedInt_le hd e₂ (B := (B₂ : ℝ)) (fun i => by exact_mod_cast he₂ i) j
    have hk := norm_embedInt_le hd q_err (B := (B_ks : ℝ)) (fun i => by exact_mod_cast hks i) j
    refine (norm_sub_le _ _).trans ((add_le_add_left
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _).trans ?_)
    rw [norm_mul, norm_mul, norm_mul]
    nlinarith [hM₁ j, hM₂ j, norm_nonneg (ev msg₁ j), norm_nonneg (ev msg₂ j),
      norm_nonneg (ev e₁ j), norm_nonneg (ev e₂ j)]
  have hs_sum : ∑ l : Fin (2 ^ m), |(s.coeffs l : ℝ)| ≤ ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ) :=
    (Finset.sum_le_sum fun l _ => by exact_mod_cast hs l : _ ≤ ∑ _ : Fin (2 ^ m), (B_s : ℝ))
      |>.trans_eq (by simp [nsmul_eq_mul])
  have herr (j : Fin (2 ^ m / 2)) : ‖ev v' j - (ρ : ℂ) * ev (msg₁ * msg₂) j‖ ≤
      ρ * E_pre + ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2) := by
    have hev : ev v' j - (ρ : ℂ) * ev (msg₁ * msg₂) j =
        (ρ : ℂ) * (ev ((msg₁ + e₁) * (msg₂ + e₂) - q_err) j - ev (msg₁ * msg₂) j) +
        canonicalEmbed (2 ^ m) hd (mapPoly Complex.ofRealHom e_rs) j := by
      have hc := congrArg (fun p => canonicalEmbed (2 ^ m) hd (mapPoly Complex.ofRealHom p) j)
        hv'_eq
      simp only [map_add, mapPoly_real_complex, Negacyclic.mapPoly_smul, canonicalEmbed_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe, ← embedInt_apply] at hc
      change embedInt hd v' j - _ = _
      rw [hc]
      ring
    rw [hev]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hrs_bd j).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add_right hs_sum 1) zero_le_two) (Nat.cast_nonneg _))))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0]
    exact mul_le_mul_of_nonneg_left (hpre j) hρ0
  have hBout j : ‖(ρ : ℂ) * ev (msg₁ * msg₂) j‖ ≤ ρ * (M₁ * M₂) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
      show ev (msg₁ * msg₂) j = ev msg₁ j * ev msg₂ j by simp only [ev, map_mul, Pi.mul_apply],
      norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hM₁ j) (hM₂ j) (norm_nonneg _)
      ((norm_nonneg _).trans (hM₁ j))) hρ0
  have hnw (i : Fin (2 ^ m)) : |(v'.coeffs i : ℝ)| < (q' : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx hm (Δ := 1) zero_le_one v' _ hBout
      (fun j => by simpa only [Complex.ofReal_one, one_mul] using herr j) i).trans_lt (by linarith)
  exact decrypt_approx_error_le hd hΔ (castPoly s) _ v'
    (fun j => (Δ_out : ℂ)⁻¹ * ((ρ : ℂ) * ev (msg₁ * msg₂) j)) hv'_ph hnw
    (fun j => by
      rw [← mul_assoc (Δ_out : ℂ), mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΔ.ne'), one_mul]
      exact herr j) r

open Classical in
private theorem toOuterMeasure_ksCore_le {k m B_s B_e B_ksk : ℕ} (B : RNSBasis k) (P : ℕ)
    [NeZero B.Q] [NeZero (B.Q * P)] (Δ : ℝ) (sLaw eLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (target : Fin (2 ^ m / 2) → ℂ) (shift : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ)
    (ctOf : Negacyclic ℤ (2 ^ m) → Negacyclic (ZMod B.Q) (2 ^ m) → Negacyclic ℤ (2 ^ m) →
      (Fin k → Negacyclic (ZMod (B.Q * P)) (2 ^ m)) → (Fin k → Negacyclic ℤ (2 ^ m)) →
      Ciphertext (2 ^ m) B.Q)
    (δ_s δ_e δ_ksk : ℝ≥0) (ev : Set Bool)
    (hs : k ≠ 0 → P ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : k ≠ 0 → eLaw.toOuterMeasure {e | ¬ ∀ i, |(e - shift).coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hksk : k ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s a_in e a_k e_k, (P ≠ 1 → ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (∀ i, |(e - shift).coeffs i| ≤ (B_e : ℤ)) → (∀ j i, |(e_k j).coeffs i| ≤ (B_ksk : ℤ)) →
      decide (∃ r : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly s)
          (ctOf s a_in e a_k e_k) r - target r‖) ∉ ev) :
    (sLaw.bind fun s => (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) (2 ^ m))).bind fun a_in =>
      eLaw.bind fun e =>
        (PMF.uniformOfFintype (Fin k → Negacyclic (ZMod (B.Q * P)) (2 ^ m))).bind fun a_k =>
          kskErrLaw.bind fun e_k => PMF.pure (decide (∃ r : Fin (2 ^ m / 2),
            ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly s)
              (ctOf s a_in e a_k e_k) r - target r‖))).toOuterMeasure ev ≤
      ((if k ≠ 0 then (if P = 1 then 0 else δ_s) + δ_e + δ_ksk else 0 : ℝ≥0) : ℝ≥0∞) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [ite_eq_right (not_not.mpr rfl)]
    have hQ1 : B.Q = 1 := by simp [RNSBasis.Q]
    refine PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in => PMF.toOuterMeasure_bind_le eLaw _ _ fun e =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_k => PMF.toOuterMeasure_bind_le kskErrLaw _ _
        fun e_k => ?_
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
    · exact bot_le
    · exact (congrArg₂ (fun s' c => decide (∃ r : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ s' c r - target r‖) ∉ ev)
        (negacyclic_eq_of_eq_one hQ1 _ _) (ciphertext_eq_of_eq_one hQ1 _ _)).mpr
        (hgood 0 a_in shift a_k 0 (fun _ => by simp) (by simp) (by simp))
  · rw [ite_eq_left hk0]
    simp only [add_assoc]
    exact toOuterMeasure_guard_bind_le sLaw _ (P = 1) (fun s => ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
        δ_s _ ev (hs hk0) fun s hs' =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      toOuterMeasure_bind_tail_le eLaw _ _ ev (he hk0) fun e he' =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_k =>
      (toOuterMeasure_bind_tail_le (err := 0) kskErrLaw _ _ ev (hksk hk0) fun e_k hk' => by
        rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
        · exact bot_le
        · exact hgood s a_in e a_k e_k hs' he' hk').trans_eq (by rw [add_zero])

/-! ### 2. RNS-CRT Hybrid Key-Switching (`s₁ → s₂`) -/

open Classical in
/-- Probabilistic CKKS approximate decoding-error game for unscaled (`t = 1`) RNS-CRT hybrid
key-switching `s₁ → s₂` over `ZMod B.Q`: outputs `true` iff some slot `r : Fin (2 ^ m / 2)` exceeds
`ε_out` from `(Δ : ℂ)⁻¹ * embedInt msg r`. -/
@[expose] noncomputable def ckksRNSHybridKSDecodeErrorGame {k m : ℕ} (B : RNSBasis k) (P : ℕ)
    [NeZero P] (Δ : ℝ)
    (s₁Law s₂Law eLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ) : Game := do
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  let s₁ ← s₁Law
  let s₂ ← s₂Law
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod B.Q) (2 ^ m))
  let e ← eLaw
  let a_ksk ← PMF.uniformOfFintype (Fin k → Negacyclic (ZMod (B.Q * P)) (2 ^ m))
  let e_ksk ← kskErrLaw
  let ksk := rnsHybridKSKEncrypt B 1 P s₁ s₂ a_ksk e_ksk
  let ct := CKKS.encrypt (castPoly s₁) a_in msg e
  let ct_out := rnsHybridKeySwitch B 1 P ksk ct
  pure (decide (∃ r : Fin (2 ^ m / 2),
    ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly s₂) ct_out r -
      (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) msg r‖))

private theorem toOuterMeasure_ksGame_le {k m B_s B_e B_ksk : ℕ} (B : RNSBasis k) (P : ℕ)
    [NeZero P] (Δ : ℝ) (s₁Law s₂Law eLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg shift : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ) (δ_s δ_e δ_ksk : ℝ≥0) (ev : Set Bool)
    (hs : k ≠ 0 → P ≠ 1 → s₂Law.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : k ≠ 0 → eLaw.toOuterMeasure {e | ¬ ∀ i, |(e - shift).coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hksk : k ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hgood : let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
      let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
      ∀ (s₁ s₂ : Negacyclic ℤ (2 ^ m)) (a_in : Negacyclic (ZMod B.Q) (2 ^ m))
        (e : Negacyclic ℤ (2 ^ m)) (a_ksk : Fin k → Negacyclic (ZMod (B.Q * P)) (2 ^ m))
        (e_ksk : Fin k → Negacyclic ℤ (2 ^ m)),
      (P ≠ 1 → ∀ i, |s₂.coeffs i| ≤ (B_s : ℤ)) →
      (∀ i, |(e - shift).coeffs i| ≤ (B_e : ℤ)) →
      (∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ)) →
      decide (∃ r : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly s₂)
          (rnsHybridKeySwitch B 1 P (rnsHybridKSKEncrypt B 1 P s₁ s₂ a_ksk e_ksk)
            (CKKS.encrypt (castPoly s₁) a_in msg e)) r -
          (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) msg r‖) ∉ ev) :
    (ckksRNSHybridKSDecodeErrorGame B P Δ s₁Law s₂Law eLaw kskErrLaw msg ε_out).toOuterMeasure ev ≤
      ((if k ≠ 0 then (if P = 1 then 0 else δ_s) + δ_e + δ_ksk else 0 : ℝ≥0) : ℝ≥0∞) := by
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  simp only [ckksRNSHybridKSDecodeErrorGame]
  exact PMF.toOuterMeasure_bind_le s₁Law _ _ fun s₁ =>
    toOuterMeasure_ksCore_le B P Δ s₂Law eLaw kskErrLaw
      (fun r => (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) msg r) shift ε_out
      (fun s₂ a_in e a_ksk e_ksk => rnsHybridKeySwitch B 1 P
        (rnsHybridKSKEncrypt B 1 P s₁ s₂ a_ksk e_ksk) (CKKS.encrypt (castPoly s₁) a_in msg e))
      δ_s δ_e δ_ksk ev hs he hksk (hgood s₁)

/-- Three-source tail union bound for CKKS RNS-CRT hybrid key-switching (`s₁ → s₂`). Charges `0` at
`m = 0` or `k = 0` (`B.Q = 1`), drops `δ_s` at `P = 1`, and leaves `s₁Law` unconstrained. -/
theorem succProbability_ckksRNSHybridKSDecodeErrorGame_le {k m B_s B_e B_ksk : ℕ}
    (B : RNSBasis k) (P : ℕ) [NeZero P] (Δ : ℝ) (hΔ : 1 ≤ m → 0 < Δ)
    (s₁Law s₂Law eLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic ℤ (2 ^ m)) {B_msg ε_out : ℝ}
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hnowrap : 1 ≤ m → B_msg + ((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ) < (B.Q : ℝ) / 2)
    (hε : 1 ≤ m → (((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ)) / Δ ≤ ε_out)
    (δ_s δ_e δ_ksk : ℝ≥0)
    (hs : 1 ≤ m → k ≠ 0 → P ≠ 1 → s₂Law.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : 1 ≤ m → k ≠ 0 → eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hksk : 1 ≤ m → k ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (ckksRNSHybridKSDecodeErrorGame B P Δ s₁Law s₂Law eLaw kskErrLaw msg ε_out).succProbability ≤
      if 1 ≤ m ∧ k ≠ 0 then (if P = 1 then 0 else δ_s) + δ_e + δ_ksk else 0 := by
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ite_eq_right (fun h => absurd h.1 (by decide))]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [ckksRNSHybridKSDecodeErrorGame]
    exact PMF.toOuterMeasure_bind_le s₁Law _ _ fun _ =>
      toOuterMeasure_bind_pure_empty _ _ _ _ _ (rfl : 2 ^ 0 / 2 = 0) _
  · simp only [Nat.succ_le_of_lt hm, true_and]
    refine Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_ksGame_le B P Δ s₁Law s₂Law eLaw kskErrLaw msg 0 ε_out δ_s δ_e δ_ksk {true}
        (hs hm) (fun hk0 => by simpa only [sub_zero] using he hm hk0) (hksk hm)
        fun s₁ s₂ a_in e a_ksk e_ksk hs₂ he' hk' => ?_
    obtain ⟨q_err, hph, hbd⟩ := phase_rnsHybridKeySwitch_noise_le B 1 P (NeZero.pos P)
      (Nat.coprime_one_left P) _ (CKKS.encrypt (castPoly s₁) a_in msg e) s₁ s₂ e_ksk
      (isRNSHybridKSK_rnsHybridKSKEncrypt B 1 P s₁ s₂ a_ksk e_ksk) hk'
    have hbd' : ∀ i, |q_err.coeffs i| ≤
        ((rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℤ) := fun i =>
      (hbd i).trans (Int.ofNat_le.mpr (rnsHybridKSNoiseBound_sum_le B s₂ fun h2 => hs₂ (by omega)))
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
    intro r
    exact (decrypt_additive_err_le hm (hΔ hm) (castPoly s₂) _ msg e q_err
      (by rw [hph, CKKS.phase_encrypt, Nat.cast_one, one_smul, ← map_sub, add_sub_assoc])
      (by simpa only [sub_zero] using he') hbd' hmsg (hnowrap hm) r).trans (hε hm)

/-- Independent sub-Gaussian tail specialization of
`succProbability_ckksRNSHybridKSDecodeErrorGame_le`. -/
theorem succProbability_ckksRNSHybridKSDecodeErrorGame_le_of_subgaussian
    {k m B_s B_e B_ksk : ℕ} {Ω_s Ω_e Ω_k : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_k] [MeasurableSpace Ω_k] [MeasurableSingletonClass Ω_k]
    (B : RNSBasis k) (P : ℕ) [NeZero P] (Δ : ℝ) (hΔ : 1 ≤ m → 0 < Δ)
    (s₁Law : PMF (Negacyclic ℤ (2 ^ m)))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_e : Fin (2 ^ m) → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (μ_k : Fin k × Fin (2 ^ m) → PMF Ω_k) (val_k : Ω_k → ℤ) (σ_k : ℝ≥0)
    (msg : Negacyclic ℤ (2 ^ m)) {B_msg ε_out : ℝ}
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hnowrap : 1 ≤ m → B_msg + ((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ) < (B.Q : ℝ) / 2)
    (hε : 1 ≤ m → (((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ)) / Δ ≤ ε_out)
    (hsub_s : 1 ≤ m → k ≠ 0 → P ≠ 1 →
      ∀ r, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (hsub_e : 1 ≤ m → k ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e r).toMeasure)
    (hsub_k : 1 ≤ m → k ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_k x : ℝ)) (σ_k ^ 2) (μ_k p).toMeasure) :
    (ckksRNSHybridKSDecodeErrorGame B P Δ s₁Law
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun r => val_e (ω r))
      ((Probability.PMF.pi μ_k).map fun ω j => Negacyclic.ofCoeffs fun r => val_k (ω (j, r)))
      msg ε_out).succProbability ≤
      if 1 ≤ m ∧ k ≠ 0 then
        (if P = 1 then 0 else Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((k * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_k : ℝ) ^ 2))))
      else 0 :=
  succProbability_ckksRNSHybridKSDecodeErrorGame_le B P Δ hΔ s₁Law _ _ _ msg hmsg hnowrap hε _ _ _
    (fun hm hk hp => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hm hk hp))
    (fun hm hk => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hm hk))
    (fun hm hk => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin k) μ_k val_k σ_k B_ksk (hsub_k hm hk))

/-- Exact `= 1` noise-shift sharpness for CKKS RNS-CRT hybrid key-switching: shifting `eLaw` by
`shift` exceeding `ε_out + E_out / Δ` at slot `r₀` forces failure probability `1`. Derives `1 ≤ m`
from `r₀`. -/
theorem succProbability_ckksRNSHybridKSDecodeErrorGame_shift_eq_one {k m B_s B_e B_ksk : ℕ}
    (B : RNSBasis k) (P : ℕ) [NeZero P] (Δ : ℝ) (hΔ : 0 < Δ)
    (s₁Law s₂Law eLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2)) {B_msg ε_out : ℝ}
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) (msg + shift) r‖ ≤ B_msg)
    (hnowrap : B_msg + ((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ) < (B.Q : ℝ) / 2)
    (hshift : ε_out + (((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ)) / Δ <
      ‖(Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift r₀‖)
    (hs_supp : k ≠ 0 → P ≠ 1 → ∀ s ∈ s₂Law.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he_supp : k ≠ 0 → ∀ e ∈ eLaw.support, ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hksk_supp : k ≠ 0 → ∀ e ∈ kskErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (ckksRNSHybridKSDecodeErrorGame B P Δ s₁Law s₂Law (eLaw.map fun e => e + shift) kskErrLaw msg
      ε_out).succProbability = 1 := by
  have hm := one_le_of_fin_half r₀
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (toOuterMeasure_ksGame_le B P Δ s₁Law s₂Law _ kskErrLaw msg shift ε_out 0 0 0 {false}
      (fun hk hp => toOuterMeasure_bad_le_zero_of_supp (hs_supp hk hp))
      (fun hk => toOuterMeasure_shift_le_zero eLaw shift (he_supp hk))
      (fun hk => toOuterMeasure_bad_le_zero_of_supp (hksk_supp hk))
      fun s₁ s₂ a_in e a_ksk e_ksk hs₂ he' hk' => ?_).trans (by simp)
  obtain ⟨q_err, hph, hbd⟩ := phase_rnsHybridKeySwitch_noise_le B 1 P (NeZero.pos P)
    (Nat.coprime_one_left P) _ (CKKS.encrypt (castPoly s₁) a_in (msg + shift) (e - shift)) s₁ s₂
    e_ksk (isRNSHybridKSK_rnsHybridKSKEncrypt B 1 P s₁ s₂ a_ksk e_ksk) hk'
  have hdec := decrypt_additive_err_le hm hΔ (castPoly s₂) _ (msg + shift) (e - shift) q_err
    (by rw [hph, CKKS.phase_encrypt, Nat.cast_one, one_smul, ← map_sub, add_sub_assoc]) he'
    (fun i => (hbd i).trans (Int.ofNat_le.mpr
      (rnsHybridKSNoiseBound_sum_le B s₂ fun h2 => hs₂ (by omega))))
    hmsg hnowrap r₀
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, encrypt_add_shift _ _ msg
    shift e]
  exact ⟨r₀, by
    simpa only [one_mul] using shift_exceeds_of_close (castPoly s₂) _ msg shift 1 r₀
      (by simpa only [one_mul] using hdec) (by simpa only [one_mul] using hshift)⟩

/-! ### 3. Relinearized Multiplication and Rescaling -/

open Classical in
/-- Probabilistic CKKS approximate decoding-error game for `tensorMul`, unscaled (`t = 1`)
RNS-CRT hybrid relinearization `rnsHybridRelin B 1 P`, and `CKKS.rescale B.Q q'`. -/
@[expose] noncomputable def ckksRNSHybridMulRescaleDecodeErrorGame {k m : ℕ} (B : RNSBasis k)
    (P q' : ℕ) [NeZero P] (Δ_out : ℝ)
    (sLaw e₁Law e₂Law : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg₁ msg₂ : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ) : Game := do
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  let s ← sLaw
  let a₁ ← PMF.uniformOfFintype (Negacyclic (ZMod B.Q) (2 ^ m))
  let e₁ ← e₁Law
  let a₂ ← PMF.uniformOfFintype (Negacyclic (ZMod B.Q) (2 ^ m))
  let e₂ ← e₂Law
  let a_rlk ← PMF.uniformOfFintype (Fin k → Negacyclic (ZMod (B.Q * P)) (2 ^ m))
  let e_rlk ← rlkErrLaw
  let rlk := rnsHybridKSKEncrypt B 1 P (s ^ 2) s a_rlk e_rlk
  let ct₁ := CKKS.encrypt (castPoly s) a₁ msg₁ e₁
  let ct₂ := CKKS.encrypt (castPoly s) a₂ msg₂ e₂
  let ct_out := CKKS.rescale B.Q q' (rnsHybridRelin B 1 P rlk (tensorMul ct₁ ct₂))
  pure (decide (∃ r : Fin (2 ^ m / 2),
    ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_out (castPoly s) ct_out r -
      (Δ_out : ℂ)⁻¹ * ((((q' : ℝ) / (B.Q : ℝ) : ℝ) : ℂ) *
        embedInt (pow_ne_zero m two_ne_zero) (msg₁ * msg₂) r)‖))

private theorem toOuterMeasure_mulGame_le {k m B_s B₁ B₂ B_rlk : ℕ} (B : RNSBasis k) (P q' : ℕ)
    [NeZero P] (Δ_out : ℝ) (sLaw e₁Law e₂Law : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg₁ msg₂ shift₁ : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ) (δ_s δ₁ δ₂ δ_rlk : ℝ≥0)
    (ev : Set Bool)
    (hs : k ≠ 0 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he₁ : k ≠ 0 → e₁Law.toOuterMeasure {e | ¬ ∀ i, |(e - shift₁).coeffs i| ≤ (B₁ : ℤ)} ≤ δ₁)
    (he₂ : k ≠ 0 → e₂Law.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hrlk : k ≠ 0 →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_rlk : ℤ)} ≤ δ_rlk)
    (hgood : let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
      let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
      ∀ (s : Negacyclic ℤ (2 ^ m)) (a₁ : Negacyclic (ZMod B.Q) (2 ^ m))
        (e₁ : Negacyclic ℤ (2 ^ m)) (a₂ : Negacyclic (ZMod B.Q) (2 ^ m))
        (e₂ : Negacyclic ℤ (2 ^ m)) (a_rlk : Fin k → Negacyclic (ZMod (B.Q * P)) (2 ^ m))
        (e_rlk : Fin k → Negacyclic ℤ (2 ^ m)),
      (∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (∀ i, |(e₁ - shift₁).coeffs i| ≤ (B₁ : ℤ)) →
      (∀ i, |e₂.coeffs i| ≤ (B₂ : ℤ)) →
      (∀ j i, |(e_rlk j).coeffs i| ≤ (B_rlk : ℤ)) →
      decide (∃ r : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_out (castPoly s)
          (CKKS.rescale B.Q q' (rnsHybridRelin B 1 P (rnsHybridKSKEncrypt B 1 P (s ^ 2) s a_rlk
            e_rlk) (tensorMul (CKKS.encrypt (castPoly s) a₁ msg₁ e₁)
              (CKKS.encrypt (castPoly s) a₂ msg₂ e₂)))) r -
          (Δ_out : ℂ)⁻¹ * ((((q' : ℝ) / (B.Q : ℝ) : ℝ) : ℂ) *
            embedInt (pow_ne_zero m two_ne_zero) (msg₁ * msg₂) r)‖) ∉ ev) :
    (ckksRNSHybridMulRescaleDecodeErrorGame B P q' Δ_out sLaw e₁Law e₂Law rlkErrLaw msg₁ msg₂
      ε_out).toOuterMeasure ev ≤
      ((if k ≠ 0 then δ_s + δ₁ + δ₂ + δ_rlk else 0 : ℝ≥0) : ℝ≥0∞) := by
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  simp only [ckksRNSHybridMulRescaleDecodeErrorGame]
  by_cases hk : k ≠ 0
  · rw [ite_eq_left hk]
    simp only [add_assoc]
    exact toOuterMeasure_bind_tail_le sLaw _ _ ev (hs hk) fun s hs' =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      toOuterMeasure_bind_tail_le e₁Law _ _ ev (he₁ hk) fun e₁ he₁' =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
      toOuterMeasure_bind_tail_le e₂Law _ _ ev (he₂ hk) fun e₂ he₂' =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_rlk =>
      (toOuterMeasure_bind_tail_le (err := 0) rlkErrLaw _ _ ev (hrlk hk)
        fun e_rlk hr' => by
          change (PMF.pure _).toOuterMeasure ev ≤ 0
          rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
          exact hgood s a₁ e₁ a₂ e₂ a_rlk e_rlk hs' he₁' he₂' hr').trans_eq (by rw [add_zero])
  · rw [ite_eq_right hk]
    refine PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁ => PMF.toOuterMeasure_bind_le e₁Law _ _ fun e₁ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₂ => PMF.toOuterMeasure_bind_le e₂Law _ _ fun e₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_rlk =>
      PMF.toOuterMeasure_bind_le rlkErrLaw _ _ fun e_rlk => ?_
    change (PMF.pure _).toOuterMeasure ev ≤ 0
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
    have hg := hgood 0 a₁ shift₁ a₂ 0 a_rlk 0 (by simp) (by simp) (by simp) (by simp)
    obtain rfl : k = 0 := not_not.mp hk
    have hQ1 : B.Q = 1 := by simp [RNSBasis.Q]
    have hcr (c : Ciphertext (2 ^ m) B.Q) := ciphertext_eq_of_eq_one hQ1 c ⟨0, 0⟩
    have hres0 : CKKS.rescale B.Q q' (⟨0, 0⟩ : Ciphertext (2 ^ m) B.Q) = ⟨0, 0⟩ := by
      rcases h : CKKS.rescale B.Q q' (⟨0, 0⟩ : Ciphertext (2 ^ m) B.Q) with ⟨mk, bd⟩
      exact congrArg₂ Ciphertext.mk
        (Negacyclic.ext (funext fun i => by
          simpa [ZMod.modulusSwitch] using congrArg (fun c => c.mask.coeffs i) h.symm))
        (Negacyclic.ext (funext fun i => by
          simpa [ZMod.modulusSwitch] using congrArg (fun c => c.body.coeffs i) h.symm))
    have hph : ∀ s' : Negacyclic (ZMod q') (2 ^ m),
        decrypt (pow_ne_zero m two_ne_zero) Δ_out s' (⟨0, 0⟩ : Ciphertext (2 ^ m) q') =
          decrypt (pow_ne_zero m two_ne_zero) Δ_out (castPoly 0) (⟨0, 0⟩ : Ciphertext (2 ^ m) q')
        := fun s' => funext fun r => by simp [decrypt_apply, Ciphertext.phase]
    have hrel₁ := hcr (rnsHybridRelin B 1 P (rnsHybridKSKEncrypt B 1 P (0 ^ 2) 0 a_rlk 0)
      (tensorMul (CKKS.encrypt (castPoly 0) a₁ msg₁ shift₁)
        (CKKS.encrypt (castPoly 0) a₂ msg₂ 0)))
    have hrel₂ := hcr (rnsHybridRelin B 1 P (rnsHybridKSKEncrypt B 1 P (s ^ 2) s a_rlk e_rlk)
      (tensorMul (CKKS.encrypt (castPoly s) a₁ msg₁ e₁) (CKKS.encrypt (castPoly s) a₂ msg₂ e₂)))
    exact (congrArg (fun d' : Fin (2 ^ m / 2) → ℂ => decide (∃ r : Fin (2 ^ m / 2),
      ε_out < ‖d' r - (Δ_out : ℂ)⁻¹ * ((((q' : ℝ) / (B.Q : ℝ) : ℝ) : ℂ) *
        embedInt (pow_ne_zero m two_ne_zero) (msg₁ * msg₂) r)‖) ∉ ev)
      (by rw [hrel₁, hrel₂, hres0, hph])).mpr hg

/-- Four-source tail union bound for CKKS `tensorMul`, unscaled RNS-CRT hybrid relinearization, and
`CKKS.rescale B.Q q'`. Charges `0` at `m = 0` or `k = 0` (`B.Q = 1`). -/
theorem succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_le {k m B_s B₁ B₂ B_rlk : ℕ}
    (B : RNSBasis k) (P q' : ℕ) [NeZero P] (Δ_out : ℝ) (hΔ : 1 ≤ m → 0 < Δ_out)
    (sLaw e₁Law e₂Law : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg₁ msg₂ : Negacyclic ℤ (2 ^ m)) {M₁ M₂ ε_out : ℝ}
    (hM₁ : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg₁ r‖ ≤ M₁)
    (hM₂ : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg₂ r‖ ≤ M₂)
    (hnowrap : 1 ≤ m → ((q' : ℝ) / (B.Q : ℝ)) * (M₁ * M₂) +
      (((q' : ℝ) / (B.Q : ℝ)) * (M₁ * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        M₂ * (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) +
        (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) *
          (rnsHybridKSNoiseBound B (2 ^ m) P B_rlk (2 ^ m * B_s) : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)) < (q' : ℝ) / 2)
    (hε : 1 ≤ m →
      (((q' : ℝ) / (B.Q : ℝ)) * (M₁ * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        M₂ * (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) +
        (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) *
          (rnsHybridKSNoiseBound B (2 ^ m) P B_rlk (2 ^ m * B_s) : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)) / Δ_out ≤ ε_out)
    (δ_s δ₁ δ₂ δ_rlk : ℝ≥0)
    (hs : 1 ≤ m → k ≠ 0 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he₁ : 1 ≤ m → k ≠ 0 → e₁Law.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B₁ : ℤ)} ≤ δ₁)
    (he₂ : 1 ≤ m → k ≠ 0 → e₂Law.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hrlk : 1 ≤ m → k ≠ 0 →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_rlk : ℤ)} ≤ δ_rlk) :
    (ckksRNSHybridMulRescaleDecodeErrorGame B P q' Δ_out sLaw e₁Law e₂Law rlkErrLaw msg₁ msg₂
      ε_out).succProbability ≤
      if 1 ≤ m ∧ k ≠ 0 then δ_s + δ₁ + δ₂ + δ_rlk else 0 := by
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ite_eq_right (fun h => absurd h.1 (by decide))]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [ckksRNSHybridMulRescaleDecodeErrorGame]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      toOuterMeasure_bind_pure_empty _ _ _ _ _ (rfl : 2 ^ 0 / 2 = 0) _
  · simp only [Nat.succ_le_of_lt hm, true_and]
    refine Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_mulGame_le B P q' Δ_out sLaw e₁Law e₂Law rlkErrLaw msg₁ msg₂ 0 ε_out δ_s δ₁ δ₂
        δ_rlk {true} (hs hm) (fun hk => by simpa only [sub_zero] using he₁ hm hk) (he₂ hm)
        (hrlk hm) fun s a₁ e₁ a₂ e₂ a_rlk e_rlk hs' he₁' he₂' hr' => ?_
    obtain ⟨q_err, hph, hbd⟩ := phase_rnsHybridRelin_noise_le B 1 P (NeZero.pos P)
      (Nat.coprime_one_left P) _ (tensorMul (CKKS.encrypt (castPoly s) a₁ msg₁ e₁)
        (CKKS.encrypt (castPoly s) a₂ msg₂ e₂)) s e_rlk
      (isRNSHybridKSK_rnsHybridKSKEncrypt B 1 P (s ^ 2) s a_rlk e_rlk) hr'
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
    intro r
    exact (decrypt_mulRescale_err_le hm (hΔ hm) s msg₁ msg₂ e₁ e₂ q_err _
      (by rw [hph, phase_tensorMul, CKKS.phase_encrypt, CKKS.phase_encrypt, Nat.cast_one, one_smul,
        ← map_mul, ← map_sub]) hs' (by simpa only [sub_zero] using he₁') he₂'
      (fun i => (hbd i).trans (Int.ofNat_le.mpr (rnsHybridKSNoiseBound_sum_le B s fun _ => hs')))
      hM₁ hM₂ (hnowrap hm) r).trans (hε hm)

/-- Independent sub-Gaussian tail specialization of
`succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_le`. -/
theorem succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_le_of_subgaussian
    {k m B_s B₁ B₂ B_rlk : ℕ} {Ω_s Ω₁ Ω₂ Ω_r : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    (B : RNSBasis k) (P q' : ℕ) [NeZero P] (Δ_out : ℝ) (hΔ : 1 ≤ m → 0 < Δ_out)
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ₁ : Fin (2 ^ m) → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (μ₂ : Fin (2 ^ m) → PMF Ω₂) (val₂ : Ω₂ → ℤ) (σ₂ : ℝ≥0)
    (μ_r : Fin k × Fin (2 ^ m) → PMF Ω_r) (val_r : Ω_r → ℤ) (σ_r : ℝ≥0)
    (msg₁ msg₂ : Negacyclic ℤ (2 ^ m)) {M₁ M₂ ε_out : ℝ}
    (hM₁ : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg₁ r‖ ≤ M₁)
    (hM₂ : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg₂ r‖ ≤ M₂)
    (hnowrap : 1 ≤ m → ((q' : ℝ) / (B.Q : ℝ)) * (M₁ * M₂) +
      (((q' : ℝ) / (B.Q : ℝ)) * (M₁ * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        M₂ * (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) +
        (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) *
          (rnsHybridKSNoiseBound B (2 ^ m) P B_rlk (2 ^ m * B_s) : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)) < (q' : ℝ) / 2)
    (hε : 1 ≤ m →
      (((q' : ℝ) / (B.Q : ℝ)) * (M₁ * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        M₂ * (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) +
        (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) *
          (rnsHybridKSNoiseBound B (2 ^ m) P B_rlk (2 ^ m * B_s) : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)) / Δ_out ≤ ε_out)
    (hsub_s : 1 ≤ m → k ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (hsub₁ : 1 ≤ m → k ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ r).toMeasure)
    (hsub₂ : 1 ≤ m → k ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ r).toMeasure)
    (hsub_r : 1 ≤ m → k ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r p).toMeasure) :
    (ckksRNSHybridMulRescaleDecodeErrorGame B P q' Δ_out
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun r => val₁ (ω r))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun r => val₂ (ω r))
      ((Probability.PMF.pi μ_r).map fun ω j => Negacyclic.ofCoeffs fun r => val_r (ω (j, r)))
      msg₁ msg₂ ε_out).succProbability ≤
      if 1 ≤ m ∧ k ≠ 0 then
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) +
        Real.toNNReal (((k * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_rlk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2))))
      else 0 :=
  succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_le B P q' Δ_out hΔ _ _ _ _ msg₁ msg₂
    hM₁ hM₂ hnowrap hε _ _ _ _
    (fun hm hk => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hm hk))
    (fun hm hk => toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ (hsub₁ hm hk))
    (fun hm hk => toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ (hsub₂ hm hk))
    (fun hm hk => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin k) μ_r val_r σ_r B_rlk (hsub_r hm hk))

/-- Exact `= 1` noise-shift sharpness for CKKS mul+rescale with RNS-CRT hybrid relinearization:
shifting `e₁Law` by `shift₁` forces failure probability `1` when the scaled product
`shift₁ * msg₂` exceeds `ε_out + E_out / Δ_out` at slot `r₀`. Derives `1 ≤ m` from `r₀`. -/
theorem succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_shift_eq_one
    {k m B_s B₁ B₂ B_rlk : ℕ} (B : RNSBasis k) (P q' : ℕ) [NeZero P] (Δ_out : ℝ) (hΔ : 0 < Δ_out)
    (sLaw e₁Law e₂Law : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg₁ msg₂ shift₁ : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2)) {M₁ M₂ ε_out : ℝ}
    (hM₁ : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) (msg₁ + shift₁) r‖ ≤ M₁)
    (hM₂ : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg₂ r‖ ≤ M₂)
    (hnowrap : ((q' : ℝ) / (B.Q : ℝ)) * (M₁ * M₂) +
      (((q' : ℝ) / (B.Q : ℝ)) * (M₁ * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        M₂ * (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) +
        (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) *
          (rnsHybridKSNoiseBound B (2 ^ m) P B_rlk (2 ^ m * B_s) : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)) < (q' : ℝ) / 2)
    (hshift : ε_out +
      (((q' : ℝ) / (B.Q : ℝ)) * (M₁ * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        M₂ * (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) +
        (((2 ^ m : ℕ) : ℝ) * (B₁ : ℝ)) * (((2 ^ m : ℕ) : ℝ) * (B₂ : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) *
          (rnsHybridKSNoiseBound B (2 ^ m) P B_rlk (2 ^ m * B_s) : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)) / Δ_out <
      ‖(Δ_out : ℂ)⁻¹ * ((((q' : ℝ) / (B.Q : ℝ) : ℝ) : ℂ) *
        embedInt (pow_ne_zero m two_ne_zero) (shift₁ * msg₂) r₀)‖)
    (hs_supp : k ≠ 0 → ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he₁_supp : k ≠ 0 → ∀ e ∈ e₁Law.support, ∀ i, |e.coeffs i| ≤ (B₁ : ℤ))
    (he₂_supp : k ≠ 0 → ∀ e ∈ e₂Law.support, ∀ i, |e.coeffs i| ≤ (B₂ : ℤ))
    (hrlk_supp : k ≠ 0 → ∀ e ∈ rlkErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_rlk : ℤ)) :
    (ckksRNSHybridMulRescaleDecodeErrorGame B P q' Δ_out sLaw (e₁Law.map fun e => e + shift₁)
      e₂Law rlkErrLaw msg₁ msg₂ ε_out).succProbability = 1 := by
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have hm := one_le_of_fin_half r₀
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (toOuterMeasure_mulGame_le B P q' Δ_out sLaw _ e₂Law rlkErrLaw msg₁ msg₂ shift₁ ε_out 0 0 0 0
      {false} (fun hk => toOuterMeasure_bad_le_zero_of_supp (hs_supp hk))
      (fun hk => toOuterMeasure_shift_le_zero e₁Law shift₁ (he₁_supp hk))
      (fun hk => toOuterMeasure_bad_le_zero_of_supp (he₂_supp hk))
      (fun hk => toOuterMeasure_bad_le_zero_of_supp (hrlk_supp hk))
      fun s a₁ e₁ a₂ e₂ a_rlk e_rlk hs' he₁' he₂' hr' => ?_).trans (by simp)
  obtain ⟨q_err, hph, hbd⟩ := phase_rnsHybridRelin_noise_le B 1 P (NeZero.pos P)
    (Nat.coprime_one_left P) _ (tensorMul (CKKS.encrypt (castPoly s) a₁ (msg₁ + shift₁)
      (e₁ - shift₁)) (CKKS.encrypt (castPoly s) a₂ msg₂ e₂)) s e_rlk
    (isRNSHybridKSK_rnsHybridKSKEncrypt B 1 P (s ^ 2) s a_rlk e_rlk) hr'
  have hdec := decrypt_mulRescale_err_le hm hΔ s (msg₁ + shift₁) msg₂ (e₁ - shift₁) e₂ q_err _
    (by rw [hph, phase_tensorMul, CKKS.phase_encrypt, CKKS.phase_encrypt, Nat.cast_one, one_smul,
      ← map_mul, ← map_sub]) hs' he₁' he₂'
    (fun i => (hbd i).trans (Int.ofNat_le.mpr (rnsHybridKSNoiseBound_sum_le B s fun _ => hs')))
    hM₁ hM₂ hnowrap r₀
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, encrypt_add_shift _ _ msg₁
    shift₁ e₁]
  rw [add_mul] at hdec
  exact ⟨r₀, shift_exceeds_of_close (castPoly s) _ (msg₁ * msg₂) (shift₁ * msg₂) _ r₀ hdec hshift⟩

/-! ### 4. Galois Rotation Key-Switching (`τ_g(s) → s`, `Odd g`) -/

open Classical in
/-- Probabilistic CKKS approximate decoding-error game for unscaled (`t = 1`) RNS-CRT hybrid
Galois automorphism key-switching `rnsHybridAutomorphKeySwitch B 1 P g hg` (`Odd g`). -/
@[expose] noncomputable def ckksRNSHybridRotDecodeErrorGame {k m : ℕ} (B : RNSBasis k) (P g : ℕ)
    [NeZero P] (hg : Odd g) (Δ : ℝ)
    (sLaw eLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autkErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ) : Game := do
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  let s ← sLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod B.Q) (2 ^ m))
  let e ← eLaw
  let a_autk ← PMF.uniformOfFintype (Fin k → Negacyclic (ZMod (B.Q * P)) (2 ^ m))
  let e_autk ← autkErrLaw
  let autk := rnsHybridKSKEncrypt B 1 P (galoisAutomorph g hg s) s a_autk e_autk
  let ct := CKKS.encrypt (castPoly s) a_in msg e
  let ct_out := rnsHybridAutomorphKeySwitch B 1 P g hg autk ct
  pure (decide (∃ r : Fin (2 ^ m / 2),
    ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly s) ct_out r -
      (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) (galoisAutomorph g hg msg) r‖))

private theorem toOuterMeasure_rotGame_le {k m B_s B_e B_ksk : ℕ} (B : RNSBasis k) (P g : ℕ)
    [NeZero P] (hg : Odd g) (Δ : ℝ) (sLaw eLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autkErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg shift : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ) (δ_s δ_e δ_autk : ℝ≥0) (ev : Set Bool)
    (hs : k ≠ 0 → P ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : k ≠ 0 → eLaw.toOuterMeasure {e | ¬ ∀ i, |(e - shift).coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hautk : k ≠ 0 →
      autkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_autk)
    (hgood : let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
      let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
      ∀ (s : Negacyclic ℤ (2 ^ m)) (a_in : Negacyclic (ZMod B.Q) (2 ^ m))
        (e : Negacyclic ℤ (2 ^ m)) (a_autk : Fin k → Negacyclic (ZMod (B.Q * P)) (2 ^ m))
        (e_autk : Fin k → Negacyclic ℤ (2 ^ m)),
      (P ≠ 1 → ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (∀ i, |(e - shift).coeffs i| ≤ (B_e : ℤ)) →
      (∀ j i, |(e_autk j).coeffs i| ≤ (B_ksk : ℤ)) →
      decide (∃ r : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly s)
          (rnsHybridAutomorphKeySwitch B 1 P g hg
            (rnsHybridKSKEncrypt B 1 P (galoisAutomorph g hg s) s a_autk e_autk)
            (CKKS.encrypt (castPoly s) a_in msg e)) r -
          (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) (galoisAutomorph g hg msg) r‖) ∉ ev) :
    (ckksRNSHybridRotDecodeErrorGame B P g hg Δ sLaw eLaw autkErrLaw msg ε_out).toOuterMeasure ev ≤
      ((if k ≠ 0 then (if P = 1 then 0 else δ_s) + δ_e + δ_autk else 0 : ℝ≥0) : ℝ≥0∞) := by
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  simp only [ckksRNSHybridRotDecodeErrorGame]
  exact toOuterMeasure_ksCore_le B P Δ sLaw eLaw autkErrLaw
    (fun r => (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) (galoisAutomorph g hg msg) r)
    shift ε_out
    (fun s a_in e a_autk e_autk => rnsHybridAutomorphKeySwitch B 1 P g hg
      (rnsHybridKSKEncrypt B 1 P (galoisAutomorph g hg s) s a_autk e_autk)
      (CKKS.encrypt (castPoly s) a_in msg e))
    δ_s δ_e δ_autk ev hs he hautk hgood

/-- Three-source tail union bound for CKKS RNS-CRT hybrid Galois rotation (`Odd g`, automatically
coprime to `2 ^ m`). Charges `0` at `m = 0` or `k = 0` (`B.Q = 1`), and drops `δ_s` at `P = 1`. -/
theorem succProbability_ckksRNSHybridRotDecodeErrorGame_le {k m B_s B_e B_ksk : ℕ}
    (B : RNSBasis k) (P g : ℕ) [NeZero P] (hg : Odd g) (Δ : ℝ) (hΔ : 1 ≤ m → 0 < Δ)
    (sLaw eLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autkErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic ℤ (2 ^ m)) {B_msg ε_out : ℝ}
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) (galoisAutomorph g hg msg) r‖ ≤ B_msg)
    (hnowrap : 1 ≤ m → B_msg + ((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ) < (B.Q : ℝ) / 2)
    (hε : 1 ≤ m → (((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ)) / Δ ≤ ε_out)
    (δ_s δ_e δ_autk : ℝ≥0)
    (hs : 1 ≤ m → k ≠ 0 → P ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : 1 ≤ m → k ≠ 0 → eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hautk : 1 ≤ m → k ≠ 0 →
      autkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_autk) :
    (ckksRNSHybridRotDecodeErrorGame B P g hg Δ sLaw eLaw autkErrLaw msg ε_out).succProbability ≤
      if 1 ≤ m ∧ k ≠ 0 then (if P = 1 then 0 else δ_s) + δ_e + δ_autk else 0 := by
  let _ : NeZero B.Q := ⟨B.Q_ne_zero⟩
  let _ : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ite_eq_right (fun h => absurd h.1 (by decide))]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [ckksRNSHybridRotDecodeErrorGame]
    exact toOuterMeasure_bind_pure_empty _ _ _ _ _ (rfl : 2 ^ 0 / 2 = 0) _
  · simp only [Nat.succ_le_of_lt hm, true_and]
    have hcop : Nat.Coprime g (2 ^ m) := hg.coprime_two_right.pow_right m
    refine Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_rotGame_le B P g hg Δ sLaw eLaw autkErrLaw msg 0 ε_out δ_s δ_e δ_autk {true}
        (hs hm) (fun hk0 => by simpa only [sub_zero] using he hm hk0) (hautk hm)
        fun s a_in e a_autk e_autk hs' he' ha' => ?_
    obtain ⟨q_err, hph, hbd⟩ := phase_rnsHybridAutomorphKeySwitch_noise_le B 1 P g (NeZero.pos P)
      (Nat.coprime_one_left P) hg _ (CKKS.encrypt (castPoly s) a_in msg e) s e_autk
      (isRNSHybridKSK_rnsHybridKSKEncrypt B 1 P (galoisAutomorph g hg s) s a_autk e_autk) ha'
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
    intro r
    exact (decrypt_additive_err_le hm (hΔ hm) (castPoly s) _ (galoisAutomorph g hg msg)
      (galoisAutomorph g hg e) q_err
      (by rw [hph, CKKS.phase_encrypt, Nat.cast_one, one_smul, castPoly, ← mapPoly_galoisAutomorph,
        ← castPoly, ← map_sub, map_add, add_sub_assoc])
      (abs_galoisAutomorph_le hg hcop (by simpa only [sub_zero] using he'))
      (fun i => (hbd i).trans (Int.ofNat_le.mpr
        (rnsHybridKSNoiseBound_sum_le B s fun h2 => hs' (by omega))))
      hmsg (hnowrap hm) r).trans (hε hm)

/-- Independent sub-Gaussian tail specialization of
`succProbability_ckksRNSHybridRotDecodeErrorGame_le`. -/
theorem succProbability_ckksRNSHybridRotDecodeErrorGame_le_of_subgaussian
    {k m B_s B_e B_ksk : ℕ} {Ω_s Ω_e Ω_a : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    (B : RNSBasis k) (P g : ℕ) [NeZero P] (hg : Odd g) (Δ : ℝ) (hΔ : 1 ≤ m → 0 < Δ)
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_e : Fin (2 ^ m) → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (μ_a : Fin k × Fin (2 ^ m) → PMF Ω_a) (val_a : Ω_a → ℤ) (σ_a : ℝ≥0)
    (msg : Negacyclic ℤ (2 ^ m)) {B_msg ε_out : ℝ}
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) (galoisAutomorph g hg msg) r‖ ≤ B_msg)
    (hnowrap : 1 ≤ m → B_msg + ((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ) < (B.Q : ℝ) / 2)
    (hε : 1 ≤ m → (((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ)) / Δ ≤ ε_out)
    (hsub_s : 1 ≤ m → k ≠ 0 → P ≠ 1 →
      ∀ r, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (hsub_e : 1 ≤ m → k ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e r).toMeasure)
    (hsub_a : 1 ≤ m → k ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_a x : ℝ)) (σ_a ^ 2) (μ_a p).toMeasure) :
    (ckksRNSHybridRotDecodeErrorGame B P g hg Δ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun r => val_e (ω r))
      ((Probability.PMF.pi μ_a).map fun ω j => Negacyclic.ofCoeffs fun r => val_a (ω (j, r)))
      msg ε_out).succProbability ≤
      if 1 ≤ m ∧ k ≠ 0 then
        (if P = 1 then 0 else Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((k * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2))))
      else 0 :=
  succProbability_ckksRNSHybridRotDecodeErrorGame_le B P g hg Δ hΔ _ _ _ msg hmsg hnowrap hε _ _ _
    (fun hm hk hp => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hm hk hp))
    (fun hm hk => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hm hk))
    (fun hm hk => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin k) μ_a val_a σ_a B_ksk (hsub_a hm hk))

/-- Exact `= 1` noise-shift sharpness for CKKS RNS-CRT hybrid Galois rotation: shifting `eLaw` by
`shift` whose rotated slot exceeds `ε_out + E_out / Δ` at `r₀` forces failure probability `1`.
Derives `1 ≤ m` from `r₀`. -/
theorem succProbability_ckksRNSHybridRotDecodeErrorGame_shift_eq_one {k m B_s B_e B_ksk : ℕ}
    (B : RNSBasis k) (P g : ℕ) [NeZero P] (hg : Odd g) (Δ : ℝ) (hΔ : 0 < Δ)
    (sLaw eLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autkErrLaw : PMF (Fin k → Negacyclic ℤ (2 ^ m)))
    (msg shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2)) {B_msg ε_out : ℝ}
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero)
      (galoisAutomorph g hg (msg + shift)) r‖ ≤ B_msg)
    (hnowrap : B_msg + ((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ) < (B.Q : ℝ) / 2)
    (hshift : ε_out + (((2 ^ m : ℕ) : ℝ) *
      ((B_e + rnsHybridKSNoiseBound B (2 ^ m) P B_ksk (2 ^ m * B_s) : ℕ) : ℝ)) / Δ <
      ‖(Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) (galoisAutomorph g hg shift) r₀‖)
    (hs_supp : k ≠ 0 → P ≠ 1 → ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he_supp : k ≠ 0 → ∀ e ∈ eLaw.support, ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hautk_supp : k ≠ 0 → ∀ e ∈ autkErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (ckksRNSHybridRotDecodeErrorGame B P g hg Δ sLaw (eLaw.map fun e => e + shift) autkErrLaw msg
      ε_out).succProbability = 1 := by
  have hm := one_le_of_fin_half r₀
  have hcop : Nat.Coprime g (2 ^ m) := hg.coprime_two_right.pow_right m
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (toOuterMeasure_rotGame_le B P g hg Δ sLaw _ autkErrLaw msg shift ε_out 0 0 0 {false}
      (fun hk hp => toOuterMeasure_bad_le_zero_of_supp (hs_supp hk hp))
      (fun hk => toOuterMeasure_shift_le_zero eLaw shift (he_supp hk))
      (fun hk => toOuterMeasure_bad_le_zero_of_supp (hautk_supp hk))
      fun s a_in e a_autk e_autk hs' he' ha' => ?_).trans (by simp)
  obtain ⟨q_err, hph, hbd⟩ := phase_rnsHybridAutomorphKeySwitch_noise_le B 1 P g (NeZero.pos P)
    (Nat.coprime_one_left P) hg _ (CKKS.encrypt (castPoly s) a_in (msg + shift) (e - shift)) s
    e_autk (isRNSHybridKSK_rnsHybridKSKEncrypt B 1 P (galoisAutomorph g hg s) s a_autk e_autk) ha'
  have hdec := decrypt_additive_err_le hm hΔ (castPoly s) _ (galoisAutomorph g hg (msg + shift))
    (galoisAutomorph g hg (e - shift)) q_err
    (by rw [hph, CKKS.phase_encrypt, Nat.cast_one, one_smul, castPoly, ← mapPoly_galoisAutomorph,
      ← castPoly, ← map_sub, map_add, add_sub_assoc])
    (abs_galoisAutomorph_le hg hcop he')
    (fun i => (hbd i).trans (Int.ofNat_le.mpr
      (rnsHybridKSNoiseBound_sum_le B s fun h2 => hs' (by omega))))
    hmsg hnowrap r₀
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, encrypt_add_shift _ _ msg
    shift e]
  rw [map_add] at hdec
  exact ⟨r₀, by
    simpa only [one_mul] using shift_exceeds_of_close (castPoly s) _
      (galoisAutomorph g hg msg) (galoisAutomorph g hg shift) 1 r₀
      (by simpa only [one_mul] using hdec) (by simpa only [one_mul] using hshift)⟩

/-! ### 5. Non-Degenerate, Sharpness, and Boundary Witnesses -/

private def witBasis : RNSBasis 2 where
  q := ![65521, 65519]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witEmptyBasis : RNSBasis 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem abs_witCoin_le_one (x : Bool) : |witCoin x| ≤ (1 : ℤ) := by
  cases x <;> decide

private def witMsg₁ : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![100, 10, 0, 0]

private theorem witMsg₁_le (r : Fin 2) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ r‖ ≤ (110 : ℝ) :=
  (embedInt_apply (pow_ne_zero 2 two_ne_zero) witMsg₁ r ▸ norm_canonicalEmbed_le_sum 4 _ _ r).trans
    (by norm_num [Fin.sum_univ_four, witMsg₁, coeffs_mapPoly])

private theorem wit_embedInt_zsmul (c : ℤ) (r : Fin 2) :
    embedInt (pow_ne_zero 2 two_ne_zero) (c • 1) r = (c : ℂ) := by
  rw [map_zsmul, map_one]
  simp

private theorem witBasis_Q : witBasis.Q = 4292870399 := by decide

private theorem witBasis_halfSum : (∑ j : Fin 2, witBasis.q j / 2) = 65519 := by decide

-- Witness 1 (Mul+Rescale `< 1` and `= 1`, with `P = 1009` strictly suppressing noise vs `P = 1`):
-- `m = 2` (`d = 4`, 2 slots), `B = [65521, 65519]`, `q' = 65521`, `Δ_out = 1000`, `ε_out = 1 / 10`.
private example :
    let coinPoly : PMF (Negacyclic ℤ (2 ^ 2)) :=
      (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r)
    let coinKey : PMF (Fin 2 → Negacyclic ℤ (2 ^ 2)) :=
      (Probability.PMF.pi fun _ : Fin 2 × Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map
        fun ω j => Negacyclic.ofCoeffs fun r => witCoin (ω (j, r))
    let msg₂ : Negacyclic ℤ (2 ^ 2) := (1000 : ℤ) • 1
    rnsHybridKSNoiseBound witBasis 4 1009 5 20 < rnsHybridKSNoiseBound witBasis 4 1 5 20 ∧
      (ckksRNSHybridMulRescaleDecodeErrorGame witBasis 1009 65521 1000 coinPoly coinPoly
        coinPoly coinKey witMsg₁ msg₂ (1 / 10)).succProbability < 1 ∧
      (ckksRNSHybridMulRescaleDecodeErrorGame witBasis 1009 65521 1000 coinPoly
        (coinPoly.map fun e => e + (100000 : ℤ) • 1) coinPoly coinKey witMsg₁ msg₂
        (1 / 10)).succProbability = 1 := by
  intro coinPoly coinKey msg₂
  have hQ := witBasis_Q
  have hS := witBasis_halfSum
  have hM₂ (r : Fin 2) : ‖embedInt (pow_ne_zero 2 two_ne_zero) msg₂ r‖ ≤ 1000 := by
    rw [wit_embedInt_zsmul 1000]
    norm_num
  have hsub : ∀ {ι : Type}, ∀ _p : ι, HasSubgaussianMGF (fun x : Bool => (witCoin x : ℝ))
      ((1 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hp : ∀ e ∈ coinPoly.support, ∀ r, |e.coeffs r| ≤ ((1 : ℕ) : ℤ) := fun _ he r => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω r)
  have hk : ∀ e ∈ coinKey.support, ∀ j r, |(e j).coeffs r| ≤ ((1 : ℕ) : ℤ) := fun _ he j r => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω (j, r))
  refine ⟨by norm_num [rnsHybridKSNoiseBound, hS], lt_of_le_of_lt
    (succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_le_of_subgaussian
      (B_s := 5) (B₁ := 5) (B₂ := 5) (B_rlk := 5) witBasis 1009 65521 1000 (fun _ => by norm_num)
      _ witCoin 1 _ witCoin 1 _ witCoin 1 _ witCoin 1 witMsg₁ msg₂
      (M₁ := 110) (M₂ := 1000) witMsg₁_le hM₂
      (fun _ => by norm_num [rnsHybridKSNoiseBound, hQ, hS])
      (fun _ => by norm_num [rnsHybridKSNoiseBound, hQ, hS])
      (fun _ _ => hsub) (fun _ _ => hsub) (fun _ _ => hsub) (fun _ _ => hsub)) ?_,
    succProbability_ckksRNSHybridMulRescaleDecodeErrorGame_shift_eq_one
      (B_s := 1) (B₁ := 1) (B₂ := 1) (B_rlk := 1) witBasis 1009 65521 1000 (by norm_num)
      coinPoly coinPoly coinPoly coinKey witMsg₁ msg₂ ((100000 : ℤ) • 1) (0 : Fin 2)
      (M₁ := 100110) (M₂ := 1000)
      (fun r => by
        rw [map_add, Pi.add_apply, wit_embedInt_zsmul 100000]
        linarith [norm_add_le (embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ r) 100000,
          witMsg₁_le r, show ‖(100000 : ℂ)‖ = 100000 by norm_num]) hM₂
      (by norm_num [rnsHybridKSNoiseBound, hQ, hS])
      (by
        rw [map_mul, Pi.mul_apply, wit_embedInt_zsmul 100000, wit_embedInt_zsmul 1000, hQ]
        norm_num [rnsHybridKSNoiseBound, hS, norm_mul, norm_inv, Complex.norm_real])
      (fun _ => hp) (fun _ => hp) (fun _ => hp) (fun _ => hk)⟩
  have he : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 10000 := by
    rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = (18 : ℕ) * (-1 : ℝ) by norm_num,
      Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (by positivity) Real.exp_neg_one_lt_half.le 18).trans (by norm_num)
  rw [ite_eq_left (by decide), ← NNReal.coe_lt_coe]
  push_cast at he ⊢
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  norm_num at he ⊢
  linarith

-- Witness 2 (Galois rotation `g = 5`, `< 1` and `= 1`, swapping the 2 distinct complex slots of
-- `witMsg₁`): `m = 2`, `B = [65521, 65519]`, `P = 1009`, `Δ = 100000`, `ε_out = 1 / 10`.
private example :
    let coinPoly : PMF (Negacyclic ℤ (2 ^ 2)) :=
      (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r)
    let coinKey : PMF (Fin 2 → Negacyclic ℤ (2 ^ 2)) :=
      (Probability.PMF.pi fun _ : Fin 2 × Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map
        fun ω j => Negacyclic.ofCoeffs fun r => witCoin (ω (j, r))
    embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ (0 : Fin 2) ≠
        embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ (1 : Fin 2) ∧
      embedInt (pow_ne_zero 2 two_ne_zero) (galoisAutomorph 5 odd_five witMsg₁) (0 : Fin 2) =
        embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ (1 : Fin 2) ∧
      (ckksRNSHybridRotDecodeErrorGame witBasis 1009 5 odd_five 100000 coinPoly coinPoly
        coinKey witMsg₁ (1 / 10)).succProbability < 1 ∧
      (ckksRNSHybridRotDecodeErrorGame witBasis 1009 5 odd_five 100000 coinPoly
        (coinPoly.map fun e => e + (100000 : ℤ) • 1) coinKey witMsg₁ (1 / 10)).succProbability =
        1 := by
  intro coinPoly coinKey
  have hQ := witBasis_Q
  have hS := witBasis_halfSum
  have hev (r : Fin 2) : embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ r = 100 + 10 * root 4 r := by
    rw [embedInt_apply (d := 4), canonicalEmbed_apply]
    simp [Fin.sum_univ_four, witMsg₁, coeffs_mapPoly]
  have hswap (r : Fin 2) : embedInt (pow_ne_zero 2 two_ne_zero) (galoisAutomorph 5 odd_five witMsg₁)
      r = embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ ⟨(r.val + 1) % 2, Nat.mod_lt _ two_pos⟩ := by
    simp only [embedInt_apply, mapPoly_galoisAutomorph,
      canonicalEmbed_automorph_five (m := 2) (by decide)]
    rfl
  have hne : embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ (0 : Fin 2) ≠
      embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ (1 : Fin 2) := fun h => by
    rw [hev, hev] at h
    exact absurd (root_injective (m := 2) (by decide)
      (mul_left_cancel₀ (by norm_num : (10 : ℂ) ≠ 0) (add_left_cancel h))) (by decide)
  have hrot_le (r : Fin 2) :
      ‖embedInt (pow_ne_zero 2 two_ne_zero) (galoisAutomorph 5 odd_five witMsg₁) r‖ ≤ 110 :=
    hswap r ▸ witMsg₁_le _
  have hsub : ∀ {ι : Type}, ∀ _p : ι, HasSubgaussianMGF (fun x : Bool => (witCoin x : ℝ))
      ((1 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hp : ∀ e ∈ coinPoly.support, ∀ r, |e.coeffs r| ≤ ((1 : ℕ) : ℤ) := fun _ he r => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω r)
  have hk : ∀ e ∈ coinKey.support, ∀ j r, |(e j).coeffs r| ≤ ((1 : ℕ) : ℤ) := fun _ he j r => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω (j, r))
  refine ⟨hne, hswap 0, lt_of_le_of_lt
    (succProbability_ckksRNSHybridRotDecodeErrorGame_le_of_subgaussian
      (B_s := 5) (B_e := 5) (B_ksk := 5) witBasis 1009 5 odd_five 100000 (fun _ => by norm_num)
      _ witCoin 1 _ witCoin 1 _ witCoin 1 witMsg₁ (B_msg := 110) hrot_le
      (fun _ => by norm_num [rnsHybridKSNoiseBound, hQ, hS])
      (fun _ => by norm_num [rnsHybridKSNoiseBound, hQ, hS])
      (fun _ _ _ => hsub) (fun _ _ => hsub) (fun _ _ => hsub)) ?_,
    succProbability_ckksRNSHybridRotDecodeErrorGame_shift_eq_one
      (B_s := 1) (B_e := 1) (B_ksk := 1) witBasis 1009 5 odd_five 100000 (by norm_num)
      coinPoly coinPoly coinKey witMsg₁ ((100000 : ℤ) • 1) (0 : Fin 2) (B_msg := 100110)
      (fun r => by
        rw [map_add, map_add, Pi.add_apply, map_zsmul, map_one, wit_embedInt_zsmul 100000]
        linarith [norm_add_le
          (embedInt (pow_ne_zero 2 two_ne_zero) (galoisAutomorph 5 odd_five witMsg₁) r) 100000,
          hrot_le r, show ‖(100000 : ℂ)‖ = 100000 by norm_num])
      (by norm_num [rnsHybridKSNoiseBound, hQ, hS])
      (by
        rw [map_zsmul, map_one, wit_embedInt_zsmul 100000]
        norm_num [rnsHybridKSNoiseBound, hS, norm_mul, norm_inv, Complex.norm_real])
      (fun _ _ => hp) (fun _ => hp) (fun _ => hk)⟩
  have he : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 10000 := by
    rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = (18 : ℕ) * (-1 : ℝ) by norm_num,
      Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (by positivity) Real.exp_neg_one_lt_half.le 18).trans (by norm_num)
  rw [ite_eq_left (by decide), ite_eq_right (by decide), ← NNReal.coe_lt_coe]
  push_cast at he ⊢
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  norm_num at he ⊢
  linarith

-- Witness 3 (Key-switching `s₁ → s₂`, `< 1` and `= 1`, with distinct unconstrained `s₁ ≠ s₂`):
-- `m = 2`, `B = [65521, 65519]`, `P = 1009`, `Δ = 100000`, `ε_out = 1 / 10`.
private example :
    let coinPoly : PMF (Negacyclic ℤ (2 ^ 2)) :=
      (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r)
    let coinKey : PMF (Fin 2 → Negacyclic ℤ (2 ^ 2)) :=
      (Probability.PMF.pi fun _ : Fin 2 × Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map
        fun ω j => Negacyclic.ofCoeffs fun r => witCoin (ω (j, r))
    let s₁Law : PMF (Negacyclic ℤ (2 ^ 2)) := PMF.pure (Negacyclic.ofCoeffs ![77777, 0, 0, 0])
    s₁Law ≠ coinPoly ∧
      (ckksRNSHybridKSDecodeErrorGame witBasis 1009 100000 s₁Law coinPoly coinPoly coinKey
        witMsg₁ (1 / 10)).succProbability < 1 ∧
      (ckksRNSHybridKSDecodeErrorGame witBasis 1009 100000 s₁Law coinPoly
        (coinPoly.map fun e => e + (100000 : ℤ) • 1) coinKey witMsg₁ (1 / 10)).succProbability =
        1 := by
  intro coinPoly coinKey s₁Law
  have hQ := witBasis_Q
  have hS := witBasis_halfSum
  have hsub : ∀ {ι : Type}, ∀ _p : ι, HasSubgaussianMGF (fun x : Bool => (witCoin x : ℝ))
      ((1 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hp : ∀ e ∈ coinPoly.support, ∀ r, |e.coeffs r| ≤ ((1 : ℕ) : ℤ) := fun _ he r => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω r)
  have hk : ∀ e ∈ coinKey.support, ∀ j r, |(e j).coeffs r| ≤ ((1 : ℕ) : ℤ) := fun _ he j r => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω (j, r))
  have hne : s₁Law ≠ coinPoly := fun h => by
    have hmem : Negacyclic.ofCoeffs ![77777, 0, 0, 0] ∈ coinPoly.support := by
      rw [← h]
      simp [s₁Law]
    exact absurd (hp _ hmem 0) (by decide)
  refine ⟨hne, lt_of_le_of_lt
    (succProbability_ckksRNSHybridKSDecodeErrorGame_le_of_subgaussian
      (B_s := 5) (B_e := 5) (B_ksk := 5) witBasis 1009 100000 (fun _ => by norm_num) s₁Law
      _ witCoin 1 _ witCoin 1 _ witCoin 1 witMsg₁ (B_msg := 110) witMsg₁_le
      (fun _ => by norm_num [rnsHybridKSNoiseBound, hQ, hS])
      (fun _ => by norm_num [rnsHybridKSNoiseBound, hQ, hS])
      (fun _ _ _ => hsub) (fun _ _ => hsub) (fun _ _ => hsub)) ?_,
    succProbability_ckksRNSHybridKSDecodeErrorGame_shift_eq_one
      (B_s := 1) (B_e := 1) (B_ksk := 1) witBasis 1009 100000 (by norm_num) s₁Law coinPoly coinPoly
      coinKey witMsg₁ ((100000 : ℤ) • 1) (0 : Fin 2) (B_msg := 100110)
      (fun r => by
        rw [map_add, Pi.add_apply, wit_embedInt_zsmul 100000]
        linarith [norm_add_le (embedInt (pow_ne_zero 2 two_ne_zero) witMsg₁ r) 100000,
          witMsg₁_le r, show ‖(100000 : ℂ)‖ = 100000 by norm_num])
      (by norm_num [rnsHybridKSNoiseBound, hQ, hS])
      (by
        rw [wit_embedInt_zsmul 100000]
        norm_num [rnsHybridKSNoiseBound, hS, norm_mul, norm_inv, Complex.norm_real])
      (fun _ _ => hp) (fun _ => hp) (fun _ => hk)⟩
  have he : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 10000 := by
    rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = (18 : ℕ) * (-1 : ℝ) by norm_num,
      Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (by positivity) Real.exp_neg_one_lt_half.le 18).trans (by norm_num)
  rw [ite_eq_left (by decide), ite_eq_right (by decide), ← NNReal.coe_lt_coe]
  push_cast at he ⊢
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  norm_num at he ⊢
  linarith

-- Witness 4 (Boundary regimes `P = 1` and `k = 0`): unbounded target secret (`99999`), `B_s = 0`,
-- and `δ_s = 100` dropped at `P = 1` on both KS and Rot, and all three tails dropped at `k = 0`.
private example :
    let bigS : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![99999, 0, 0, 0]
    (ckksRNSHybridKSDecodeErrorGame witBasis 1 1 (PMF.pure bigS) (PMF.pure bigS)
      (PMF.pure 0) (PMF.pure 0) witMsg₁ 0).succProbability = 0 ∧
    (ckksRNSHybridRotDecodeErrorGame witBasis 1 5 odd_five 1 (PMF.pure bigS) (PMF.pure 0)
      (PMF.pure 0) witMsg₁ 0).succProbability = 0 ∧
    (ckksRNSHybridKSDecodeErrorGame witEmptyBasis 1 1 (PMF.pure bigS) (PMF.pure bigS)
      (PMF.pure bigS) (PMF.pure 0) 0 0).succProbability = 0 := by
  intro bigS
  have hQ := witBasis_Q
  have h0e : (PMF.pure (0 : Negacyclic ℤ (2 ^ 2))).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ ((0 : ℕ) : ℤ)} ≤ (0 : ℝ≥0) :=
    toOuterMeasure_bad_le_zero_of_supp fun e he => by
      simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at he
      simp [he]
  have h0k : (PMF.pure (0 : Fin 2 → Negacyclic ℤ (2 ^ 2))).toOuterMeasure
      {e | ¬ ∀ j i, |(e j).coeffs i| ≤ ((0 : ℕ) : ℤ)} ≤ (0 : ℝ≥0) :=
    toOuterMeasure_bad_le_zero_of_supp fun e he => by
      simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at he
      simp [he]
  refine ⟨le_antisymm ?_ zero_le, le_antisymm ?_ zero_le, le_antisymm ?_ zero_le⟩
  · exact (succProbability_ckksRNSHybridKSDecodeErrorGame_le (B_s := 0) (B_e := 0) (B_ksk := 0)
      witBasis 1 1 (fun _ => by norm_num) (PMF.pure bigS) (PMF.pure bigS) (PMF.pure 0) (PMF.pure 0)
      witMsg₁ (B_msg := 110) witMsg₁_le (fun _ => by norm_num [hQ]) (fun _ => by norm_num) 100 0 0
      (fun _ _ h => absurd rfl h) (fun _ _ => h0e) (fun _ _ => h0k)).trans_eq (by simp)
  · exact (succProbability_ckksRNSHybridRotDecodeErrorGame_le (B_s := 0) (B_e := 0) (B_ksk := 0)
      witBasis 1 5 odd_five 1 (fun _ => by norm_num) (PMF.pure bigS) (PMF.pure 0) (PMF.pure 0)
      witMsg₁ (B_msg := 110)
      (fun r => by
        rw [embedInt_apply, mapPoly_galoisAutomorph,
          canonicalEmbed_automorph_five (m := 2) (by decide), ← embedInt_apply]
        exact witMsg₁_le ⟨(r.val + 1) % 2, Nat.mod_lt _ two_pos⟩)
      (fun _ => by norm_num [hQ]) (fun _ => by norm_num) 100 0 0
      (fun _ _ h => absurd rfl h) (fun _ _ => h0e) (fun _ _ => h0k)).trans_eq (by simp)
  · exact (succProbability_ckksRNSHybridKSDecodeErrorGame_le (B_s := 0) (B_e := 0) (B_ksk := 0)
      witEmptyBasis 1 1 (fun _ => by norm_num) (PMF.pure bigS) (PMF.pure bigS) (PMF.pure bigS)
      (PMF.pure 0) 0 (B_msg := 0) (fun r => by simp)
      (fun _ => by norm_num [RNSBasis.Q, witEmptyBasis]) (fun _ => by norm_num) 100 100 100
      (fun _ h _ => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)).trans_eq (by
        simp only [show ¬ (1 ≤ 2 ∧ (0 : ℕ) ≠ 0) from by decide, ↓reduceIte])

end Cslib.Crypto.RLWE.CKKS
