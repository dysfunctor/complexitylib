/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Crypto.Game
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Round Collective Bootstrapping for Multi-Key RLWE

One-round collective bootstrapping (distributed modulus refresh) for `n`-party multi-key RLWE,
lifting a noisy low-modulus ciphertext `MKCiphertext n d q` to a high-modulus ciphertext
`MKCiphertext n d Q` under independent per-party secret keys `s : Fin n → Negacyclic (ZMod q) d`
and target keys `s' : Fin n → Negacyclic (ZMod Q) d` without requiring a shared CRS mask `a'`
(each party selects its own fresh mask `a' i : Negacyclic (ZMod Q) d`). Background references:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012].

1. **Generic `η`-scaled 1-round multi-key refresh** (`mkRefreshShare0`, `mkRefreshCombine`,
   `mkRefresh_phase_and_noise_le`, `mkRefresh_bgvDecrypt_eq`, `mkRefresh_ckks_slot_error_le`,
   reusing `ThresholdFHE.refreshShare1` and `ThresholdFHE.refreshNoiseBound` from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean`): in one round each party
   `i` simultaneously emits a mod-`q` share `mkPartial η ct i (s i) (e₀ i) - castPoly (u i)` and a
   mod-`Q` share `a' i * s' i - castPoly (u i) + castPoly (η • e₁ i)`. Under the no-wrap condition
   `d ≠ 0 → 2 * (B_v + n * B_u + n * η * B₀) < q`, `∑ i, u i` cancels identically in `ℤ`,
   yielding refreshed phase `castPoly (v + η • ∑ i, (e₁ i - e₀ i))` with noise bound
   `B_v + η * (n * (B₁ + B₀))`. Specializes directly to multi-key BGV (`η = t`) and multi-key
   CKKS (`η = 1`).
2. **Exact-modulus 1-round multi-key BFV refresh** (`mkBfvRefreshShare0`, `mkBfvRefreshCombine`,
   `mkBfvRefresh_phase_and_noise_le`, `mkBfvRefresh_decrypt_eq`, reusing
   `ThresholdFHE.bfvRefreshShare1` and `ThresholdFHE.bfvRefreshNoiseBound` from the same module):
   uses plaintext masks `u i : Negacyclic (ZMod t) d` (avoiding `B_u`
   blowup), recovers `m + ∑ i, u i` mod `t` via `bfvDecrypt`, and re-encrypts at modulus `Q` with
   output noise bound `n * B₁ + n * (Q % t)`, completely independent of `B_e`, `B₀`, and `q` (and
   `n * B₁` when `t ∣ Q`).
3. **Unconditional statistical simulation of combined mod-`q` shares** (`MKRefreshModQView`,
   `mkRefreshModQRealView`, `mkRefreshModQSimView`, `mkRefreshModQView_closeTo_of_ne_univ`,
   `mkBfvRefreshModQRealView`, `mkBfvRefreshModQSimView`,
   `mkBfvRefreshModQView_closeTo_of_ne_univ`): for any proper corrupt coalition `C ≠ Finset.univ`,
   reusing `ThresholdFHE.polySmudging_sum_sub_closeTo_of_ne_univ`, the joint transcript of corrupt
   parties' coins `(u_i, e₀_i)_{i ∈ C}` and the combined mod-`q` value `mkCombine ct h₀` is
   simulated syntactically without `ct`, `s`, `v`, `m`, or `e`.

## Scope

* Unlike threshold RLWE (`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Bootstrap.lean`),
  parties here hold fixed independent secret keys `s i` rather than additive shares of one secret.
  Accordingly, the simulation theorems cover the **combined** mod-`q` value `mkCombine ct h₀`
  paired with `C`'s exposed coins `(u_i, e₀_i)_{i ∈ C}`, not individual honest shares
  `ct.masks j * s j + η • e₀ j - u j` (whose distribution depends on the unshared secret `s j`;
  compare `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean`).
* All simulation bounds are statistical `CloseTo` bounds in `ℝ≥0` (not zero-leakage claims):
  `((d * B_v : ℕ) : ℝ≥0) / (2 * B_u + 1)` for `η`-scaled refresh and
  `((d * (B_e + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1)` for BFV refresh.
* All `PMF`-valued views are `noncomputable`; the algebraic share and combine definitions are
  computable.
* All wrap bounds `hq`/`hQ` are guarded by `d ≠ 0 →` since `Negacyclic _ 0` is a subsingleton.
* Computational RLWE security of the accompanying mod-`Q` shares, individual honest mod-`q` share
  privacy, active/malicious security, and single-party homomorphic bootstrapping are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkRefreshShare0`, `Cslib.Crypto.RLWE.MultiKey.mkRefreshCombine`:
  `η`-scaled 1-round multi-key refresh mod-`q` share and combiner (paired with
  `ThresholdFHE.refreshShare1` and `ThresholdFHE.refreshNoiseBound`).
* `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshShare0`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshCombine`: exact-modulus BFV refresh mod-`q` share and
  combiner (paired with `ThresholdFHE.bfvRefreshShare1` and `ThresholdFHE.bfvRefreshNoiseBound`).
* `Cslib.Crypto.RLWE.MultiKey.MKRefreshModQView`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefreshModQRealView`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefreshModQSimView`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshModQRealView`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshModQSimView`: combined mod-`q` view and simulators.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkRefresh_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefresh_bgvDecrypt_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefresh_ckks_slot_error_le`: `η`-scaled, BGV, and CKKS refresh
  correctness and noise/slot-error bounds.
* `Cslib.Crypto.RLWE.MultiKey.mkBfvRefresh_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefresh_decrypt_eq`: multi-key BFV refresh phase equation,
  noise reset to `n * B₁ + n * (Q % t)`, and decryption correctness.
* `Cslib.Crypto.RLWE.MultiKey.mkRefreshModQView_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.mkBfvRefreshModQView_closeTo_of_ne_univ`: unconditional proper
  coalition simulation bounds for combined mod-`q` views.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483--501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565--596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption
  without Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT, vol. 6, no. 3,
  pp. 1--36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409--437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability Cslib.Probability.PMF
open Cslib.Crypto.RLWE.ThresholdFHE (polyUniformPMF refreshShare1 refreshNoiseBound
  bfvRefreshShare1 bfvRefreshNoiseBound)
open scoped NNReal

/-! ### 1. Generic `η`-Scaled 1-Round Multi-Key Refresh -/

/-- Party `i`'s mod-`q` share of `η`-scaled 1-round multi-key refresh:
`mkPartial η ct i s_i e₀_i - castPoly u_i` modulo `q`. -/
@[expose] def mkRefreshShare0 {n d q : ℕ} (η : ℕ) (ct : MKCiphertext n d q) (i : Fin n)
    (s_i : Negacyclic (ZMod q) d) (u_i e₀_i : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  mkPartial η ct i s_i e₀_i - castPoly u_i

/-- Combiner for `η`-scaled 1-round multi-key refresh: lifts `mkCombine ct h₀` via
`centerLiftPoly` and adds the `n` mod-`Q` shares under the per-party masks `a'`. -/
@[expose] def mkRefreshCombine {n d q Q : ℕ} (ct : MKCiphertext n d q)
    (a' : Fin n → Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    MKCiphertext n d Q where
  masks := a'
  body := castPoly (centerLiftPoly (mkCombine ct h₀)) + ∑ i : Fin n, h₁ i

private theorem negacyclic_zero_eq {R : Type*} {x y : Negacyclic R 0} : x = y := by
  ext p
  exact p.elim0

private theorem mkCombine_refreshShare0 {n d q : ℕ} (η : ℕ) (ct : MKCiphertext n d q)
    (s : Fin n → Negacyclic (ZMod q) d) (u e₀ : Fin n → Negacyclic ℤ d) :
    mkCombine ct (fun i => mkRefreshShare0 η ct i (s i) (u i) (e₀ i)) =
      ct.phase s + castPoly (∑ i : Fin n, u i - (η : ℤ) • ∑ i : Fin n, e₀ i) := by
  simp only [mkCombine, mkRefreshShare0, mkPartial, ThresholdFHE.partialScaled,
    MKCiphertext.phase, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum,
    map_sub, map_sum]
  abel

private theorem abs_sum_fin_coeffs_le {n d B : ℕ} (f : Fin n → Negacyclic ℤ d)
    (hf : ∀ i p, |(f i).coeffs p| ≤ B) (p : Fin d) :
    |(∑ i : Fin n, f i).coeffs p| ≤ (n * B : ℕ) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul] using
    Negacyclic.abs_sum_coeffs_le Finset.univ f p (fun i _ => hf i p)

private theorem abs_sum_sub_coeffs_le {n d B₀ B₁ : ℕ} (e₀ e₁ : Fin n → Negacyclic ℤ d)
    (he₀ : ∀ i p, |(e₀ i).coeffs p| ≤ B₀) (he₁ : ∀ i p, |(e₁ i).coeffs p| ≤ B₁) (p : Fin d) :
    |(∑ i : Fin n, (e₁ i - e₀ i)).coeffs p| ≤ (n * (B₁ + B₀) : ℕ) := by
  exact abs_sum_fin_coeffs_le (fun i => e₁ i - e₀ i)
    (fun i q => by
      simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
        (abs_sub _ _).trans (add_le_add (he₁ i q) (he₀ i q))) p

/-- Correctness of `η`-scaled 1-round multi-key refresh: under the no-wrap bound
`d ≠ 0 → 2 * (B_v + n * B_u + n * η * B₀) < q`, `∑ i, u i` cancels identically in `ℤ`, leaving
refreshed phase `castPoly (v + η • ∑ i, (e₁ i - e₀ i))` with `ℓ_∞` noise at most
`refreshNoiseBound η n B_v B₀ B₁`. -/
theorem mkRefresh_phase_and_noise_le {n d q Q B_v B_u B₀ B₁ : ℕ} (η : ℕ)
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a' : Fin n → Negacyclic (ZMod Q) d) (ct : MKCiphertext n d q)
    (v : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hph : ct.phase s = castPoly v)
    (hv : ∀ p, |v.coeffs p| ≤ B_v)
    (hu : ∀ i p, |(u i).coeffs p| ≤ B_u)
    (he₀ : ∀ i p, |(e₀ i).coeffs p| ≤ B₀)
    (he₁ : ∀ i p, |(e₁ i).coeffs p| ≤ B₁)
    (hq : d ≠ 0 → 2 * (B_v + n * B_u + n * η * B₀) < q) :
    let ct' := mkRefreshCombine ct a'
      (fun i => mkRefreshShare0 η ct i (s i) (u i) (e₀ i))
      (fun i => refreshShare1 η (a' i) (s' i) (u i) (e₁ i))
    let e_ref := ∑ i : Fin n, (e₁ i - e₀ i)
    ct'.phase s' = castPoly (v + (η : ℤ) • e_ref) ∧
    (∀ p, |(v + (η : ℤ) • e_ref).coeffs p| ≤ refreshNoiseBound η n B_v B₀ B₁) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨negacyclic_zero_eq, fun p => p.elim0⟩
  · have hcomb : mkCombine ct (fun i => mkRefreshShare0 η ct i (s i) (u i) (e₀ i)) =
        castPoly (v + ∑ i : Fin n, u i - (η : ℤ) • ∑ i : Fin n, e₀ i) := by
      rw [mkCombine_refreshShare0, hph, ← map_add, add_sub_assoc]
    have hlift :
        centerLiftPoly (mkCombine ct (fun i => mkRefreshShare0 η ct i (s i) (u i) (e₀ i))) =
        v + ∑ i : Fin n, u i - (η : ℤ) • ∑ i : Fin n, e₀ i := by
      rw [hcomb]
      refine centerLiftPoly_castPoly_eq fun p => ?_
      have hsu := abs_sum_fin_coeffs_le u hu p
      have hsm_bd := BGV.abs_natSmul_coeffs_le (t := η) (abs_sum_fin_coeffs_le e₀ he₀) p
      have htri := (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (hv p) hsu)) hsm_bd)
      have hqZ : (2 : ℤ) * (B_v + n * B_u + n * η * B₀) < q := by exact_mod_cast hq hd
      simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply,
        Nat.cast_mul] at htri ⊢
      nlinarith [Int.natCast_nonneg η]
    refine ⟨?_, fun p => ?_⟩
    · simp only [MKCiphertext.phase, mkRefreshCombine, refreshShare1, hlift,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum, map_add, map_sub,
        map_sum, zsmul_eq_mul, mul_sub, Finset.mul_sum, map_mul]
      abel
    · have hsm_bd := BGV.abs_natSmul_coeffs_le (t := η) (abs_sum_sub_coeffs_le e₀ e₁ he₀ he₁) p
      have htri := (abs_add_le _ _).trans (add_le_add (hv p) hsm_bd)
      simpa only [refreshNoiseBound, Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using htri

/-- Multi-key BGV decryption correctness after 1-round refresh (`η = t`). -/
theorem mkRefresh_bgvDecrypt_eq {n d t q Q B_v B_u B₀ B₁ B_sm : ℕ}
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a' : Fin n → Negacyclic (ZMod Q) d) (ct : MKCiphertext n d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (u e₀ e₁ e_sm : Fin n → Negacyclic ℤ d)
    (hph : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ p, |v.coeffs p| ≤ B_v) (hu : ∀ i p, |(u i).coeffs p| ≤ B_u)
    (he₀ : ∀ i p, |(e₀ i).coeffs p| ≤ B₀) (he₁ : ∀ i p, |(e₁ i).coeffs p| ≤ B₁)
    (hsm : ∀ i p, |(e_sm i).coeffs p| ≤ B_sm)
    (hq : d ≠ 0 → 2 * (B_v + n * B_u + n * t * B₀) < q)
    (hQ : d ≠ 0 → 2 * (refreshNoiseBound t n B_v B₀ B₁ + t * n * B_sm) < Q) :
    let ct' := mkRefreshCombine ct a'
      (fun i => mkRefreshShare0 t ct i (s i) (u i) (e₀ i))
      (fun i => refreshShare1 t (a' i) (s' i) (u i) (e₁ i))
    bgvDecrypt t ct' (fun i => mkPartial t ct' i (s' i) (e_sm i)) = m := by
  by_cases hd : d = 0
  · subst hd
    exact negacyclic_zero_eq
  · obtain ⟨hph', hbd'⟩ := mkRefresh_phase_and_noise_le t s s' a' ct v u e₀ e₁
      hph hv hu he₀ he₁ hq
    exact bgvDecrypt_correct s' _ (v + (t : ℤ) • ∑ i, (e₁ i - e₀ i)) m e_sm hph'
      (by rw [map_add, hmod, castPoly_smul_self, add_zero]) hbd' hsm (hQ hd)

/-- Slot-local multi-key CKKS canonical-embedding error bound after 1-round refresh (`η = 1`),
also exposing the refreshed integer polynomial noise bound `refreshNoiseBound 1 n B_v B₀ B₁`. -/
theorem mkRefresh_ckks_slot_error_le {n d q Q B_v B_u B₀ B₁ : ℕ} (hd : d ≠ 0)
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a' : Fin n → Negacyclic (ZMod Q) d) (ct : MKCiphertext n d q)
    (v : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (j : Fin (d / 2)) (target : ℂ) (B_err : ℝ)
    (hph : ct.phase s = castPoly v)
    (hv : ∀ p, |v.coeffs p| ≤ B_v) (hu : ∀ i p, |(u i).coeffs p| ≤ B_u)
    (he₀ : ∀ i p, |(e₀ i).coeffs p| ≤ B₀) (he₁ : ∀ i p, |(e₁ i).coeffs p| ≤ B₁)
    (hslot : ‖embedInt hd v j - target‖ ≤ B_err)
    (hq : 2 * (B_v + n * B_u + n * B₀) < q) :
    let ct' := mkRefreshCombine ct a'
      (fun i => mkRefreshShare0 1 ct i (s i) (u i) (e₀ i))
      (fun i => refreshShare1 1 (a' i) (s' i) (u i) (e₁ i))
    ∃ v' : Negacyclic ℤ d,
      ct'.phase s' = castPoly v' ∧
      (∀ p, |v'.coeffs p| ≤ refreshNoiseBound 1 n B_v B₀ B₁) ∧
      ‖embedInt hd v' j - target‖ ≤ B_err + (d : ℝ) * ((n : ℝ) * ((B₁ : ℝ) + (B₀ : ℝ))) := by
  have hq' : d ≠ 0 → 2 * (B_v + n * B_u + n * 1 * B₀) < q := fun _ => by
    simpa only [mul_one] using hq
  obtain ⟨hph', hbd'⟩ := mkRefresh_phase_and_noise_le 1 s s' a' ct v u e₀ e₁
    hph hv hu he₀ he₁ hq'
  set e_ref := ∑ i : Fin n, (e₁ i - e₀ i)
  refine ⟨v + (1 : ℤ) • e_ref, hph', hbd', ?_⟩
  have hadd : embedInt hd (v + (1 : ℤ) • e_ref) j - target =
      (embedInt hd v j - target) + embedInt hd e_ref j := by
    simp only [one_smul, map_add, Pi.add_apply]
    ring
  have href : ‖embedInt hd e_ref j‖ ≤ (d : ℝ) * ((n : ℝ) * ((B₁ : ℝ) + (B₀ : ℝ))) :=
    norm_embedInt_le hd e_ref (fun p => by exact_mod_cast abs_sum_sub_coeffs_le e₀ e₁ he₀ he₁ p) j
  rw [hadd]
  exact (norm_add_le _ _).trans (add_le_add hslot href)

/-! ### 2. Exact-Modulus 1-Round Multi-Key BFV Refresh -/

/-- Party `i`'s mod-`q` share of exact-modulus 1-round multi-key BFV refresh using plaintext mask
`u_i : Negacyclic (ZMod t) d`, defined directly via `mkRefreshShare0 1`. -/
@[expose] def mkBfvRefreshShare0 {n d q : ℕ} (t : ℕ) (ct : MKCiphertext n d q) (i : Fin n)
    (s_i : Negacyclic (ZMod q) d) (u_i : Negacyclic (ZMod t) d) (e₀_i : Negacyclic ℤ d) :
    Negacyclic (ZMod q) d :=
  mkRefreshShare0 1 ct i s_i ((BFV.delta q t : ℤ) • BFV.plainLift u_i) e₀_i

/-- Combiner for exact-modulus 1-round multi-key BFV refresh: decodes `m + ∑ i, u i` mod `t` via
`bfvDecrypt`, re-encodes at modulus `Q`, and adds the `n` mod-`Q` shares. -/
@[expose] def mkBfvRefreshCombine {n d q Q : ℕ} (t : ℕ) (ct : MKCiphertext n d q)
    (a' : Fin n → Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    MKCiphertext n d Q where
  masks := a'
  body := castPoly ((BFV.delta Q t : ℤ) • BFV.plainLift (bfvDecrypt t ct h₀)) + ∑ i : Fin n, h₁ i

private theorem mkCombine_bfvRefreshShare0_of_eq {n d q t : ℕ}
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) (e target c : Negacyclic ℤ d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ : Fin n → Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (hc_eq : BFV.plainLift m + ∑ i : Fin n, BFV.plainLift (u i) = target + (t : ℤ) • c) :
    mkCombine ct (fun i => mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i)) =
      castPoly ((BFV.delta q t : ℤ) • target +
        (e - ∑ i : Fin n, e₀ i - ((q % t : ℕ) : ℤ) • c)) := by
  have hcomb : mkCombine ct (fun i => mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i)) =
      ct.phase s + castPoly ((BFV.delta q t : ℤ) • ∑ i, BFV.plainLift (u i)) -
        castPoly (∑ i, e₀ i) := by
    simp only [mkBfvRefreshShare0, mkCombine_refreshShare0, Finset.smul_sum, map_sub]
    abel_nf
  have hsum : (BFV.delta q t : ℤ) • BFV.plainLift m +
      (BFV.delta q t : ℤ) • ∑ i, BFV.plainLift (u i) =
      (BFV.delta q t : ℤ) • target + (BFV.delta q t : ℤ) • ((t : ℤ) • c) := by
    rw [← smul_add, hc_eq, smul_add]
  rw [hcomb, hph, ← map_add,
    show (BFV.delta q t : ℤ) • BFV.plainLift m + e +
        (BFV.delta q t : ℤ) • ∑ i, BFV.plainLift (u i) =
      (BFV.delta q t : ℤ) • target + (BFV.delta q t : ℤ) • ((t : ℤ) • c) + e by
      linear_combination hsum,
    map_add, map_add, BFV.castPoly_delta_mul_t (M := q) (t := t) c,
    ← map_neg, ← map_add, ← map_add, ← map_sub]
  congr 1
  abel

/-- Multi-key BFV phase equation
`ct'.phase s' = castPoly ((BFV.delta Q t : ℤ) • BFV.plainLift m + e')` and
`(B_e, B₀, q)`-independent noise bound for exact-modulus 1-round multi-key BFV refresh. -/
theorem mkBfvRefresh_phase_and_noise_le {n d t q Q B_e B₀ B₁ : ℕ} [NeZero t]
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a' : Fin n → Negacyclic (ZMod Q) d) (ct : MKCiphertext n d q)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ p, |e.coeffs p| ≤ B_e)
    (he₀ : ∀ i p, |(e₀ i).coeffs p| ≤ B₀)
    (he₁ : ∀ i p, |(e₁ i).coeffs p| ≤ B₁)
    (hq : d ≠ 0 → 2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q) :
    let ct' := mkBfvRefreshCombine t ct a'
      (fun i => mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i))
      (fun i => bfvRefreshShare1 t (a' i) (s' i) (u i) (e₁ i))
    ∃ e' : Negacyclic ℤ d,
      ct'.phase s' = castPoly ((BFV.delta Q t : ℤ) • BFV.plainLift m + e') ∧
      (∀ p, |e'.coeffs p| ≤ bfvRefreshNoiseBound t Q n B₁) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨0, negacyclic_zero_eq, fun p => p.elim0⟩
  · obtain ⟨c, hc_eq, hc_bd⟩ := BFV.plainLift_add_sum_eq m u
    have hc_comb := mkCombine_bfvRefreshShare0_of_eq ct s m e _ c u e₀ hph hc_eq
    have hdec : bfvDecrypt t ct (fun i => mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i)) =
        m + ∑ i : Fin n, u i := by
      refine BFV.decrypt_correct_of_nat_bound (B := B_e + n * B₀ + n * (q % t)) 0 _
        (m + ∑ i : Fin n, u i) (e - ∑ i : Fin n, e₀ i - ((q % t : ℕ) : ℤ) • c)
        (by rw [Ciphertext.phase, mul_zero, sub_zero, hc_comb]) (fun p => ?_) (hq hd)
      have hc_sm := BGV.abs_natSmul_coeffs_le (t := q % t) (B := n)
        (fun r => by simpa using hc_bd r) p
      have htri := (abs_sub _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add (he p) (abs_sum_fin_coeffs_le e₀ he₀ p)))
          hc_sm)
      simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add, Nat.cast_mul] at htri ⊢
      nlinarith [Int.natCast_nonneg (q % t)]
    refine ⟨∑ i : Fin n, e₁ i + ((Q % t : ℕ) : ℤ) • c, ?_, fun p => ?_⟩
    · have hQ_eq : (BFV.delta Q t : ℤ) • BFV.plainLift (m + ∑ i, u i) -
          (BFV.delta Q t : ℤ) • ∑ i, BFV.plainLift (u i) =
          (BFV.delta Q t : ℤ) • BFV.plainLift m - (BFV.delta Q t : ℤ) • ((t : ℤ) • c) := by
        rw [← smul_sub,
          show BFV.plainLift (m + ∑ i, u i) - ∑ i, BFV.plainLift (u i) =
            BFV.plainLift m - (t : ℤ) • c by linear_combination -hc_eq,
          smul_sub]
      simp only [MKCiphertext.phase, mkBfvRefreshCombine, bfvRefreshShare1, refreshShare1,
        Nat.cast_one, one_smul, hdec, Finset.sum_add_distrib, Finset.sum_sub_distrib, map_add,
        map_sum]
      calc castPoly (q := Q) ((BFV.delta Q t : ℤ) • BFV.plainLift (m + ∑ i, u i)) +
            ((∑ i, a' i * s' i -
              ∑ i, castPoly (q := Q) ((BFV.delta Q t : ℤ) • BFV.plainLift (u i))) +
              ∑ i, castPoly (q := Q) (e₁ i)) - ∑ i, a' i * s' i
          = (castPoly (q := Q) ((BFV.delta Q t : ℤ) • BFV.plainLift (m + ∑ i, u i)) -
              castPoly (q := Q) ((BFV.delta Q t : ℤ) • ∑ i, BFV.plainLift (u i))) +
              ∑ i, castPoly (q := Q) (e₁ i) := by
            simp only [Finset.smul_sum, map_sum]
            abel
        _ = castPoly (q := Q) ((BFV.delta Q t : ℤ) • BFV.plainLift m) +
              (∑ i, castPoly (q := Q) (e₁ i) + castPoly (q := Q) (((Q % t : ℕ) : ℤ) • c)) := by
            rw [← map_sub, hQ_eq, map_sub, BFV.castPoly_delta_mul_t (M := Q) (t := t) c,
              sub_neg_eq_add]
            abel
    · have hc_sm := BGV.abs_natSmul_coeffs_le (t := Q % t) (B := n)
        (fun r => by simpa using hc_bd r) p
      have htri := (abs_add_le _ _).trans (add_le_add (abs_sum_fin_coeffs_le e₁ he₁ p) hc_sm)
      simp only [bfvRefreshNoiseBound, Negacyclic.coeffs_add, Pi.add_apply,
        Nat.cast_add, Nat.cast_mul] at htri ⊢
      nlinarith [Int.natCast_nonneg (Q % t)]

/-- Multi-key BFV decryption correctness after exact-modulus 1-round refresh. -/
theorem mkBfvRefresh_decrypt_eq {n d t q Q B_e B₀ B₁ B_sm : ℕ} [NeZero t]
    (s : Fin n → Negacyclic (ZMod q) d) (s' : Fin n → Negacyclic (ZMod Q) d)
    (a' : Fin n → Negacyclic (ZMod Q) d) (ct : MKCiphertext n d q)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ e_sm : Fin n → Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ p, |e.coeffs p| ≤ B_e) (he₀ : ∀ i p, |(e₀ i).coeffs p| ≤ B₀)
    (he₁ : ∀ i p, |(e₁ i).coeffs p| ≤ B₁) (hsm : ∀ i p, |(e_sm i).coeffs p| ≤ B_sm)
    (hq : d ≠ 0 → 2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q)
    (hQ : d ≠ 0 → 2 * (t * (bfvRefreshNoiseBound t Q n B₁ + n * B_sm) + (Q % t) * (t - 1)) < Q) :
    let ct' := mkBfvRefreshCombine t ct a'
      (fun i => mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i))
      (fun i => bfvRefreshShare1 t (a' i) (s' i) (u i) (e₁ i))
    bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s' i) (e_sm i)) = m := by
  by_cases hd : d = 0
  · subst hd
    exact negacyclic_zero_eq
  · obtain ⟨e', hph', hbd'⟩ := mkBfvRefresh_phase_and_noise_le s s' a' ct m e u e₀ e₁
      hph he he₀ he₁ hq
    exact bfvDecrypt_correct s' _ m e' e_sm hph' hbd' hsm (hQ hd)

/-! ### 3. Unconditional Proper-Coalition Simulation of Combined Mod-`q` Views -/

/-- Transcript space for combined mod-`q` refresh simulation against corrupt coalition `C`:
exposes each corrupt party's `(u_i, e₀_i)` coins alongside the combined mod-`q` output
`mkCombine ct h₀` (without individual honest shares or mod-`Q` shares). -/
abbrev MKRefreshModQView (n d q : ℕ) (U : Type*) (C : Finset (Fin n)) : Type _ :=
  ((i : ↥C) → U × Negacyclic ℤ d) × Negacyclic (ZMod q) d

/-- Real combined mod-`q` view for `η`-scaled multi-key refresh with uniform box masks in
`[-B_u, B_u]^d` and uniform box errors in `[-B₀, B₀]^d`. -/
@[expose] noncomputable def mkRefreshModQRealView {n d q : ℕ} (η B_u B₀ : ℕ)
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d) (C : Finset (Fin n)) :
    PMF (MKRefreshModQView n d q (Negacyclic ℤ d) C) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_u).bind fun u =>
    (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
      (fun i : ↥C => (u i.val, e₀ i.val),
        mkCombine ct fun i => mkRefreshShare0 η ct i (s i) (u i) (e₀ i))

/-- Simulated combined mod-`q` view for `η`-scaled multi-key refresh against coalition `C`:
syntactically independent of `ct`, `s`, and ciphertext noise `v`. -/
@[expose] noncomputable def mkRefreshModQSimView {n d q : ℕ} (η B_u B₀ : ℕ)
    (C : Finset (Fin n)) : PMF (MKRefreshModQView n d q (Negacyclic ℤ d) C) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_u).bind fun u =>
    (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
      (fun i : ↥C => (u i.val, e₀ i.val),
        castPoly (∑ i : Fin n, u i - (η : ℤ) • ∑ i : Fin n, e₀ i))

/-- Unconditional proper-coalition simulation for `η`-scaled combined mod-`q` refresh views: for
any `C ≠ Finset.univ`, `mkRefreshModQRealView` and `mkRefreshModQSimView` satisfy `CloseTo` within
`((d * B_v : ℕ) : ℝ≥0) / (2 * B_u + 1)`. -/
theorem mkRefreshModQView_closeTo_of_ne_univ {n d q B_v : ℕ} (η B_u B₀ : ℕ)
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d) (v : Negacyclic ℤ d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (hph : ct.phase s = castPoly v) (hv : ∀ p, |v.coeffs p| ≤ B_v) :
    CloseTo (mkRefreshModQRealView η B_u B₀ ct s C)
      (mkRefreshModQSimView (q := q) η B_u B₀ C)
      ((((d * B_v : ℕ) : ℝ≥0) / ((2 * B_u + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  rw [mkRefreshModQRealView, mkRefreshModQSimView]
  simp only [_root_.PMF.map]
  rw [_root_.PMF.bind_comm (p := piFintype fun _ : Fin n => polyUniformPMF d B_u),
    _root_.PMF.bind_comm (p := piFintype fun _ : Fin n => polyUniformPMF d B_u)]
  refine CloseTo.bind_right _ fun e₀ _ => ?_
  let f : Negacyclic ℤ d × ((i : ↥C) → Negacyclic ℤ d) →
      MKRefreshModQView n d q (Negacyclic ℤ d) C :=
    fun p => (fun i : ↥C => (p.2 i, e₀ i.val), castPoly (-p.1 - (η : ℤ) • ∑ i : Fin n, e₀ i))
  have hsm := (ThresholdFHE.polySmudging_sum_sub_closeTo_of_ne_univ (n := n) (B_e := B_v)
    (B_sm := B_u) C hC (-v) (fun p => by simpa using hv p)).map f
  have hreal :
      (piFintype fun _ : Fin n => polyUniformPMF d B_u).bind (fun u =>
        PMF.pure (fun i : ↥C => (u i.val, e₀ i.val),
          mkCombine ct fun i => mkRefreshShare0 η ct i (s i) (u i) (e₀ i))) =
      ((piFintype fun _ : Fin n => polyUniformPMF d B_u).map fun u =>
        (-v - ∑ i : Fin n, u i, fun i : ↥C => u i.val)).map f := by
    rw [_root_.PMF.map_comp]
    refine congrArg (fun g => (piFintype fun _ : Fin n => polyUniformPMF d B_u).map g)
      (funext fun u => ?_)
    simp only [Function.comp_apply, f, mkCombine_refreshShare0, hph, ← map_add]
    congr 2
    abel
  have hsim :
      (piFintype fun _ : Fin n => polyUniformPMF d B_u).bind (fun u =>
        PMF.pure (fun i : ↥C => (u i.val, e₀ i.val),
          castPoly (∑ i : Fin n, u i - (η : ℤ) • ∑ i : Fin n, e₀ i))) =
      ((piFintype fun _ : Fin n => polyUniformPMF d B_u).map fun u =>
        (-(∑ i : Fin n, u i), fun i : ↥C => u i.val)).map f := by
    rw [_root_.PMF.map_comp]
    refine congrArg (fun g => (piFintype fun _ : Fin n => polyUniformPMF d B_u).map g)
      (funext fun u => ?_)
    simp only [Function.comp_apply, f, neg_neg]
  dsimp only [Function.comp_apply]
  rw [hreal, hsim]
  simpa only [show (((d * B_v : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0) : ℝ≥0) =
    (((d * B_v : ℕ) : ℝ≥0) / ((2 * B_u + 1 : ℕ) : ℝ≥0) : ℝ≥0) by
      push_cast
      rfl] using hsm

/-- Real combined mod-`q` view for exact-modulus multi-key BFV refresh with uniform plaintext
masks in `Negacyclic (ZMod t) d` and uniform box errors in `[-B₀, B₀]^d`. -/
@[expose] noncomputable def mkBfvRefreshModQRealView {n d q : ℕ} (t B₀ : ℕ) [NeZero t]
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d) (C : Finset (Fin n)) :
    PMF (MKRefreshModQView n d q (Negacyclic (ZMod t) d) C) :=
  (piFintype fun _ : Fin n => uniformOfFintype (Negacyclic (ZMod t) d)).bind fun u =>
    (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
      (fun i : ↥C => (u i.val, e₀ i.val),
        mkCombine ct fun i => mkBfvRefreshShare0 t ct i (s i) (u i) (e₀ i))

/-- Simulated combined mod-`q` view for exact-modulus multi-key BFV refresh against coalition `C`:
syntactically independent of `ct`, `s`, `m`, and `e`. -/
@[expose] noncomputable def mkBfvRefreshModQSimView {n d q : ℕ} (t B₀ : ℕ) [NeZero t]
    (C : Finset (Fin n)) : PMF (MKRefreshModQView n d q (Negacyclic (ZMod t) d) C) :=
  (piFintype fun _ : Fin n => uniformOfFintype (Negacyclic (ZMod t) d)).bind fun u =>
    (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
      (fun i : ↥C => (u i.val, e₀ i.val),
        castPoly ((BFV.delta q t : ℤ) • ∑ i : Fin n, BFV.plainLift (u i) -
          ∑ i : Fin n, e₀ i))

/-- Unconditional proper-coalition simulation for exact-modulus BFV combined mod-`q` refresh views:
for any `C ≠ Finset.univ`, `mkBfvRefreshModQRealView` and `mkBfvRefreshModQSimView` satisfy
`CloseTo` within `((d * (B_e + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1)`. -/
theorem mkBfvRefreshModQView_closeTo_of_ne_univ {n d q t B_e : ℕ} [NeZero t] (B₀ : ℕ)
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ p, |e.coeffs p| ≤ B_e) :
    CloseTo (mkBfvRefreshModQRealView t B₀ ct s C)
      (mkBfvRefreshModQSimView (q := q) t B₀ C)
      ((((d * (B_e + q % t) : ℕ) : ℝ≥0) / ((2 * B₀ + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  let h : Fin n := ThresholdFHE.canonicalHonest C hC
  have hh_not : h ∉ C := (Finset.mem_sdiff.mp (ThresholdFHE.canonicalHonest_mem_sdiff C hC)).2
  rw [mkBfvRefreshModQRealView, mkBfvRefreshModQSimView]
  conv =>
    arg 1
    rw [← iid_eq_piFintype, iid_uniformOfFintype,
      ← uniformOfFintype_map_equiv (Equiv.subRight (Pi.single h m)),
      ← iid_uniformOfFintype, iid_eq_piFintype, _root_.PMF.bind_map]
  refine CloseTo.bind_right _ fun u _ => ?_
  let u' : Fin n → Negacyclic (ZMod t) d := u - Pi.single h m
  let c : Negacyclic ℤ d := BFV.addWrap m (u h - m)
  let err : Negacyclic ℤ d := e - ((q % t : ℕ) : ℤ) • c
  have herr_bd : ∀ p : Fin d, |err.coeffs p| ≤ (B_e + q % t : ℕ) := fun p => by
    have hc_sm := BGV.abs_natSmul_coeffs_le (t := q % t) (B := 1)
      (fun r => by simpa using BFV.abs_addWrap_le_one m (u h - m) r) p
    simpa only [err, Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      mul_one] using (abs_sub _ _).trans (add_le_add (he p) hc_sm)
  have hc_eq : BFV.plainLift m + ∑ i : Fin n, BFV.plainLift (u' i) =
      ∑ i : Fin n, BFV.plainLift (u i) + (t : ℤ) • c := by
    have hw := BFV.plainLift_add_eq m (u h - m)
    rw [add_sub_cancel] at hw
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),
      ← Finset.add_sum_erase _ (fun i => BFV.plainLift (u i)) (Finset.mem_univ h)]
    have hr : ∑ i ∈ Finset.univ.erase h, BFV.plainLift (u' i) =
        ∑ i ∈ Finset.univ.erase h, BFV.plainLift (u i) :=
      Finset.sum_congr rfl fun i hi => by
        simp [u', Pi.sub_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    have huh : u' h = u h - m := by simp [u', Pi.sub_apply]
    rw [hr, huh]
    linear_combination hw
  let f : Negacyclic ℤ d × ((i : ↥C) → Negacyclic ℤ d) →
      MKRefreshModQView n d q (Negacyclic (ZMod t) d) C :=
    fun p => (fun i : ↥C => (u i.val, p.2 i),
      castPoly ((BFV.delta q t : ℤ) • ∑ i : Fin n, BFV.plainLift (u i) + p.1))
  convert (ThresholdFHE.polySmudging_sum_sub_closeTo_of_ne_univ (n := n)
    (B_e := B_e + q % t) (B_sm := B₀) C hC err herr_bd).map f using 1
  · dsimp only [Function.comp_def]
    rw [show (Equiv.subRight (Pi.single h m)) u = u' from rfl, _root_.PMF.map_comp]
    refine congrArg (fun g => (piFintype fun _ : Fin n => polyUniformPMF d B₀).map g)
      (funext fun e₀ => ?_)
    have hcoin : (fun i : ↥C => (u' i.val, e₀ i.val)) = (fun i : ↥C => (u i.val, e₀ i.val)) :=
      funext fun i => by
        simp [u', Pi.sub_apply, Pi.single_eq_of_ne
          (show i.val ≠ h from fun heq => hh_not (heq ▸ i.property))]
    simp only [Function.comp_apply, f, hcoin,
      mkCombine_bfvRefreshShare0_of_eq ct s m e _ c u' e₀ hph hc_eq, err]
    congr 2
    abel
  · rw [_root_.PMF.map_comp]
    exact congrArg (fun g => (piFintype fun _ : Fin n => polyUniformPMF d B₀).map g)
      (funext fun e₀ => by simp only [Function.comp_apply, f, sub_eq_add_neg])
  · push_cast
    rfl

/-! ### 4. Concrete Non-Degenerate Witnesses (`n = 2`, `d = 2`) -/

private def witMKBoot_a : Fin 2 → Negacyclic (ZMod 101) 2 :=
  ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 3]]

private def witMKBoot_s : Fin 2 → Negacyclic (ZMod 101) 2 :=
  ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]]

private def witMKBoot_a' : Fin 2 → Negacyclic (ZMod 1009) 2 :=
  ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]]

private def witMKBoot_s' : Fin 2 → Negacyclic (ZMod 1009) 2 :=
  ![Negacyclic.ofCoeffs ![2, 0], Negacyclic.ofCoeffs ![1, 3]]

private def witMKBoot_ct (body : Negacyclic (ZMod 101) 2) : MKCiphertext 2 2 101 :=
  ⟨witMKBoot_a, body + ∑ i : Fin 2, witMKBoot_a i * witMKBoot_s i⟩

private theorem witMKBoot_phase (body : Negacyclic (ZMod 101) 2) :
    (witMKBoot_ct body).phase witMKBoot_s = body := by
  simp [MKCiphertext.phase, witMKBoot_ct]

-- W1: Non-degenerate `n = 2`, `d = 2` multi-key BGV (`η = t = 3`) 1-round refresh with distinct
-- nonzero input masks `a 0 ≠ a 1`, distinct per-party fresh masks `a' 0 ≠ a' 1` and target keys
-- `s' 0 ≠ s' 1`, non-cancelling masks `∑ u ≠ 0`, and nonzero `e_sm` (`B_sm = 1`).
private example :
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![4, -3]
    let ct := witMKBoot_ct (castPoly v)
    let u : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, -1]]
    let e₀ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    let e₁ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    let e_sm : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]]
    ∑ i : Fin 2, u i ≠ 0 ∧ refreshNoiseBound 3 2 4 1 1 = 16 ∧ 16 < 1009 / 2 ∧
    let ctBgv := mkRefreshCombine ct witMKBoot_a'
      (fun i => mkRefreshShare0 3 ct i (witMKBoot_s i) (u i) (e₀ i))
      (fun i => refreshShare1 3 (witMKBoot_a' i) (witMKBoot_s' i) (u i) (e₁ i))
    bgvDecrypt 3 ctBgv (fun i => mkPartial 3 ctBgv i (witMKBoot_s' i) (e_sm i)) =
      castPoly (q := 3) v := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact mkRefresh_bgvDecrypt_eq
    (n := 2) (d := 2) (t := 3) (q := 101) (Q := 1009)
    (B_v := 4) (B_u := 1) (B₀ := 1) (B₁ := 1) (B_sm := 1)
    witMKBoot_s witMKBoot_s' witMKBoot_a' (witMKBoot_ct (castPoly (Negacyclic.ofCoeffs ![4, -3])))
    (Negacyclic.ofCoeffs ![4, -3]) _
    ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, -1]]
    ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]]
    (witMKBoot_phase _) rfl
    (fun p => by fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun _ => by decide) (fun _ => by decide)

-- W1b: Non-degenerate `n = 2`, `d = 2` multi-key CKKS (`η = 1`) 1-round refresh witness
-- exercising `mkRefresh_ckks_slot_error_le` with nonzero input masks, non-cancelling `u`,
-- and refreshed integer noise bound `8 < 1009 / 2`.
private example :
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![4, -3]
    let ct := witMKBoot_ct (castPoly v)
    let u : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, -1]]
    let e₀ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    let e₁ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    let ctCkks := mkRefreshCombine ct witMKBoot_a'
      (fun i => mkRefreshShare0 1 ct i (witMKBoot_s i) (u i) (e₀ i))
      (fun i => refreshShare1 1 (witMKBoot_a' i) (witMKBoot_s' i) (u i) (e₁ i))
    ∃ v' : Negacyclic ℤ 2,
      ctCkks.phase witMKBoot_s' = castPoly v' ∧
      (∀ p, |v'.coeffs p| ≤ refreshNoiseBound 1 2 4 1 1) ∧
      refreshNoiseBound 1 2 4 1 1 < 1009 / 2 ∧
      ‖embedInt (by decide : (2 : ℕ) ≠ 0) v' ⟨0, by decide⟩ -
        embedInt (by decide : (2 : ℕ) ≠ 0) v ⟨0, by decide⟩‖ ≤ 8 := by
  obtain ⟨v', hph', hbd', hslot'⟩ := mkRefresh_ckks_slot_error_le
    (n := 2) (d := 2) (q := 101) (Q := 1009) (B_v := 4) (B_u := 1) (B₀ := 1) (B₁ := 1)
    (by decide) witMKBoot_s witMKBoot_s' witMKBoot_a'
    (witMKBoot_ct (castPoly (Negacyclic.ofCoeffs ![4, -3])))
    (Negacyclic.ofCoeffs ![4, -3])
    ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, -1]]
    ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    ⟨0, by decide⟩
    (embedInt (by decide : (2 : ℕ) ≠ 0) (Negacyclic.ofCoeffs ![4, -3]) ⟨0, by decide⟩)
    0 (witMKBoot_phase _)
    (fun p => by fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (by simp) (by decide)
  exact ⟨v', hph', hbd', by decide, by
    norm_num at hslot' ⊢
    exact hslot'⟩

-- W2: Non-degenerate `n = 2`, `d = 2` `η`-scaled statistical simulation bound strictly `< 1`.
private example :
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ct := witMKBoot_ct (castPoly v)
    let C : Finset (Fin 2) := {0}
    CloseTo (mkRefreshModQRealView 3 5 1 ct witMKBoot_s C)
      (mkRefreshModQSimView (q := 101) 3 5 1 C)
      ((((2 * 1 : ℕ) : ℝ≥0) / ((2 * 5 + 1 : ℕ) : ℝ≥0) : ℝ≥0)) ∧
    (((2 * 1 : ℕ) : ℝ≥0) / ((2 * 5 + 1 : ℕ) : ℝ≥0)) < 1 := by
  refine ⟨mkRefreshModQView_closeTo_of_ne_univ 3 5 1
    (witMKBoot_ct (castPoly (Negacyclic.ofCoeffs ![1, -1]))) witMKBoot_s
    (Negacyclic.ofCoeffs ![1, -1]) {0} (by decide)
    (witMKBoot_phase _) (fun p => by fin_cases p <;> decide), ?_⟩
  norm_num

-- W2b: Non-degenerate `n = 2`, `d = 2` exact-modulus multi-key BFV refresh (`t = 3`, `q = 101`,
-- `Q = 1009`) with distinct nonzero input/fresh masks, nonzero `e_sm` (`B_sm = 1`), and noise
-- bound `4 < Q / 2`.
private example :
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ct := witMKBoot_ct (castPoly ((BFV.delta 101 3 : ℤ) • BFV.plainLift m + e))
    let u : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![2, 0]]
    let e₀ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    let e₁ : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    let e_sm : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]]
    bfvRefreshNoiseBound 3 1009 2 1 = 4 ∧ 4 < 1009 / 2 ∧
    let ctBfv := mkBfvRefreshCombine 3 ct witMKBoot_a'
      (fun i => mkBfvRefreshShare0 3 ct i (witMKBoot_s i) (u i) (e₀ i))
      (fun i => bfvRefreshShare1 3 (witMKBoot_a' i) (witMKBoot_s' i) (u i) (e₁ i))
    bfvDecrypt 3 ctBfv (fun i => mkPartial 1 ctBfv i (witMKBoot_s' i) (e_sm i)) = m := by
  refine ⟨by decide, by decide, ?_⟩
  exact mkBfvRefresh_decrypt_eq
    (n := 2) (d := 2) (t := 3) (q := 101) (Q := 1009) (B_e := 1) (B₀ := 1) (B₁ := 1) (B_sm := 1)
    witMKBoot_s witMKBoot_s' witMKBoot_a'
    (witMKBoot_ct (castPoly ((BFV.delta 101 3 : ℤ) • BFV.plainLift (Negacyclic.ofCoeffs ![2, 1]) +
      Negacyclic.ofCoeffs ![1, -1])))
    (Negacyclic.ofCoeffs ![2, 1]) (Negacyclic.ofCoeffs ![1, -1])
    ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![2, 0]]
    ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]]
    (witMKBoot_phase _)
    (fun p => by fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun _ => by decide) (fun _ => by decide)

-- W2c: Non-degenerate `n = 2`, `d = 2` BFV statistical simulation bound strictly `< 1`.
private example :
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ct := witMKBoot_ct (castPoly ((BFV.delta 101 3 : ℤ) • BFV.plainLift m + e))
    let C : Finset (Fin 2) := {0}
    CloseTo (mkBfvRefreshModQRealView 3 10 ct witMKBoot_s C)
      (mkBfvRefreshModQSimView (q := 101) 3 10 C)
      ((((2 * (1 + 101 % 3) : ℕ) : ℝ≥0) / ((2 * 10 + 1 : ℕ) : ℝ≥0) : ℝ≥0)) ∧
    (((2 * (1 + 101 % 3) : ℕ) : ℝ≥0) / ((2 * 10 + 1 : ℕ) : ℝ≥0)) < 1 := by
  refine ⟨mkBfvRefreshModQView_closeTo_of_ne_univ (B_e := 1) 10
    (witMKBoot_ct (castPoly ((BFV.delta 101 3 : ℤ) • BFV.plainLift (Negacyclic.ofCoeffs ![2, 1]) +
      Negacyclic.ofCoeffs ![1, -1]))) witMKBoot_s
    (Negacyclic.ofCoeffs ![2, 1]) (Negacyclic.ofCoeffs ![1, -1]) {0} (by decide)
    (witMKBoot_phase _) (fun p => by fin_cases p <;> decide), ?_⟩
  norm_num

-- W3: Boundary witness instantiating `mkRefresh_phase_and_noise_le` and
-- `mkBfvRefresh_phase_and_noise_le` at `d = 0` (arbitrary `q`, `Q`, zero `hq` bound) and `n = 0`.
private example :
    (∀ (n η q Q : ℕ) (s : Fin n → Negacyclic (ZMod q) 0)
        (s' a' : Fin n → Negacyclic (ZMod Q) 0) (ct : MKCiphertext n 0 q)
        (v : Negacyclic ℤ 0) (u e₀ e₁ : Fin n → Negacyclic ℤ 0),
      (mkRefreshCombine ct a'
        (fun i => mkRefreshShare0 η ct i (s i) (u i) (e₀ i))
        (fun i => refreshShare1 η (a' i) (s' i) (u i) (e₁ i))).phase s' =
        castPoly (v + (η : ℤ) • ∑ i : Fin n, (e₁ i - e₀ i))) ∧
    (∀ (q Q : ℕ) (s : Fin 0 → Negacyclic (ZMod q) 0)
        (s' a' : Fin 0 → Negacyclic (ZMod Q) 0) (ct : MKCiphertext 0 0 q)
        (m : Negacyclic (ZMod 3) 0)
        (u : Fin 0 → Negacyclic (ZMod 3) 0) (e₀ e₁ : Fin 0 → Negacyclic ℤ 0),
      ∃ e' : Negacyclic ℤ 0,
        (mkBfvRefreshCombine 3 ct a'
          (fun i => mkBfvRefreshShare0 3 ct i (s i) (u i) (e₀ i))
          (fun i => bfvRefreshShare1 3 (a' i) (s' i) (u i) (e₁ i))).phase s' =
          castPoly ((BFV.delta Q 3 : ℤ) • BFV.plainLift m + e')) := by
  refine ⟨fun n η q Q s s' a' ct v u e₀ e₁ =>
    (mkRefresh_phase_and_noise_le (B_v := 0) (B_u := 0) (B₀ := 0) (B₁ := 0) η s s' a' ct
      v u e₀ e₁ negacyclic_zero_eq (fun p => p.elim0) (fun _ p => p.elim0)
      (fun _ p => p.elim0) (fun _ p => p.elim0) (fun h => absurd rfl h)).1,
    fun q Q s s' a' ct m u e₀ e₁ => ?_⟩
  obtain ⟨e', hph', _⟩ :=
    mkBfvRefresh_phase_and_noise_le (B_e := 0) (B₀ := 0) (B₁ := 0) s s' a' ct m 0 u e₀ e₁
      negacyclic_zero_eq (fun p => p.elim0) (fun _ p => p.elim0) (fun _ p => p.elim0)
      (fun h => absurd rfl h)
  exact ⟨e', hph'⟩

-- W4: Closed negative full-corruption witness at `C = Finset.univ` (`n = 2, d = 1, q = 97,
-- η = 1, B_u = 1, B₀ = 1`, `ct = ⟨![1, 2], 4⟩`, `s = ![1, 1]`, `ct.phase s = 1 ≠ 0`): exposed
-- corrupt coins `(u_i, e₀_i)` unmask the combined value to yield exact `Game.advantage = 1`.
private example :
    let ct : MKCiphertext 2 1 97 := ⟨![1, 2], 4⟩
    let s : Fin 2 → Negacyclic (ZMod 97) 1 := ![1, 1]
    let test : MKRefreshModQView 2 1 97 (Negacyclic ℤ 1) Finset.univ → Bool := fun p =>
      decide (p.2 - castPoly (∑ i : Fin 2, (p.1 ⟨i, Finset.mem_univ i⟩).1) +
        castPoly (∑ i : Fin 2, (p.1 ⟨i, Finset.mem_univ i⟩).2) = 0)
    Cslib.Crypto.Game.advantage
      ((mkRefreshModQRealView 1 1 1 ct s Finset.univ).map test)
      ((mkRefreshModQSimView (q := 97) 1 1 1 Finset.univ).map test) = 1 := by
  intro ct s test
  have hreal_pt (u e₀ : Fin 2 → Negacyclic ℤ 1) :
      test (fun i : (Finset.univ : Finset (Fin 2)) => (u i.val, e₀ i.val),
        mkCombine ct fun i => mkRefreshShare0 1 ct i (s i) (u i) (e₀ i)) =
      decide (ct.phase s = 0) := by
    simp only [test, mkCombine_refreshShare0, Nat.cast_one, one_smul, map_sub]
    congr 1
    abel_nf
  have hsim_pt (u e₀ : Fin 2 → Negacyclic ℤ 1) :
      test (fun i : (Finset.univ : Finset (Fin 2)) => (u i.val, e₀ i.val),
        castPoly (q := 97) (∑ i : Fin 2, u i - ((1 : ℕ) : ℤ) • ∑ i : Fin 2, e₀ i)) = true := by
    simp only [test, Nat.cast_one, one_smul, map_sub, decide_eq_true_eq]
    abel
  have hreal : (mkRefreshModQRealView 1 1 1 ct s Finset.univ).map test =
      PMF.pure (decide (ct.phase s = 0)) := by
    rw [mkRefreshModQRealView, _root_.PMF.map_bind]
    refine (congrArg _ (funext fun u => ?_)).trans (_root_.PMF.bind_const _ _)
    rw [_root_.PMF.map_comp,
      show test ∘ _ = Function.const _ (decide (ct.phase s = 0)) from funext (hreal_pt u),
      PMF.map_const]
  have hsim : (mkRefreshModQSimView (q := 97) 1 1 1 Finset.univ).map test = PMF.pure true := by
    rw [mkRefreshModQSimView, _root_.PMF.map_bind]
    refine (congrArg _ (funext fun u => ?_)).trans (_root_.PMF.bind_const _ _)
    rw [_root_.PMF.map_comp,
      show test ∘ _ = Function.const _ true from funext (hsim_pt u), PMF.map_const]
  have hne : ct.phase s ≠ 0 := by decide
  rw [hreal, hsim, decide_eq_false hne]
  simp [Cslib.Crypto.Game.advantage, Cslib.Crypto.Game.succProbability]

end Cslib.Crypto.RLWE.MultiKey
