/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Interactive Multi-Key Galois Automorphisms and SIMD Slot Rotations

Formalizes non-interactive Galois automorphisms, packed SIMD slot rotations, and multi-query
coalition smudging simulation for `n`-party multi-key BGV, BFV, and CKKS over
`Negacyclic (ZMod q) d`, stacked on
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic`,
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.CKKS`,
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation`, and
`CslibFrontier.Crypto.Computational.RLWE.SlotBatching` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018],
[BrakerskiGentryVaikuntanathan2014], [CheonKimKimSong2017], [FanVercauteren2012],
[SmartVercauteren2014]):

1. **Unified `η`-scaled automorphism engine (`MKCiphertext.mapAut`, `MKCiphertext.phase_mapAut`,
   `mkAutomorphKeySwitch`, `mkAutomorphNoiseBound`, `mkAutomorphKeySwitch_phase_eq`,
   `mkAutomorphKeySwitch_phase_and_noise_le`)**: each party `i : Fin n` independently publishes one
   standard key-switching key from `τ_g(s i)` to `s i` (noise scale `η = 1` for BFV/CKKS and
   `η = t` for BGV) with no CRS or inter-party setup interaction. `MKCiphertext.phase_mapAut` and
   `mkAutomorphKeySwitch_phase_eq` require only `Odd g`; `mkAutomorphKeySwitch_phase_and_noise_le`
   additionally requires `Nat.Coprime g d` to bound `‖τ_g(e_in)‖_∞ ≤ B_in`. All modulus-coverage and
   positivity premises (`0 < q`, `q ≤ 2 ^ (ℓ * b)`) are guarded by `n ≠ 0 →`; `hrot` and `he_rot`
   quantify over `i : Fin n` directly (vacuous at `n = 0`).
2. **Packed SIMD slot rotations (`mkAutomorphKeySwitch_bgvDecrypt_eq`,
   `mkAutomorphKeySwitch_bfvDecrypt_eq`, `batchEquiv_mkAut_bgvDecrypt`,
   `batchEquiv_mkAut_bgvDecrypt_swap`, `batchEquiv_mkAut_bfvDecrypt`,
   `batchEquiv_mkAut_bfvDecrypt_swap`, `mkAutomorphKeySwitch_ckksDecrypt_error_le`)**: connects
   `mkAutomorphKeySwitch` to 1-round smudged decryption across BGV, BFV (directly via
   `BFV.decrypt_correct_int` on `τ_g(plainLift m)`, with no extra `q % t` carry term inside
   `t * (...)`), and CKKS over `d = 2 ^ m` (`1 ≤ m`) for
   `g = Nat.powMod 5 step (2 * 2 ^ m)` across all three schemes, plus conjugation row swap
   `g = 2 * 2 ^ m - 1` for BGV and BFV.
3. **Multi-query proper-coalition smudging simulation (`mkAut_multiCombine_closeTo_of_ne_univ`)**:
   composes `mkAutomorphKeySwitch_phase_and_noise_le` directly with
   `mkMultiCombine_closeTo_of_ne_univ` for any proper corrupt subset `C ≠ Finset.univ` and `Q`
   rotated ciphertexts, guarding key, modulus, coprimality, and `hC` premises on `Q ≠ 0 →`.

## Scope

* All results are deterministic worst-case base-`2 ^ b` gadget `ℓ_∞` bounds and non-adaptive
  statistical smudging bounds over `MKCiphertext n d q`. `mkAutomorphKeySwitch` tabulates each
  party's materialized key-switched ciphertext once in a `Vector (Ciphertext d q) n` and
  materializes the output body via `RLWE.materializePoly` to avoid duplicate per-party key
  switching and nested coefficient closures; no asymptotic runtime claims are made.
* Contrast with `CslibFrontier/Crypto/Computational/RLWE/Automorphism.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch.lean` (single-key `Ciphertext.mapAut` and
  `automorphKeySwitch`), `CslibFrontier/Crypto/Computational/RLWE/SlotBatching.lean` (single-key
  BGV/BFV slot rotations), and `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Basic.lean`
  (CRS-based `mkRelin` for multiplication).
* Probabilistic/sub-Gaussian key-switching games, RNS decompositions, multi-key bootstrapping, and
  computational RLWE security are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.mapAut`: applies `galoisAutomorph g hg` to the body and
  every party mask of an `MKCiphertext`.
* `Cslib.Crypto.RLWE.MultiKey.mkAutomorphKeySwitch`: non-interactive per-party automorphism
  key-switching with materialized outputs.
* `Cslib.Crypto.RLWE.MultiKey.mkAutomorphNoiseBound`: worst-case `ℓ_∞` key-switching noise bound
  `n * ℓ * d * (2 ^ b - 1) * B_ksk`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.phase_mapAut`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutomorphKeySwitch_phase_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutomorphKeySwitch_phase_and_noise_le`.
* `Cslib.Crypto.RLWE.MultiKey.mkAutomorphKeySwitch_bgvDecrypt_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutomorphKeySwitch_bfvDecrypt_eq`,
  `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkAut_bgvDecrypt`,
  `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkAut_bgvDecrypt_swap`,
  `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkAut_bfvDecrypt`,
  `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkAut_bfvDecrypt_swap`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutomorphKeySwitch_ckksDecrypt_error_le`.
* `Cslib.Crypto.RLWE.MultiKey.mkAut_multiCombine_closeTo_of_ne_univ`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open scoped NNReal

/-! ### 1. Unified `η`-Scaled Multi-Key Galois Automorphism Engine -/

namespace MKCiphertext

/-- Apply the ring endomorphism `τ_g` (`Odd g`, an automorphism when `Nat.Coprime g d`) to the
body and every party mask of an `n`-party `MKCiphertext`. -/
@[expose] def mapAut {n d q : ℕ} (g : ℕ) (hg : Odd g) (ct : MKCiphertext n d q) :
    MKCiphertext n d q where
  masks := fun i => galoisAutomorph g hg (ct.masks i)
  body := galoisAutomorph g hg ct.body

/-- Applying `MKCiphertext.mapAut g hg` applies `τ_g` to the decryption phase while transforming
each party's secret key `s i` to `τ_g(s i)`. Requires only `Odd g` (not `Nat.Coprime g d`). -/
theorem phase_mapAut {n d q : ℕ} (g : ℕ) (hg : Odd g)
    (s : Fin n → Negacyclic (ZMod q) d) (ct : MKCiphertext n d q) :
    (ct.mapAut g hg).phase (fun i => galoisAutomorph g hg (s i)) =
      galoisAutomorph g hg (ct.phase s) := by
  simp only [phase, mapAut, map_sub, map_sum, map_mul]

end MKCiphertext

/-- Non-interactive per-party multi-key automorphism key-switching: each party `i` independently
switches `τ_g(ct.masks i)` from `τ_g(s i)` back to `s i` using `rotKeys i`, tabulated once into a
`Vector` of materialized ciphertexts with a materialized output body. -/
@[expose] def mkAutomorphKeySwitch {n d q : ℕ} (b ℓ g : ℕ) (hg : Odd g)
    (rotKeys : Fin n → KeySwitchKey d q ℓ) (ct : MKCiphertext n d q) : MKCiphertext n d q :=
  let ksVec : Vector (Ciphertext d q) n :=
    Vector.ofFn fun i =>
      materializeCiphertext (keySwitch b ℓ (rotKeys i) ⟨galoisAutomorph g hg (ct.masks i), 0⟩)
  { masks := fun i => ksVec[i.val].mask
    body := materializePoly (galoisAutomorph g hg ct.body + ∑ i : Fin n, ksVec[i.val].body) }

/-- Worst-case `ℓ_∞` key-switching noise bound for `mkAutomorphKeySwitch`:
`n * ℓ * d * (2 ^ b - 1) * B_ksk`. -/
@[expose] def mkAutomorphNoiseBound (n d b ℓ B_ksk : ℕ) : ℕ :=
  n * ℓ * d * (2 ^ b - 1) * B_ksk

/-- Exact `η`-scaled error decomposition for `mkAutomorphKeySwitch`: requires only `Odd g` (not
`Nat.Coprime g d`) and guards `hq_pos` and `hq_decomp` by `n ≠ 0 →`. -/
theorem mkAutomorphKeySwitch_phase_eq {n d q : ℕ} (b ℓ η B_ksk g : ℕ) (hg : Odd g)
    (hq_pos : n ≠ 0 → 0 < q) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) d) (rotKeys : Fin n → KeySwitchKey d q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrot : ∀ i, IsKSK b (s i) (galoisAutomorph g hg (s i)) (rotKeys i)
      fun j => (η : ℤ) • e_rot i j)
    (he_rot : ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (ct : MKCiphertext n d q) :
    ∃ e_ks : Negacyclic ℤ d,
      (mkAutomorphKeySwitch b ℓ g hg rotKeys ct).phase s =
        galoisAutomorph g hg (ct.phase s) - castPoly ((η : ℤ) • e_ks) ∧
      ∀ r : Fin d, |e_ks.coeffs r| ≤ mkAutomorphNoiseBound n d b ℓ B_ksk := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [mkAutomorphKeySwitch, MKCiphertext.phase, materializePoly_eq],
      fun _ => by simp⟩
  · have hn0 : n ≠ 0 := hn.ne'
    have : NeZero q := ⟨(hq_pos hn0).ne'⟩
    let u (i : Fin n) := polyDecomp b ℓ (galoisAutomorph g hg (ct.masks i))
    let e_i (i : Fin n) := u i ⬝ᵥ e_rot i
    refine ⟨∑ i : Fin n, e_i i, ?_, fun r => ?_⟩
    · simp only [mkAutomorphKeySwitch, MKCiphertext.phase, materializePoly_eq,
        Vector.getElem_ofFn, materializeCiphertext_eq]
      have hsum_ph : (∑ i : Fin n, (keySwitch b ℓ (rotKeys i)
            ⟨galoisAutomorph g hg (ct.masks i), 0⟩).body) -
          (∑ i : Fin n, (keySwitch b ℓ (rotKeys i)
            ⟨galoisAutomorph g hg (ct.masks i), 0⟩).mask * s i) =
          -(∑ i : Fin n, galoisAutomorph g hg (ct.masks i) * galoisAutomorph g hg (s i)) -
            castPoly ((η : ℤ) • ∑ i : Fin n, e_i i) := by
        rw [← Finset.sum_sub_distrib, Finset.smul_sum, map_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := phase_keySwitch b ℓ (hq_decomp hn0) (s i) (galoisAutomorph g hg (s i))
          (rotKeys i) (fun j => castPoly ((η : ℤ) • e_rot i j)) (hrot i)
          ⟨galoisAutomorph g hg (ct.masks i), 0⟩
        have hdot : (∑ j : Fin ℓ, castPoly (q := q) (u i j) * castPoly ((η : ℤ) • e_rot i j)) =
            castPoly ((η : ℤ) • e_i i) := by
          simp only [e_i, dotProduct, Finset.smul_sum, map_sum, map_zsmul, map_mul, mul_smul_comm]
        simpa only [Ciphertext.phase, zero_sub, u, hdot] using hi
      rw [add_sub_assoc, hsum_ph, map_sub, map_sum]
      simp only [map_mul]
      abel
    · have hsum := Negacyclic.abs_sum_coeffs_le Finset.univ e_i r fun i _ =>
        abs_dotProduct_le (abs_polyDecomp_le b ℓ _) (he_rot i) r
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      exact hsum.trans_eq (by
        dsimp only [mkAutomorphNoiseBound]
        push_cast
        ring)

/-- Phase and `ℓ_∞` noise bound for `mkAutomorphKeySwitch` at noise scale `η`: requires
`Nat.Coprime g d` to preserve `‖τ_g(e_in)‖_∞ ≤ B_in` and guards `hq_pos` and `hq_decomp` by
`n ≠ 0 →`. -/
theorem mkAutomorphKeySwitch_phase_and_noise_le {n d q : ℕ} (b ℓ η B_ksk B_in g : ℕ)
    (hg : Odd g) (hcop : Nat.Coprime g d)
    (hq_pos : n ≠ 0 → 0 < q) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) d) (rotKeys : Fin n → KeySwitchKey d q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrot : ∀ i, IsKSK b (s i) (galoisAutomorph g hg (s i)) (rotKeys i)
      fun j => (η : ℤ) • e_rot i j)
    (he_rot : ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (ct : MKCiphertext n d q) (msg : Negacyclic (ZMod q) d) (e_in : Negacyclic ℤ d)
    (hph : ct.phase s = msg + castPoly ((η : ℤ) • e_in))
    (he_in : ∀ r : Fin d, |e_in.coeffs r| ≤ B_in) :
    ∃ e_out : Negacyclic ℤ d,
      (mkAutomorphKeySwitch b ℓ g hg rotKeys ct).phase s =
        galoisAutomorph g hg msg + castPoly ((η : ℤ) • e_out) ∧
      ∀ r : Fin d, |e_out.coeffs r| ≤ B_in + mkAutomorphNoiseBound n d b ℓ B_ksk := by
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkAutomorphKeySwitch_phase_eq b ℓ η B_ksk g hg hq_pos
    hq_decomp s rotKeys e_rot hrot he_rot ct
  refine ⟨galoisAutomorph g hg e_in - e_ks, ?_, fun r => ?_⟩
  · rw [hph_out, hph, map_add, ← mapPoly_galoisAutomorph, galoisAutomorph_smul, smul_sub, map_sub]
    abel
  · simp only [Negacyclic.coeffs_sub, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (abs_galoisAutomorph_le hg hcop he_in r) (hbd_ks r))

/-! ### 2. Packed SIMD Slot Rotations for BGV, BFV, and CKKS -/

/-- Exact 1-round smudged multi-key BGV decryption after `mkAutomorphKeySwitch`: derives `0 < q`
from `hdec`, guards `hq_decomp` by `n ≠ 0 →`, and recovers `τ_g(m)`. -/
theorem mkAutomorphKeySwitch_bgvDecrypt_eq {n d t q : ℕ} (b ℓ B_ksk B_v B_sm g : ℕ)
    (hg : Odd g) (hcop : Nat.Coprime g d) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) d) (rotKeys : Fin n → KeySwitchKey d q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrot : ∀ i, IsKSK b (s i) (galoisAutomorph g hg (s i)) (rotKeys i)
      fun j => (t : ℤ) • e_rot i j)
    (he_rot : ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (ct : MKCiphertext n d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : Fin n → Negacyclic ℤ d)
    (hph : ct.phase s = castPoly v) (hm : castPoly (q := t) v = m)
    (hv : ∀ r : Fin d, |v.coeffs r| ≤ B_v) (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ B_sm)
    (hdec : 2 * (B_v + t * mkAutomorphNoiseBound n d b ℓ B_ksk + t * n * B_sm) < q) :
    let ct' := mkAutomorphKeySwitch b ℓ g hg rotKeys ct
    bgvDecrypt t ct' (fun i => mkPartial t ct' i (s i) (e_sm i)) = galoisAutomorph g hg m := by
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkAutomorphKeySwitch_phase_eq b ℓ t B_ksk g hg
    (fun _ => by omega) hq_decomp s rotKeys e_rot hrot he_rot ct
  refine bgvDecrypt_correct s _ (galoisAutomorph g hg v - (t : ℤ) • e_ks)
    (galoisAutomorph g hg m) e_sm ?_ ?_ (fun r => ?_) hsm hdec
  · rw [hph_out, hph, ← mapPoly_galoisAutomorph, ← map_sub]
  · rw [map_sub, mapPoly_galoisAutomorph, hm, castPoly_smul_self, sub_zero]
  · simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add, Nat.cast_mul]
    exact (abs_sub _ _).trans
      (add_le_add (abs_galoisAutomorph_le hg hcop hv r) (BGV.abs_natSmul_coeffs_le hbd_ks r))

/-- Exact 1-round smudged multi-key BFV decryption after `mkAutomorphKeySwitch`: routes directly
through `BFV.decrypt_correct_int` on `τ_g(plainLift m)` (no extra `q % t` carry inside `t * (...)`),
derives `0 < q` from `hdec`, and guards `hq_decomp` by `n ≠ 0 →`. -/
theorem mkAutomorphKeySwitch_bfvDecrypt_eq {n d t q : ℕ} [NeZero t] (b ℓ B_ksk B_v B_sm g : ℕ)
    (hg : Odd g) (hcop : Nat.Coprime g d) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) d) (rotKeys : Fin n → KeySwitchKey d q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrot : ∀ i, IsKSK b (s i) (galoisAutomorph g hg (s i)) (rotKeys i) (e_rot i))
    (he_rot : ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (ct : MKCiphertext n d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (e_sm : Fin n → Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + v))
    (hv : ∀ r : Fin d, |v.coeffs r| ≤ B_v) (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ B_sm)
    (hdec : 2 * (t * (B_v + mkAutomorphNoiseBound n d b ℓ B_ksk + n * B_sm) +
      (q % t) * (t - 1)) < q) :
    let ct' := mkAutomorphKeySwitch b ℓ g hg rotKeys ct
    bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i)) = galoisAutomorph g hg m := by
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkAutomorphKeySwitch_phase_eq b ℓ 1 B_ksk g hg
    (fun _ => by omega) hq_decomp s rotKeys e_rot
    (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot ct
  let ct' := mkAutomorphKeySwitch b ℓ g hg rotKeys ct
  let m_int := galoisAutomorph g hg (BFV.plainLift m)
  let e_tot := galoisAutomorph g hg v - e_ks - ∑ i, e_sm i
  have hdec' := BFV.decrypt_correct_int (t := t) 0
    ⟨0, mkCombine ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i))⟩ m_int e_tot (by
      simp only [Ciphertext.phase, zero_mul, sub_zero, mkCombine_eq, Nat.cast_one, one_smul,
        ct', hph_out, hph, ← mapPoly_galoisAutomorph, map_add, galoisAutomorph_smul, map_sub,
        m_int, e_tot]
      abel) (fun r => by
      have hm_bd := abs_galoisAutomorph_le hg hcop (BFV.abs_plainLift_le m) r
      have hsum_sm := Negacyclic.abs_sum_coeffs_le Finset.univ e_sm r fun i _ => hsm i r
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_sm
      have he_bd : |e_tot.coeffs r| ≤
          (B_v + mkAutomorphNoiseBound n d b ℓ B_ksk + n * B_sm : ℕ) := by
        simp only [e_tot, Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add, Nat.cast_mul]
        exact (abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (abs_galoisAutomorph_le hg hcop hv r) (hbd_ks r)))
          hsum_sm)
      have h1 := mul_le_mul_of_nonneg_left he_bd (Int.natCast_nonneg t)
      have h2 := mul_le_mul_of_nonneg_left hm_bd (Int.natCast_nonneg (q % t))
      have hqZ : 2 * ((t : ℤ) * ((B_v + mkAutomorphNoiseBound n d b ℓ B_ksk + n * B_sm : ℕ) : ℤ) +
          ((q % t : ℕ) : ℤ) * ((t - 1 : ℕ) : ℤ)) < (q : ℤ) := by exact_mod_cast hdec
      linarith)
  change BFV.decrypt t 0 ⟨0, mkCombine ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i))⟩ = _
  rw [hdec', mapPoly_galoisAutomorph, BFV.castPoly_plainLift]

/-- Multi-key BGV cyclic CRT row rotation by `step` using `g = Nat.powMod 5 step (2 * 2 ^ m)`. -/
theorem batchEquiv_mkAut_bgvDecrypt {n m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_v B_sm step : ℕ)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 step (2 * 2 ^ m)) (odd_powMod_five m step) (s i))
      (rotKeys i) fun j => (t : ℤ) • e_rot i j)
    (he_rot : ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (SlotBatching.batchEquiv hm ζ hprim).symm u)
    (hv : ∀ r : Fin (2 ^ m), |v.coeffs r| ≤ B_v) (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ B_sm)
    (hdec : 2 * (B_v + t * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk + t * n * B_sm) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkAutomorphKeySwitch b ℓ (Nat.powMod 5 step (2 * 2 ^ m))
      (odd_powMod_five m step) rotKeys ct
    SlotBatching.batchEquiv hm ζ hprim
        (bgvDecrypt t ct' fun i => mkPartial t ct' i (s i) (e_sm i)) row col =
      u row (SlotBatching.rotCol step col) := by
  have hcop : Nat.Coprime (Nat.powMod 5 step (2 * 2 ^ m)) (2 ^ m) :=
    (Nat.coprime_two_right.mpr (odd_powMod_five m step)).pow_right m
  dsimp only
  rw [mkAutomorphKeySwitch_bgvDecrypt_eq b ℓ B_ksk B_v B_sm _ (odd_powMod_five m step) hcop
      hq_decomp s rotKeys e_rot hrot he_rot ct v _ e_sm hph hmu hv hsm hdec,
    galoisAutomorph_powMod_five, SlotBatching.batchEquiv_galois_five_pow,
    RingEquiv.apply_symm_apply]

/-- Multi-key BGV CRT row swap using conjugation automorphism `g = 2 * 2 ^ m - 1`. -/
theorem batchEquiv_mkAut_bgvDecrypt_swap {n m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_v B_sm : ℕ)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ i, IsKSK b (s i)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (s i))
      (rotKeys i) fun j => (t : ℤ) • e_rot i j)
    (he_rot : ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (SlotBatching.batchEquiv hm ζ hprim).symm u)
    (hv : ∀ r : Fin (2 ^ m), |v.coeffs r| ≤ B_v) (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ B_sm)
    (hdec : 2 * (B_v + t * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk + t * n * B_sm) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkAutomorphKeySwitch b ℓ (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) rotKeys ct
    SlotBatching.batchEquiv hm ζ hprim
        (bgvDecrypt t ct' fun i => mkPartial t ct' i (s i) (e_sm i)) row col =
      u row.rev col := by
  have hcop : Nat.Coprime (2 * 2 ^ m - 1) (2 ^ m) :=
    (Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m
  dsimp only
  rw [mkAutomorphKeySwitch_bgvDecrypt_eq b ℓ B_ksk B_v B_sm _ (odd_two_mul_two_pow_sub_one m)
      hcop hq_decomp s rotKeys e_rot hrot he_rot ct v _ e_sm hph hmu hv hsm hdec,
    SlotBatching.batchEquiv_galois_swap, RingEquiv.apply_symm_apply]

/-- Multi-key BFV cyclic CRT row rotation by `step` using `g = Nat.powMod 5 step (2 * 2 ^ m)`. -/
theorem batchEquiv_mkAut_bfvDecrypt {n m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_v B_sm step : ℕ)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 step (2 * 2 ^ m)) (odd_powMod_five m step) (s i))
      (rotKeys i) (e_rot i))
    (he_rot : ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) •
      BFV.plainLift ((SlotBatching.batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ r : Fin (2 ^ m), |v.coeffs r| ≤ B_v) (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ B_sm)
    (hdec : 2 * (t * (B_v + mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk + n * B_sm) +
      (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkAutomorphKeySwitch b ℓ (Nat.powMod 5 step (2 * 2 ^ m))
      (odd_powMod_five m step) rotKeys ct
    SlotBatching.batchEquiv hm ζ hprim
        (bfvDecrypt t ct' fun i => mkPartial 1 ct' i (s i) (e_sm i)) row col =
      u row (SlotBatching.rotCol step col) := by
  have hcop : Nat.Coprime (Nat.powMod 5 step (2 * 2 ^ m)) (2 ^ m) :=
    (Nat.coprime_two_right.mpr (odd_powMod_five m step)).pow_right m
  dsimp only
  rw [mkAutomorphKeySwitch_bfvDecrypt_eq b ℓ B_ksk B_v B_sm _ (odd_powMod_five m step) hcop
      hq_decomp s rotKeys e_rot hrot he_rot ct _ v e_sm hph hv hsm hdec,
    galoisAutomorph_powMod_five, SlotBatching.batchEquiv_galois_five_pow,
    RingEquiv.apply_symm_apply]

/-- Multi-key BFV CRT row swap using conjugation automorphism `g = 2 * 2 ^ m - 1`. -/
theorem batchEquiv_mkAut_bfvDecrypt_swap {n m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_v B_sm : ℕ)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ i, IsKSK b (s i)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (s i))
      (rotKeys i) (e_rot i))
    (he_rot : ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) •
      BFV.plainLift ((SlotBatching.batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ r : Fin (2 ^ m), |v.coeffs r| ≤ B_v) (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ B_sm)
    (hdec : 2 * (t * (B_v + mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk + n * B_sm) +
      (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkAutomorphKeySwitch b ℓ (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) rotKeys ct
    SlotBatching.batchEquiv hm ζ hprim
        (bfvDecrypt t ct' fun i => mkPartial 1 ct' i (s i) (e_sm i)) row col =
      u row.rev col := by
  have hcop : Nat.Coprime (2 * 2 ^ m - 1) (2 ^ m) :=
    (Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m
  dsimp only
  rw [mkAutomorphKeySwitch_bfvDecrypt_eq b ℓ B_ksk B_v B_sm _ (odd_two_mul_two_pow_sub_one m)
      hcop hq_decomp s rotKeys e_rot hrot he_rot ct _ v e_sm hph hv hsm hdec,
    SlotBatching.batchEquiv_galois_swap, RingEquiv.apply_symm_apply]

/-- Multi-key CKKS complex slot rotation and 1-round partial decryption error bound for
`g = Nat.powMod 5 step (2 * 2 ^ m)`: derives `0 < q` from `hnowrap`, guards `hq_decomp` by
`n ≠ 0 →`, and recovers `z ⟨(j + step) % (2 ^ m / 2), _⟩` within
`(E_in + 2 ^ m * (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk + n * B_sm)) / Δ`. -/
theorem mkAutomorphKeySwitch_ckksDecrypt_error_le {n m q : ℕ} (hm : 1 ≤ m)
    (b ℓ B_ksk B_sm step : ℕ) {Δ M E_in : ℝ} (hΔ : 0 < Δ)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 step (2 * 2 ^ m)) (odd_powMod_five m step) (s i))
      (rotKeys i) (e_rot i))
    (he_rot : ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hM : ∀ j : Fin (2 ^ m / 2), ‖z j‖ ≤ M)
    (hE : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ : ℂ) * z j‖ ≤ E_in)
    (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ B_sm)
    (hnowrap : Δ * M + E_in + (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℝ) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let ct' := mkAutomorphKeySwitch b ℓ (Nat.powMod 5 step (2 * 2 ^ m))
      (odd_powMod_five m step) rotKeys ct
    let target (r : Fin (2 ^ m / 2)) :=
      z ⟨(r.val + step) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩
    ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
        (fun i => mkPartial 1 ct' i (s i) (e_sm i)) j - target j‖ ≤
      (E_in + ((2 ^ m : ℕ) : ℝ) *
        ((mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℝ) + (n : ℝ) * (B_sm : ℝ))) / Δ := by
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, halfDim_pos hm⟩)
  have hE0 : 0 ≤ E_in := (norm_nonneg _).trans (hE ⟨0, halfDim_pos hm⟩)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
    simp only [hq0, Nat.cast_zero, zero_div] at hnowrap
    have hnn : 0 ≤ Δ * M + E_in + (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℝ) +
        (n : ℝ) * (B_sm : ℝ) := by
      have : 0 ≤ Δ * M := mul_nonneg hΔ.le hM0
      have : 0 ≤ (n : ℝ) * (B_sm : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith [Nat.cast_nonneg (α := ℝ) (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk)]
    linarith
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkAutomorphKeySwitch_phase_eq b ℓ 1 B_ksk
    (Nat.powMod 5 step (2 * 2 ^ m)) (odd_powMod_five m step) (fun _ => hq_pos) hq_decomp
    s rotKeys e_rot (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot ct
  let v_aut := galoisAutomorph (Nat.powMod 5 step (2 * 2 ^ m)) (odd_powMod_five m step) v
  let v' := v_aut - e_ks
  let target (r : Fin (2 ^ m / 2)) :=
    z ⟨(r.val + step) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩
  have hemb_aut (r : Fin (2 ^ m / 2)) :
      embedInt hd v_aut r =
        embedInt hd v ⟨(r.val + step) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ := by
    simp only [v_aut, embedInt_apply, galoisAutomorph_powMod_five, mapPoly_galoisAutomorph,
      canonicalEmbed_automorph_five_pow hm]
  have hE_aut (r : Fin (2 ^ m / 2)) : ‖embedInt hd v_aut r - (Δ : ℂ) * target r‖ ≤ E_in := by
    rw [hemb_aut r]
    exact hE _
  have hE' : ∀ r : Fin (2 ^ m / 2), ‖embedInt hd v' r - (Δ : ℂ) * target r‖ ≤
      E_in + ((2 ^ m : ℕ) : ℝ) * (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℝ) := fun r => by
    rw [show embedInt hd v' r - (Δ : ℂ) * target r =
        (embedInt hd v_aut r - (Δ : ℂ) * target r) - embedInt hd e_ks r by
      simp only [v', map_sub, Pi.sub_apply]
      ring]
    exact (norm_sub_le _ _).trans (add_le_add (hE_aut r) (norm_embedInt_le hd e_ks
      (B := (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℝ))
      (fun i => by exact_mod_cast hbd_ks i) r))
  have hdec := mkCKKSDecrypt_approx_error_le hd hΔ s _ v' e_sm target
    (by rw [hph_out, hph, Nat.cast_one, one_smul, ← mapPoly_galoisAutomorph, ← map_sub])
    hsm (fun k => by
      have ha := abs_coeffs_int_le_of_approx hm hΔ.le v_aut target (fun r => hM _) hE_aut k
      have hk : |(e_ks.coeffs k : ℝ)| ≤ (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℝ) := by
        exact_mod_cast hbd_ks k
      have htri : |(v'.coeffs k : ℝ)| ≤ |(v_aut.coeffs k : ℝ)| + |(e_ks.coeffs k : ℝ)| := by
        simp only [v', Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
        exact abs_sub _ _
      linarith) j (hE' j)
  exact hdec.trans_eq (by ring)

/-! ### 3. Multi-Query Proper-Coalition Smudging Simulation -/

/-- Multi-query proper-coalition smudging simulation for `mkAutomorphKeySwitch`: for any proper
corrupted subset `C ≠ Finset.univ` and `Q` ciphertexts with phases `msgs r + castPoly (η • e_in r)`
and `‖e_in r‖_∞ ≤ B_in r`, the combined transcripts of their rotated outputs stay within
`CloseTo` distance `∑ r, (d * (B_in r + mkAutomorphNoiseBound n d b ℓ B_ksk)) / (2 * B_sm + 1)`.
All key, modulus, coprimality, and `hC` premises are guarded by `Q ≠ 0 →`. -/
theorem mkAut_multiCombine_closeTo_of_ne_univ {n d q Q B_sm : ℕ} (b ℓ η B_ksk g : ℕ)
    (hg : Odd g) (hcop : Q ≠ 0 → Nat.Coprime g d)
    (hq_pos : Q ≠ 0 → 0 < q) (hq_decomp : Q ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) d) (rotKeys : Fin n → KeySwitchKey d q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrot : Q ≠ 0 → ∀ i, IsKSK b (s i) (galoisAutomorph g hg (s i)) (rotKeys i)
      fun j => (η : ℤ) • e_rot i j)
    (he_rot : Q ≠ 0 → ∀ i j r, |(e_rot i j).coeffs r| ≤ B_ksk)
    (cts : Fin Q → MKCiphertext n d q) (msgs : Fin Q → Negacyclic (ZMod q) d)
    (e_in : Fin Q → Negacyclic ℤ d) (B_in : Fin Q → ℕ)
    (hphase : ∀ r : Fin Q, (cts r).phase s = msgs r + castPoly ((η : ℤ) • e_in r))
    (he_in : ∀ r : Fin Q, ∀ p : Fin d, |(e_in r).coeffs p| ≤ B_in r)
    (C : Finset (Fin n)) (hC : Q ≠ 0 → C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal η B_sm (fun r => mkAutomorphKeySwitch b ℓ g hg rotKeys (cts r)) s C)
      (mkMultiCombineSim η B_sm (fun r => galoisAutomorph g hg (msgs r)) C)
      ((∑ r : Fin Q,
        (((d * (B_in r + mkAutomorphNoiseBound n d b ℓ B_ksk) : ℕ) : ℝ≥0) /
          (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have heq : mkMultiCombineReal η B_sm
        (fun r => mkAutomorphKeySwitch b ℓ g hg rotKeys (cts r)) s C =
        mkMultiCombineSim η B_sm (fun r => galoisAutomorph g hg (msgs r)) C :=
      PMF.ext fun x => by
        simp only [mkMultiCombineReal, mkMultiCombineSim, PMF.piFin_apply,
          Finset.univ_eq_empty, Finset.prod_empty]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, heq]
    exact CloseTo.refl _
  · have hQ0 : Q ≠ 0 := hQ.ne'
    have hstep (r : Fin Q) := mkAutomorphKeySwitch_phase_and_noise_le b ℓ η B_ksk (B_in r) g hg
      (hcop hQ0) (fun _ => hq_pos hQ0) (fun _ => hq_decomp hQ0) s rotKeys e_rot
      (hrot hQ0) (he_rot hQ0) (cts r) (msgs r) (e_in r) (hphase r) (he_in r)
    choose e_out hph_out hbd_out using hstep
    exact mkMultiCombine_closeTo_of_ne_univ η
      (fun r => mkAutomorphKeySwitch b ℓ g hg rotKeys (cts r)) s
      (fun r => galoisAutomorph g hg (msgs r)) e_out
      (fun r => B_in r + mkAutomorphNoiseBound n d b ℓ B_ksk) hph_out hbd_out C (hC hQ0)

/-! ### 4. Witnesses and Boundary Checks -/

-- W1: 2-party Multi-Key BGV `2 × 2` CRT row rotation (`g = 5`) and row swap (`g = 7`) at
-- `m = 2, d = 4, t = 17, ζ = 2, q = 2 ^ 20` with distinct nonzero secrets `s₀ = X, s₁ = 1 + X`,
-- distinct nonzero masks, nonzero input/key/smudging errors, and non-constant
-- `A = ![![1, 2], ![3, 0]]`.
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q : ℕ := 2 ^ 20
    let s : Fin 2 → Negacyclic (ZMod q) (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![0, 1, 0, 0], Negacyclic.ofCoeffs ![1, 1, 0, 0]]
    let A : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 2], ![3, 0]]
    let mA := (SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim).symm A
    let rotK (g : ℕ) (hg : Odd g) : Fin 2 → KeySwitchKey (2 ^ 2) q 20 := fun i =>
      kskEncrypt 1 (s i) (galoisAutomorph g hg (s i))
        (fun _ => if i = 0 then Negacyclic.ofCoeffs ![1, 2, 0, 0]
          else Negacyclic.ofCoeffs ![2, 0, 1, 0]) (fun _ => (17 : ℤ) • 1)
    let ct : MKCiphertext 2 (2 ^ 2) q :=
      ⟨![Negacyclic.ofCoeffs ![1, 2, 0, 0], Negacyclic.ofCoeffs ![2, 0, 1, 0]],
        castPoly (centerLiftPoly mA + (17 : ℤ) • 1) +
          ∑ i : Fin 2, (![Negacyclic.ofCoeffs ![1, 2, 0, 0],
            Negacyclic.ofCoeffs ![2, 0, 1, 0]] : Fin 2 → Negacyclic (ZMod q) (2 ^ 2)) i * s i⟩
    let e_sm : Fin 2 → Negacyclic ℤ (2 ^ 2) := ![1, -1]
    let ctRot := mkAutomorphKeySwitch 1 20 (Nat.powMod 5 1 (2 * 2 ^ 2))
      (odd_powMod_five 2 1) (rotK _ (odd_powMod_five 2 1)) ct
    let ctSwap := mkAutomorphKeySwitch 1 20 (2 * 2 ^ 2 - 1)
      (odd_two_mul_two_pow_sub_one 2) (rotK _ (odd_two_mul_two_pow_sub_one 2)) ct
    s 0 ≠ s 1 ∧ s 0 ≠ 0 ∧ A 0 ⟨0, by decide⟩ ≠ A 0 ⟨1, by decide⟩ ∧
      A 0 ⟨0, by decide⟩ ≠ A 1 ⟨0, by decide⟩ ∧
      (∀ row col, SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim
        (bgvDecrypt 17 ctRot fun i => mkPartial 17 ctRot i (s i) (e_sm i)) row col =
          A row (SlotBatching.rotCol 1 col)) ∧
      (∀ row col, SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim
        (bgvDecrypt 17 ctSwap fun i => mkPartial 17 ctSwap i (s i) (e_sm i)) row col =
          A row.rev col) := by
  intro _ hprim q s A mA rotK ct e_sm ctRot ctSwap
  have h1_bd : ∀ i : Fin 4, |(1 : Negacyclic ℤ 4).coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hsm_bd : ∀ i r, |(e_sm i).coeffs r| ≤ (1 : ℕ) := fun i r => by
    fin_cases i <;> fin_cases r <;> decide
  have hv_bd : ∀ r : Fin 4, |(centerLiftPoly mA + (17 : ℤ) • (1 : Negacyclic ℤ 4)).coeffs r| ≤
      (25 : ℕ) := fun r =>
    (BGV.abs_encrypt_phase_le mA h1_bd r).trans (by decide)
  have hph : ct.phase s = castPoly (centerLiftPoly mA + (17 : ℤ) • 1) := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  have hmu : castPoly (q := 17) (centerLiftPoly mA + (17 : ℤ) • 1) = mA := by
    rw [map_add, castPoly_centerLiftPoly, show castPoly (q := 17) ((17 : ℤ) • (1 : Negacyclic ℤ _))
      = 0 from castPoly_smul_self 1, add_zero]
  refine ⟨by decide, by decide, by decide, by decide, fun row col => ?_, fun row col => ?_⟩
  · exact batchEquiv_mkAut_bgvDecrypt (m := 2) (t := 17) (q := q) (by decide) 2 hprim
      1 20 1 25 1 1 (fun _ => by decide) s _ (fun _ _ => 1)
      (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => h1_bd) ct _ A e_sm
      hph hmu hv_bd hsm_bd (by decide) row col
  · exact batchEquiv_mkAut_bgvDecrypt_swap (m := 2) (t := 17) (q := q) (by decide) 2 hprim
      1 20 1 25 1 (fun _ => by decide) s _ (fun _ _ => 1)
      (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => h1_bd) ct _ A e_sm
      hph hmu hv_bd hsm_bd (by decide) row col

-- W2: 2-party Multi-Key CKKS complex slot rotation (`g = 5`) at `m = 2, d = 4, n = 2, q = 2 ^ 34,
-- Δ = 2 ^ 20` on `z = ![3, -1]` (`z 0 ≠ z 1`), recovering `![-1, 3]` within `< 1 / 100` (with
-- `B_sm = 1`), plus a separate single-query (`Q = 1`) smudging `CloseTo` bound `< 1` for `C = {0}`
-- at `B_sm = 2000`.
private example :
    let q : ℕ := 2 ^ 34
    let Δ : ℝ := 2 ^ 20
    let z : Fin (2 ^ 2 / 2) → ℂ := ![3, -1]
    let s : Fin 2 → Negacyclic (ZMod q) (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![0, 1, 0, 0], Negacyclic.ofCoeffs ![1, 1, 0, 0]]
    let rotKeys : Fin 2 → KeySwitchKey (2 ^ 2) q 34 := fun i =>
      kskEncrypt 1 (s i) (galoisAutomorph (Nat.powMod 5 1 (2 * 2 ^ 2)) (odd_powMod_five 2 1) (s i))
        (fun _ => if i = 0 then Negacyclic.ofCoeffs ![1, 2, 0, 0]
          else Negacyclic.ofCoeffs ![2, 0, 1, 0]) (fun _ => 1)
    let v : Negacyclic ℤ (2 ^ 2) := encode (m := 2) (by decide) Δ z + 1
    let ct : MKCiphertext 2 (2 ^ 2) q :=
      ⟨![Negacyclic.ofCoeffs ![1, 2, 0, 0], Negacyclic.ofCoeffs ![2, 0, 1, 0]],
        castPoly v + ∑ i : Fin 2, (![Negacyclic.ofCoeffs ![1, 2, 0, 0],
          Negacyclic.ofCoeffs ![2, 0, 1, 0]] : Fin 2 → Negacyclic (ZMod q) (2 ^ 2)) i * s i⟩
    let e_sm : Fin 2 → Negacyclic ℤ (2 ^ 2) := ![1, -1]
    let ctRot := mkAutomorphKeySwitch 1 34 (Nat.powMod 5 1 (2 * 2 ^ 2))
      (odd_powMod_five 2 1) rotKeys ct
    s 0 ≠ s 1 ∧ z ⟨0, by decide⟩ ≠ z ⟨1, by decide⟩ ∧
      (∀ j : Fin (2 ^ 2 / 2),
        ‖mkCKKSDecrypt (pow_ne_zero 2 two_ne_zero) Δ ctRot
            (fun i => mkPartial 1 ctRot i (s i) (e_sm i)) j -
          z ⟨(j.val + 1) % (2 ^ 2 / 2), Nat.mod_lt _ (halfDim_pos (by decide))⟩‖ < 1 / 100) ∧
      ((∑ _r : Fin 1, (((4 * (1 + mkAutomorphNoiseBound 2 4 1 34 1) : ℕ) : ℝ≥0) /
        (2 * 2000 + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0) < 1 ∧
        CloseTo (mkMultiCombineReal 1 2000 (fun _ : Fin 1 => ctRot) s {0})
          (mkMultiCombineSim 1 2000
            (fun _ : Fin 1 => galoisAutomorph (Nat.powMod 5 1 (2 * 2 ^ 2))
              (odd_powMod_five 2 1) (castPoly (encode (m := 2) (by decide) Δ z))) {0})
          (∑ _r : Fin 1, (((4 * (1 + mkAutomorphNoiseBound 2 4 1 34 1) : ℕ) : ℝ≥0) /
            (2 * 2000 + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  intro q Δ z s rotKeys v ct e_sm ctRot
  have h1_bd : ∀ i : Fin 4, |(1 : Negacyclic ℤ 4).coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hsm_bd : ∀ i r, |(e_sm i).coeffs r| ≤ (1 : ℕ) := fun i r => by
    fin_cases i <;> fin_cases r <;> decide
  have hE : ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) v j - (Δ : ℂ) * z j‖ ≤ 6 := fun j =>
    (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 2) (by decide) Δ z 1 (B := 1)
      (fun i => by exact_mod_cast h1_bd i) j).trans (by norm_num)
  have hph : ct.phase s = castPoly v := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  refine ⟨by decide, ?_, fun j => ?_, by norm_num [mkAutomorphNoiseBound], ?_⟩
  · change (3 : ℂ) ≠ -1
    norm_num
  · have hle := mkAutomorphKeySwitch_ckksDecrypt_error_le (m := 2) (q := q) (by decide)
      1 34 1 1 1 (Δ := Δ) (M := 3) (E_in := 6) (by norm_num [Δ]) (fun _ => by decide)
      s rotKeys (fun _ _ => 1) (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => h1_bd)
      ct v z e_sm hph
      (show ∀ k : Fin 2, ‖(![3, -1] : Fin 2 → ℂ) k‖ ≤ 3 from fun k => by fin_cases k <;> norm_num)
      hE hsm_bd (by norm_num [Δ, mkAutomorphNoiseBound]) j
    exact hle.trans_lt (by norm_num [Δ, mkAutomorphNoiseBound])
  · exact mkAut_multiCombine_closeTo_of_ne_univ (n := 2) (d := 4) (q := q) (Q := 1) (B_sm := 2000)
      1 34 1 1 (Nat.powMod 5 1 (2 * 2 ^ 2)) (odd_powMod_five 2 1)
      (fun _ => (Nat.coprime_two_right.mpr (odd_powMod_five 2 1)).pow_right 2)
      (fun _ => by decide) (fun _ => by decide) s rotKeys (fun _ _ => 1)
      (fun _ _ => by simpa only [Nat.cast_one, one_smul] using isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ _ => h1_bd)
      (fun _ => ct) (fun _ => castPoly (encode (m := 2) (by decide) Δ z))
      (fun _ => 1) (fun _ => 1)
      (fun _ => by simpa only [v, map_add, Nat.cast_one, one_smul] using hph)
      (fun _ => h1_bd) {0} (fun _ => by decide)

-- W3: Closed 2-party Multi-Key BFV `2 × 2` CRT row rotation (`g = 5`) and row swap (`g = 7`) at
-- `m = 2, d = 4, t = 17, ζ = 2, q = 2 ^ 20` (`q % t = 16 ≠ 0`, exercising `(q % t) * (t - 1)`).
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q : ℕ := 2 ^ 20
    let s : Fin 2 → Negacyclic (ZMod q) (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![0, 1, 0, 0], Negacyclic.ofCoeffs ![1, 1, 0, 0]]
    let A : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 2], ![3, 0]]
    let mA := (SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim).symm A
    let rotK (g : ℕ) (hg : Odd g) : Fin 2 → KeySwitchKey (2 ^ 2) q 20 := fun i =>
      kskEncrypt 1 (s i) (galoisAutomorph g hg (s i))
        (fun _ => if i = 0 then Negacyclic.ofCoeffs ![1, 2, 0, 0]
          else Negacyclic.ofCoeffs ![2, 0, 1, 0]) (fun _ => 1)
    let ct : MKCiphertext 2 (2 ^ 2) q :=
      ⟨![Negacyclic.ofCoeffs ![1, 2, 0, 0], Negacyclic.ofCoeffs ![2, 0, 1, 0]],
        castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1) +
          ∑ i : Fin 2, (![Negacyclic.ofCoeffs ![1, 2, 0, 0],
            Negacyclic.ofCoeffs ![2, 0, 1, 0]] : Fin 2 → Negacyclic (ZMod q) (2 ^ 2)) i * s i⟩
    let e_sm : Fin 2 → Negacyclic ℤ (2 ^ 2) := ![1, -1]
    let ctRot := mkAutomorphKeySwitch 1 20 (Nat.powMod 5 1 (2 * 2 ^ 2))
      (odd_powMod_five 2 1) (rotK _ (odd_powMod_five 2 1)) ct
    let ctSwap := mkAutomorphKeySwitch 1 20 (2 * 2 ^ 2 - 1)
      (odd_two_mul_two_pow_sub_one 2) (rotK _ (odd_two_mul_two_pow_sub_one 2)) ct
    q % 17 ≠ 0 ∧ s 0 ≠ s 1 ∧
      (∀ row col, SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim
        (bfvDecrypt 17 ctRot fun i => mkPartial 1 ctRot i (s i) (e_sm i)) row col =
          A row (SlotBatching.rotCol 1 col)) ∧
      (∀ row col, SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim
        (bfvDecrypt 17 ctSwap fun i => mkPartial 1 ctSwap i (s i) (e_sm i)) row col =
          A row.rev col) := by
  intro _ hprim q s A mA rotK ct e_sm ctRot ctSwap
  have h1_bd : ∀ i : Fin 4, |(1 : Negacyclic ℤ 4).coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hsm_bd : ∀ i r, |(e_sm i).coeffs r| ≤ (1 : ℕ) := fun i r => by
    fin_cases i <;> fin_cases r <;> decide
  have hph : ct.phase s = castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1) := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  refine ⟨by decide, by decide, fun row col => ?_, fun row col => ?_⟩
  · exact batchEquiv_mkAut_bfvDecrypt (m := 2) (t := 17) (q := q) (by decide) 2 hprim
      1 20 1 1 1 1 (fun _ => by decide) s _ (fun _ _ => 1)
      (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => h1_bd) ct A 1 e_sm
      hph h1_bd hsm_bd (by decide) row col
  · exact batchEquiv_mkAut_bfvDecrypt_swap (m := 2) (t := 17) (q := q) (by decide) 2 hprim
      1 20 1 1 1 (fun _ => by decide) s _ (fun _ _ => 1)
      (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => h1_bd) ct A 1 e_sm
      hph h1_bd hsm_bd (by decide) row col

-- W4: Boundary checks exercising `mkAutomorphKeySwitch_phase_eq` at `n = 0, q = 0, b = 0, ℓ = 0`
-- and `mkAut_multiCombine_closeTo_of_ne_univ` at `Q = 0, q = 0, b = 0, ℓ = 0, C = Finset.univ`.
private example :
    ∀ (ct : MKCiphertext 0 4 0) (rotKeys : Fin 0 → KeySwitchKey 4 0 0)
      (cts : Fin 0 → MKCiphertext 2 4 0) (msgs : Fin 0 → Negacyclic (ZMod 0) 4)
      (s : Fin 2 → Negacyclic (ZMod 0) 4) (rKeys2 : Fin 2 → KeySwitchKey 4 0 0)
      (e_rot : Fin 2 → Fin 0 → Negacyclic ℤ 4),
      (∃ e_ks : Negacyclic ℤ 4,
        (mkAutomorphKeySwitch 0 0 5 (by decide) rotKeys ct).phase Fin.elim0 =
          galoisAutomorph 5 (by decide) (ct.phase Fin.elim0) - castPoly ((1 : ℤ) • e_ks) ∧
        ∀ r : Fin 4, |e_ks.coeffs r| ≤ 0) ∧
      CloseTo
        (mkMultiCombineReal 1 0 (fun r => mkAutomorphKeySwitch 0 0 5 (by decide) rKeys2 (cts r))
          s Finset.univ)
        (mkMultiCombineSim 1 0 (fun r => galoisAutomorph 5 (by decide) (msgs r)) Finset.univ)
        0 := fun ct rotKeys cts msgs s rKeys2 e_rot =>
  ⟨by simpa only [mkAutomorphNoiseBound, zero_mul, Nat.cast_zero, Nat.cast_one]
      using mkAutomorphKeySwitch_phase_eq (n := 0) (d := 4) (q := 0) 0 0 1 0 5 (by decide)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) Fin.elim0 rotKeys (fun i => i.elim0)
        (fun i => i.elim0) (fun i => i.elim0) ct,
   by simpa only [Finset.univ_eq_empty, Finset.sum_empty, ENNReal.coe_zero]
      using mkAut_multiCombine_closeTo_of_ne_univ (n := 2) (d := 4) (q := 0) (Q := 0) (B_sm := 0)
        0 0 1 0 5 (by decide) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) s rKeys2 e_rot (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        cts msgs (fun r => r.elim0) (fun _ => 0) (fun r => r.elim0) (fun r => r.elim0)
        Finset.univ (fun h => (h rfl).elim)⟩

end Cslib.Crypto.RLWE.MultiKey
