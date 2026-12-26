/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Init

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Fault-Tolerant Shamir One-Round Collective Bootstrapping for Threshold RLWE

Formalizes fault-tolerant `(k + 1)`-of-`n` Shamir one-round collective bootstrapping (distributed
modulus refresh `q → Q`) over `Negacyclic (ZMod q) d → Negacyclic (ZMod Q) d` for any qualified
participating set `S` with `k + 1 ≤ S.card` (prime `q > n`, `k < n`), with integer `Δ = n!`
denominator clearing and simultaneous key-switching to arbitrary target shares `s'_share`
satisfying `∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i = (n! : ZMod Q) • s'`
(including fresh prime-`Q` `shamirShare` shares via `sum_lagrangeInt_smul_shamirShare`). Unlike
additive `n`-of-`n` refresh in
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Bootstrap.lean`,
which requires every party to participate, Shamir refresh tolerates up to `n - (k + 1)` offline
parties without altering partial-share generation (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [Shamir1979], [Shoup2000Threshold]):

1. **Generic `η`-scaled Shamir refresh** (`shamirRefreshShare0`, `shamirRefreshShare1`,
   `shamirRefreshCombine`, `shamirRefreshNoiseBound`, `shamirRefresh_phase_and_noise_le`,
   `shamirRefresh_bgvDecrypt_eq`, `shamirRefresh_ckks_slot_error_le`): each party emits in one
   round a mod-`q` share `shamirPartial n η ct s_i e₀_i - castPoly u_i` and a mod-`Q` share
   `a' * ((n! : ZMod Q) • s'_i) - castPoly u_i + castPoly (η • e₁_i)`. Under the no-wrap condition
   `2 * (n! ^ 2 * B_v + S.card * n! ^ 2 * (B_u + η * B₀)) < q`, the integer-Lagrange mask sum
   `∑ i ∈ S, lagrangeInt n S i • u_i` cancels identically in `ℤ`, yielding phase
   `(n!) ^ 2 • v + η • e_tot` with `‖e_tot‖_∞ ≤ S.card * n! ^ 2 * (B₁ + B₀)`. At `η = t` with
   `Nat.Coprime n! t`, `BGV.decrypt` scaled by `((n!) ^ 2)⁻¹` recovers `m` mod `t`; at `η = 1`,
   decoding CKKS at scale `(n!) ^ 2 * Δ` cancels `(n!) ^ 2` cleanly.
2. **Exact-modulus Shamir BFV refresh** (`shamirBfvRefreshShare0`, `shamirBfvRefreshShare1`,
   `shamirBfvRefreshCombine`, `shamirBfvRefreshNoiseBound`, `shamirBfvRefresh_decrypt_eq`): uses
   plaintext masks `u_i : Negacyclic (ZMod t) d` scaled by `BFV.delta q t` and `BFV.delta Q t`,
   decrypting the masked mod-`q` combination via `BFV.decrypt` and resetting the output noise bound
   to `S.card * n! ^ 2 * B₁ + (Q % t) * (n! ^ 2 + S.card * n! ^ 2)`, independent of `B_e`, `B₀`,
   and `q` (reducing to `S.card * n! ^ 2 * B₁` when `t ∣ Q`).
3. **Unconditional mod-`q` share simulation** (`ShamirRefreshModQView`,
   `shamirRefreshModQRealView`, `shamirRefreshModQSimView`, `shamirRefreshModQView_closeTo`): for
   any unauthorized coalition `C ⊆ L` with `L.card = k` and any `S` (including `C ⊈ S`), exposes
   corrupt `(s_i, u_i, e₀_i)` on `C` and all mod-`q` shares `h₀_i` on `S`, simulating without `s`
   or `v` via `multiShamir_closeTo` within
   `(((S \ C).card * d * n! ^ 2 * B_v : ℕ) : ℝ≥0) / (2 * B_u + 1)`.

## Scope

* All correctness bounds are deterministic algebraic phase identities and worst-case `ℓ_∞` bounds
  reusing `shamirShare`, `shamirPartial`, `shamirCombine`, `shamirCombine_scaled_eq`,
  `abs_sum_lagrangeInt_smul_le`, `cancel_unit_factorial_sq`, and `multiShamir_closeTo` directly
  from `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean`.
* The mod-`q` and mod-`Q` shares are emitted simultaneously in one round. The `PMF`-valued views
  and simulator (`shamirRefreshModQRealView`, `shamirRefreshModQSimView`) are `noncomputable` ideal
  distributions with no PPT efficiency witness; the algebraic share/combine definitions are
  computable without memoizing intermediate sums.
* Computational RLWE privacy of the accompanying mod-`Q` shares `h₁_i`, joint `(h₀, h₁)`
  simulation, active/malicious security, share verification, adaptive corruptions, and distributed
  key generation are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshShare0`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshShare1`: simultaneous mod-`q` and mod-`Q` share
  components for `η`-scaled `(k + 1)`-of-`n` Shamir refresh.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshCombine`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshNoiseBound`: combiner and computable `ℓ_∞` noise
  bound `sCard * n! ^ 2 * (B₁ + B₀)` for `η`-scaled Shamir refresh.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshShare0`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshShare1`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshCombine`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefreshNoiseBound`: plaintext-masked Shamir BFV refresh
  shares, combiner, and noise-reset bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.ShamirRefreshModQView`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshModQRealView`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshModQSimView`: mod-`q` adversary view type, real
  distribution, and ideal simulator (independent of `s` and `v`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefresh_phase_and_noise_le`: exact integer mask
  cancellation, phase identity, mod-`η` preservation, and `ℓ_∞` noise bounds for `η`-scaled Shamir
  refresh.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefresh_bgvDecrypt_eq`: exact BGV recovery under `Q` at
  `η = t` when `Nat.Coprime (Nat.factorial n) t`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefresh_ckks_slot_error_le`: slot-local CKKS error bound
  at `η = 1` and scale `(n!) ^ 2 * Δ` (cancelling `(n!) ^ 2`).
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefresh_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvRefresh_decrypt_eq`: BFV `PhaseRel` noise-reset bound
  (independent of `B_e`, `B₀`, and `q`) and exact decryption under `Q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshModQView_closeTo`: unconditional `CloseTo` bound
  between `shamirRefreshModQRealView` and `shamirRefreshModQSimView`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237, pp. 483--501.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565--596.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption
  without Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), 2014, pp. 1--36.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409--437.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [A. Shamir, *How to Share a Secret*][Shamir1979], CACM 22(11), 1979, pp. 612--613.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207--220.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE.CKKS (embedInt norm_embedInt_le)
open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. Private Shared Arithmetic and Lagrange Helpers -/

private theorem abs_natMul_le {z : ℤ} {a b : ℕ} (h : |z| ≤ (b : ℤ)) :
    |(a : ℤ) * z| ≤ (a : ℤ) * (b : ℤ) := by
  rw [abs_mul, Int.abs_natCast]
  exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg a)

private theorem sum_lagrange_delta_smul {d n : ℕ} (S : Finset (Fin n)) (c : ℤ)
    (f : Fin n → Negacyclic ℤ d) :
    ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • (c • f i) =
      c • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • f i := by
  simp_rw [smul_comm (ThresholdRSA.lagrangeInt n S _) c, ← Finset.smul_sum]

private theorem sum_lagrange_castPoly {d Q n : ℕ} (S : Finset (Fin n))
    (f : Fin n → Negacyclic ℤ d) :
    ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • castPoly (q := Q) (f i) =
      castPoly (q := Q) (∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • f i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Int.cast_smul_eq_zsmul (ZMod Q)]

private theorem sum_lagrange_share1_phase {d Q n η : ℕ} (S : Finset (Fin n))
    (s' a' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (u e₁ : Fin n → Negacyclic ℤ d) :
    ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) •
        (a' * ((Nat.factorial n : ZMod Q) • s'_share i) - castPoly (u i) +
          castPoly ((η : ℤ) • e₁ i)) -
        (((Nat.factorial n ^ 2 : ℕ) : ZMod Q) • a') * s' =
      -castPoly (∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • u i) +
        castPoly ((η : ℤ) • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₁ i) := by
  have ha : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) •
        (a' * ((Nat.factorial n : ZMod Q) • s'_share i)) =
      (((Nat.factorial n ^ 2 : ℕ) : ZMod Q) • a') * s' := by
    have hpt i : (ThresholdRSA.lagrangeInt n S i : ZMod Q) •
          (a' * ((Nat.factorial n : ZMod Q) • s'_share i)) =
        (Nat.factorial n : ZMod Q) •
          (a' * ((ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i)) := by
      rw [mul_smul_comm, mul_smul_comm, smul_comm]
    simp_rw [hpt, ← Finset.smul_sum, ← Finset.mul_sum, hs', mul_smul_comm, ← mul_smul, ← sq,
      Nat.cast_pow, smul_mul_assoc]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ha,
    sum_lagrange_castPoly]
  rw [sum_lagrange_delta_smul]
  abel

private theorem plainLift_castPoly_sub {d t K : ℕ} [NeZero t] (P : Negacyclic ℤ d)
    (hP : ∀ l : Fin d, |P.coeffs l| ≤ ((K * (t - 1) : ℕ) : ℤ)) :
    ∃ w : Negacyclic ℤ d,
      P = BFV.plainLift (castPoly (q := t) P) + (t : ℤ) • w ∧
      ∀ l : Fin d, |w.coeffs l| ≤ (K : ℤ) := by
  have ht : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr (NeZero.pos t)
  refine ⟨Negacyclic.ofCoeffs fun l => P.coeffs l / (t : ℤ), ?_, fun l => ?_⟩
  · ext l
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, BFV.plainLift, coeffs_mapPoly,
      Int.coe_castRingHom, ZMod.val_intCast]
    exact (Int.emod_add_mul_ediv (P.coeffs l) (t : ℤ)).symm
  · simp only [abs_le]
    have hPl := abs_le.mp (hP l)
    have hKt : ((K * (t - 1) : ℕ) : ℤ) ≤ (K : ℤ) * (t : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left K (Nat.sub_le t 1)
    exact ⟨Int.le_ediv_of_mul_le ht (by linarith), Int.ediv_le_of_le_mul ht (by linarith)⟩

/-! ### 2. Generic `η`-Scaled Shamir One-Round Refresh -/

/-- Mod-`q` share component of `η`-scaled `(k + 1)`-of-`n` Shamir one-round refresh (sent
simultaneously with `shamirRefreshShare1`): masks `shamirPartial n η ct s_i e₀_i` by `u_i`. -/
@[expose] def shamirRefreshShare0 (n η : ℕ) {d q : ℕ} (ct : Ciphertext d q)
    (s_i : Negacyclic (ZMod q) d) (u_i e₀_i : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  shamirPartial n (η : ℤ) ct s_i e₀_i - castPoly u_i

/-- Mod-`Q` share component of `η`-scaled `(k + 1)`-of-`n` Shamir one-round refresh (sent
simultaneously with `shamirRefreshShare0`): embeds `-u_i + η • e₁_i` under `(a', n! • s'_i)`. -/
@[expose] def shamirRefreshShare1 (n η : ℕ) {d Q : ℕ} (a' s'_i : Negacyclic (ZMod Q) d)
    (u_i e₁_i : Negacyclic ℤ d) : Negacyclic (ZMod Q) d :=
  a' * ((Nat.factorial n : ZMod Q) • s'_i) - castPoly u_i + castPoly ((η : ℤ) • e₁_i)

/-- Combiner for `η`-scaled Shamir one-round refresh over participating set `S`: center-lifts
`shamirCombine S ct h₀` and adds the integer-Lagrange combination of `h₁` into `Ciphertext d Q`. -/
@[expose] def shamirRefreshCombine {d q Q n : ℕ} (S : Finset (Fin n)) (ct : Ciphertext d q)
    (a' : Negacyclic (ZMod Q) d) (h₀ : Fin n → Negacyclic (ZMod q) d)
    (h₁ : Fin n → Negacyclic (ZMod Q) d) : Ciphertext d Q where
  mask := ((Nat.factorial n ^ 2 : ℕ) : ZMod Q) • a'
  body := castPoly (centerLiftPoly (shamirCombine S ct h₀)) +
    ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • h₁ i

/-- Computable worst-case `ℓ_∞` bound `sCard * n! ^ 2 * (B₁ + B₀)` on the additive refresh error
`e_tot` in `shamirRefreshCombine`. -/
@[expose] def shamirRefreshNoiseBound (n sCard B₀ B₁ : ℕ) : ℕ :=
  sCard * Nat.factorial n ^ 2 * (B₁ + B₀)

private theorem shamirCombine_refreshShare0_eq {d q k n η : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (u e₀ : Fin n → Negacyclic ℤ d) :
    shamirCombine S ct
        (fun i => shamirRefreshShare0 n η ct (shamirShare hkn hnq r s i) (u i) (e₀ i)) =
      ((Nat.factorial n ^ 2 : ℕ) : ZMod q) • ct.phase s +
        castPoly (∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • u i) -
        castPoly ((η : ℤ) • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₀ i) := by
  have hps := shamirCombine_scaled_eq (η : ℤ) hkn hnq r s S hS ct e₀
  simp only [shamirCombine, combine, shamirRefreshShare0, smul_sub, Finset.sum_sub_distrib,
    sum_lagrange_castPoly] at hps ⊢
  linear_combination hps

/-- Exact integer mask cancellation, phase identity, mod-`η` preservation, and `ℓ_∞` noise bounds
for `η`-scaled `(k + 1)`-of-`n` Shamir one-round refresh over any `S` with `k + 1 ≤ S.card`. -/
theorem shamirRefresh_phase_and_noise_le {d q Q k n η B_v B_u B₀ B₁ : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (v : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly v)
    (hv : ∀ l : Fin d, |v.coeffs l| ≤ (B_v : ℤ))
    (hu : ∀ i ∈ S, ∀ l : Fin d, |(u i).coeffs l| ≤ (B_u : ℤ))
    (he₀ : ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ))
    (he₁ : ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (hwrap : d ≠ 0 → 2 * (Nat.factorial n ^ 2 * B_v +
      S.card * Nat.factorial n ^ 2 * (B_u + η * B₀)) < q) :
    ∃ e_tot : Negacyclic ℤ d,
      let v' := ((Nat.factorial n ^ 2 : ℕ) : ℤ) • v + (η : ℤ) • e_tot
      (shamirRefreshCombine S ct a'
        (fun i => shamirRefreshShare0 n η ct (shamirShare hkn hnq r s i) (u i) (e₀ i))
        (fun i => shamirRefreshShare1 n η a' (s'_share i) (u i) (e₁ i))).phase s' = castPoly v' ∧
      castPoly (q := η) v' = ((Nat.factorial n ^ 2 : ℕ) : ZMod η) • castPoly (q := η) v ∧
      (∀ l : Fin d, |e_tot.coeffs l| ≤ (shamirRefreshNoiseBound n S.card B₀ B₁ : ℤ)) ∧
      (∀ l : Fin d, |v'.coeffs l| ≤
        ((Nat.factorial n ^ 2 * B_v + η * shamirRefreshNoiseBound n S.card B₀ B₁ : ℕ) : ℤ)) := by
  let F := Nat.factorial n ^ 2
  let sumU := ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • u i
  let sumE0 := ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₀ i
  let sumE10 := ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • (e₁ i - e₀ i)
  let liftVal : Negacyclic ℤ d := (F : ℤ) • v + sumU - (η : ℤ) • sumE0
  have hcl : centerLiftPoly (shamirCombine S ct
      (fun i => shamirRefreshShare0 n η ct (shamirShare hkn hnq r s i) (u i) (e₀ i))) =
      liftVal := by
    have hF : ((F : ℕ) : ZMod q) • castPoly (q := q) v = castPoly ((F : ℤ) • v) := by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_natCast]
    rw [shamirCombine_refreshShare0_eq hkn hnq r s S hS ct u e₀, hphase,
      show castPoly (q := q) liftVal =
        ((F : ℕ) : ZMod q) • castPoly v + castPoly sumU - castPoly ((η : ℤ) • sumE0) by
        simp only [liftVal, map_sub, map_add, hF] |>.symm]
    refine centerLiftPoly_castPoly_eq fun l => ?_
    have h1 := abs_natMul_le (a := F) (hv l)
    have h2 := abs_sum_lagrangeInt_smul_le S u hu l
    have h3 := abs_natMul_le (a := η) (abs_sum_lagrangeInt_smul_le S e₀ he₀ l)
    have hq' : (2 : ℤ) * ((F : ℤ) * B_v +
        (S.card : ℤ) * F * B_u + (η : ℤ) * ((S.card : ℤ) * F * B₀)) < q := by
      have hwl := hwrap (Nat.ne_of_gt (Nat.zero_lt_of_lt l.isLt))
      have : F * B_v + S.card * F * B_u + η * (S.card * F * B₀) =
          F * B_v + S.card * F * (B_u + η * B₀) := by ring
      rw [← this] at hwl
      exact_mod_cast hwl
    simp only [liftVal, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Nat.cast_mul, Nat.cast_pow] at h2 h3
    dsimp only [F, sumU, sumE0] at *
    push_cast at hq' h1 h3 ⊢
    linarith [abs_sub ((Nat.factorial n : ℤ) ^ 2 * v.coeffs l +
        (∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • u i).coeffs l)
      ((η : ℤ) * (∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₀ i).coeffs l),
      abs_add_le ((Nat.factorial n : ℤ) ^ 2 * v.coeffs l)
        ((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • u i).coeffs l)]
  have hetot (l : Fin d) : |sumE10.coeffs l| ≤ (shamirRefreshNoiseBound n S.card B₀ B₁ : ℤ) :=
    abs_sum_lagrangeInt_smul_le S (fun i => e₁ i - e₀ i) (fun i hi r => by
      simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add]
      linarith [abs_sub ((e₁ i).coeffs r) ((e₀ i).coeffs r), he₁ i hi r, he₀ i hi r]) l
  refine ⟨sumE10, ?_, ?_, hetot, fun l => ?_⟩
  · have hph1 := sum_lagrange_share1_phase (η := η) S s' a' s'_share hs' u e₁
    simp only [shamirRefreshCombine, Ciphertext.phase, hcl, shamirRefreshShare1]
    simp only [liftVal, sumU, sumE0, sumE10, F, smul_sub, Finset.sum_sub_distrib, map_add,
      map_sub] at hph1 ⊢
    linear_combination hph1
  · rw [map_add, castPoly_smul_self, add_zero, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod η),
      Int.cast_natCast]
  · simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_mul]
    linarith [abs_add_le ((F : ℤ) * v.coeffs l) ((η : ℤ) * sumE10.coeffs l),
      abs_natMul_le (a := F) (hv l), abs_natMul_le (a := η) (hetot l)]

/-- BGV instantiation of Shamir one-round refresh (`η = t`): when `Nat.Coprime (Nat.factorial n) t`,
decrypting under `Q` and scaling by `((n!) ^ 2)⁻¹` modulo `t` recovers `m` exactly. -/
theorem shamirRefresh_bgvDecrypt_eq {d q Q k n t B_v B_u B₀ B₁ : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ l : Fin d, |v.coeffs l| ≤ (B_v : ℤ))
    (hu : ∀ i ∈ S, ∀ l : Fin d, |(u i).coeffs l| ≤ (B_u : ℤ))
    (he₀ : ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ))
    (he₁ : ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (hwrap : d ≠ 0 → 2 * (Nat.factorial n ^ 2 * B_v +
      S.card * Nat.factorial n ^ 2 * (B_u + t * B₀)) < q)
    (hQ : d ≠ 0 → 2 * (Nat.factorial n ^ 2 * B_v +
      t * shamirRefreshNoiseBound n S.card B₀ B₁) < Q) :
    (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
      BGV.decrypt t s' (shamirRefreshCombine S ct a'
        (fun i => shamirRefreshShare0 n t ct (shamirShare hkn hnq r s i) (u i) (e₀ i))
        (fun i => shamirRefreshShare1 n t a' (s'_share i) (u i) (e₁ i))) = m := by
  obtain ⟨e_tot, hph, hmt, _, hv'⟩ := shamirRefresh_phase_and_noise_le (η := t) hkn hnq r s S hS
    s' s'_share hs' ct a' v u e₀ e₁ hphase hv hu he₀ he₁ hwrap
  rw [hmod] at hmt
  rw [BGV.decrypt_of_phase s' _ _ _ hph hmt fun l => by
    have hQ' : (2 : ℤ) *
        ((Nat.factorial n ^ 2 * B_v + t * shamirRefreshNoiseBound n S.card B₀ B₁ : ℕ) : ℤ) < Q :=
      by exact_mod_cast hQ (Nat.ne_of_gt (Nat.zero_lt_of_lt l.isLt))
    linarith [hv' l]]
  exact cancel_unit_factorial_sq hcop m

/-- CKKS slot-local instantiation of Shamir one-round refresh (`η = 1`): decoding at scale
`(n!) ^ 2 * Δ` cancels the `(n!) ^ 2` denominator-clearing factor completely, yielding slot error
at most `(ε_m + d * (S.card * (B₁ + B₀))) / Δ` whenever `‖embedInt hd v j - Δ * w‖ ≤ ε_m`, along
with the coefficientwise `ℓ_∞` bound on `v'` for checking no-wrap modulo `Q`. -/
theorem shamirRefresh_ckks_slot_error_le {d q Q k n B_v B_u B₀ B₁ : ℕ} [Fact q.Prime]
    (hd : d ≠ 0) (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (v : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (Δ ε_m : ℝ) (hΔ : 0 < Δ) (w : ℂ)
    (hphase : ct.phase s = castPoly v)
    (hv : ∀ l : Fin d, |v.coeffs l| ≤ (B_v : ℤ))
    (hu : ∀ i ∈ S, ∀ l : Fin d, |(u i).coeffs l| ≤ (B_u : ℤ))
    (he₀ : ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ))
    (he₁ : ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (hwrap : 2 * (Nat.factorial n ^ 2 * B_v +
      S.card * Nat.factorial n ^ 2 * (B_u + B₀)) < q)
    (j : Fin (d / 2)) (herr : ‖embedInt hd v j - (Δ : ℂ) * w‖ ≤ ε_m) :
    ∃ v' : Negacyclic ℤ d,
      (shamirRefreshCombine S ct a'
        (fun i => shamirRefreshShare0 n 1 ct (shamirShare hkn hnq r s i) (u i) (e₀ i))
        (fun i => shamirRefreshShare1 n 1 a' (s'_share i) (u i) (e₁ i))).phase s' = castPoly v' ∧
      ‖embedInt hd v' j / (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ : ℂ) - w‖ ≤
        (ε_m + (d : ℝ) * (S.card * (B₁ + B₀) : ℕ)) / Δ ∧
      ∀ l : Fin d, |v'.coeffs l| ≤
        ((Nat.factorial n ^ 2 * B_v + shamirRefreshNoiseBound n S.card B₀ B₁ : ℕ) : ℤ) := by
  obtain ⟨e_tot, hph, _, hetot, hv'⟩ := shamirRefresh_phase_and_noise_le (η := 1) hkn hnq r s S hS
    s' s'_share hs' ct a' v u e₀ e₁ hphase hv hu he₀ he₁
    (fun _ => by simpa only [one_mul] using hwrap)
  let F := Nat.factorial n ^ 2
  have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr (pow_pos (Nat.factorial_pos n) 2)
  have hF_ne : (F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (pow_pos (Nat.factorial_pos n) 2))
  have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  refine ⟨(F : ℤ) • v + (1 : ℤ) • e_tot, hph, ?_,
    fun l => by simpa only [one_mul, Nat.cast_one] using hv' l⟩
  have hsplit : embedInt hd ((F : ℤ) • v + (1 : ℤ) • e_tot) j /
        (((F : ℝ) : ℂ) * (Δ : ℂ)) - w =
      (embedInt hd v j - (Δ : ℂ) * w) / (Δ : ℂ) +
        embedInt hd e_tot j / ((F : ℂ) * (Δ : ℂ)) := by
    rw [one_smul, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
      Complex.ofReal_natCast]
    field_simp
    ring
  have h1 : ‖(embedInt hd v j - (Δ : ℂ) * w) / (Δ : ℂ)‖ ≤ ε_m / Δ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
    exact div_le_div_of_nonneg_right herr hΔ.le
  have h2 : ‖embedInt hd e_tot j / ((F : ℂ) * (Δ : ℂ))‖ ≤
      ((d : ℝ) * (S.card * (B₁ + B₀) : ℕ)) / Δ := by
    have hn := norm_embedInt_le (B := (shamirRefreshNoiseBound n S.card B₀ B₁ : ℝ)) hd e_tot
      (fun l => by exact_mod_cast hetot l) j
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
    refine (div_le_div_of_nonneg_right hn (mul_pos hF_pos hΔ).le).trans_eq ?_
    simp only [shamirRefreshNoiseBound, Nat.cast_mul, F]
    field_simp
  rw [hsplit, add_div]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### 3. Exact-Modulus Shamir BFV One-Round Refresh -/

/-- BFV mod-`q` share component of Shamir one-round refresh (sent simultaneously with
`shamirBfvRefreshShare1`): masks `shamirPartial n 1` by `BFV.delta q t • BFV.plainLift u_i`. -/
@[expose] def shamirBfvRefreshShare0 (n t : ℕ) {d q : ℕ} (ct : Ciphertext d q)
    (s_i : Negacyclic (ZMod q) d) (u_i : Negacyclic (ZMod t) d) (e₀_i : Negacyclic ℤ d) :
    Negacyclic (ZMod q) d :=
  shamirRefreshShare0 n 1 ct s_i ((BFV.delta q t : ℤ) • BFV.plainLift u_i) e₀_i

/-- BFV mod-`Q` share component of Shamir one-round refresh (sent simultaneously with
`shamirBfvRefreshShare0`): embeds `-(BFV.delta Q t • BFV.plainLift u_i) + e₁_i`. -/
@[expose] def shamirBfvRefreshShare1 (n t : ℕ) {d Q : ℕ} (a' s'_i : Negacyclic (ZMod Q) d)
    (u_i : Negacyclic (ZMod t) d) (e₁_i : Negacyclic ℤ d) : Negacyclic (ZMod Q) d :=
  shamirRefreshShare1 n 1 a' s'_i ((BFV.delta Q t : ℤ) • BFV.plainLift u_i) e₁_i

/-- Combiner for Shamir BFV one-round refresh over participating set `S`: decrypts the masked
mod-`q` combination via `BFV.decrypt`, re-encodes at modulus `Q`, and adds the integer-Lagrange
combination of `h₁`. -/
@[expose] def shamirBfvRefreshCombine (t : ℕ) {d q Q n : ℕ} (S : Finset (Fin n))
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (h₀ : Fin n → Negacyclic (ZMod q) d) (h₁ : Fin n → Negacyclic (ZMod Q) d) :
    Ciphertext d Q where
  mask := ((Nat.factorial n ^ 2 : ℕ) : ZMod Q) • a'
  body :=
    castPoly ((BFV.delta Q t : ℤ) • BFV.plainLift (BFV.decrypt t 0 ⟨0, shamirCombine S ct h₀⟩)) +
    ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • h₁ i

/-- Computable worst-case `ℓ_∞` noise-reset bound after `shamirBfvRefreshCombine`, independent of
`B_e`, `B₀`, and `q` (reducing to `sCard * n! ^ 2 * B₁` when `t ∣ Q`). -/
@[expose] def shamirBfvRefreshNoiseBound (t Q n sCard B₁ : ℕ) : ℕ :=
  sCard * Nat.factorial n ^ 2 * B₁ + (Q % t) * (Nat.factorial n ^ 2 + sCard * Nat.factorial n ^ 2)

/-- BFV `PhaseRel` invariant and noise-reset bound for `shamirBfvRefreshCombine`: whenever the
masked mod-`q` threshold `hq` holds, the refreshed ciphertext encrypts `(n!) ^ 2 • plainLift m`
under `s'` with noise at most `shamirBfvRefreshNoiseBound t Q n S.card B₁`, independent of `B_e`,
`B₀`, and `q`. -/
theorem shamirBfvRefresh_phase_and_noise_le {d t q Q k n B_e B₀ B₁ : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hphase : BFV.PhaseRel t s ct (BFV.plainLift m) e)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (he₀ : ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ))
    (he₁ : ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (hq : d ≠ 0 → 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B₀) +
      (q % t) * ((Nat.factorial n ^ 2 + S.card * Nat.factorial n ^ 2) * (t - 1))) < q) :
    ∃ e_out : Negacyclic ℤ d,
      BFV.PhaseRel t s' (shamirBfvRefreshCombine t S ct a'
        (fun i => shamirBfvRefreshShare0 n t ct (shamirShare hkn hnq r s i) (u i) (e₀ i))
        (fun i => shamirBfvRefreshShare1 n t a' (s'_share i) (u i) (e₁ i)))
        (((Nat.factorial n ^ 2 : ℕ) : ℤ) • BFV.plainLift m) e_out ∧
      ∀ l : Fin d, |e_out.coeffs l| ≤ (shamirBfvRefreshNoiseBound t Q n S.card B₁ : ℤ) := by
  let F := Nat.factorial n ^ 2
  let uLift : Fin n → Negacyclic ℤ d := fun i => BFV.plainLift (u i)
  let sumU := ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • uLift i
  let P : Negacyclic ℤ d := (F : ℤ) • BFV.plainLift m + sumU
  have hP_bd (l : Fin d) : |P.coeffs l| ≤ (((F + S.card * F) * (t - 1) : ℕ) : ℤ) := by
    have hm := abs_natMul_le (a := F) (BFV.abs_plainLift_le m l)
    have hu := abs_sum_lagrangeInt_smul_le S uLift (fun i _ => BFV.abs_plainLift_le (u i)) l
    simp only [P, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_mul, Nat.cast_add] at hu ⊢
    linarith [abs_add_le ((F : ℤ) * (BFV.plainLift m).coeffs l) (sumU.coeffs l)]
  have hdec0 : BFV.decrypt t 0 ⟨0, shamirCombine S ct
      (fun i => shamirBfvRefreshShare0 n t ct (shamirShare hkn hnq r s i) (u i) (e₀ i))⟩ =
      castPoly (q := t) P := by
    refine BFV.decrypt_correct_int 0 _ P
      ((F : ℤ) • e - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₀ i) ?_ fun l => ?_
    · rw [Ciphertext.phase, mul_zero, sub_zero,
        show (fun i => shamirBfvRefreshShare0 n t ct (shamirShare hkn hnq r s i) (u i) (e₀ i)) =
          fun i => shamirRefreshShare0 n 1 ct (shamirShare hkn hnq r s i)
            ((BFV.delta q t : ℤ) • uLift i) (e₀ i) from rfl,
        shamirCombine_refreshShare0_eq hkn hnq r s S hS ct _ e₀, sum_lagrange_delta_smul, hphase]
      ext l
      simp only [P, sumU, F, Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, coeffs_mapPoly, Int.coe_castRingHom, smul_eq_mul,
        Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring
    · have h2 := abs_sum_lagrangeInt_smul_le S e₀ he₀ l
      have hq' : (2 : ℤ) * ((t : ℤ) * ((F : ℤ) * B_e + (S.card : ℤ) * F * B₀) +
          ((q % t : ℕ) : ℤ) * (((F + S.card * F) * (t - 1) : ℕ) : ℤ)) < q := by
        exact_mod_cast hq (Nat.ne_of_gt (Nat.zero_lt_of_lt l.isLt))
      have hPl := hP_bd l
      dsimp only [F] at *
      simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Nat.cast_mul, Nat.cast_add] at h2 hq' hPl ⊢
      nlinarith [abs_sub (((Nat.factorial n ^ 2 : ℕ) : ℤ) * e.coeffs l)
        ((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₀ i).coeffs l),
        abs_natMul_le (a := Nat.factorial n ^ 2) (he l),
        Int.natCast_nonneg t, Int.natCast_nonneg (q % t)]
  obtain ⟨w, hw_eq, hw_bd⟩ := plainLift_castPoly_sub P hP_bd
  refine ⟨∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₁ i + ((Q % t : ℕ) : ℤ) • w, ?_, fun l => ?_⟩
  · have hph1 := sum_lagrange_share1_phase (η := 1) S s' a' s'_share hs'
      (fun i => (BFV.delta Q t : ℤ) • uLift i) e₁
    have hkill := congrArg (castPoly (q := Q) ∘ ((BFV.delta Q t : ℤ) • ·))
      (show BFV.plainLift (castPoly (q := t) P) - sumU =
        (F : ℤ) • BFV.plainLift m - (t : ℤ) • w by linear_combination -hw_eq)
    simp only [Function.comp_apply, smul_sub, map_sub, BFV.castPoly_delta_mul_t (M := Q) w,
      sub_neg_eq_add] at hkill
    rw [sum_lagrange_delta_smul] at hph1
    simp only [BFV.PhaseRel, shamirBfvRefreshCombine, Ciphertext.phase, hdec0,
      shamirBfvRefreshShare1, shamirRefreshShare1]
    simp only [map_add, Nat.cast_one, one_smul] at hph1 ⊢
    linear_combination hph1 + hkill
  · have h1 := abs_sum_lagrangeInt_smul_le S e₁ he₁ l
    have h2 := abs_natMul_le (a := Q % t) (hw_bd l)
    simp only [F, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, shamirBfvRefreshNoiseBound, Nat.cast_add, Nat.cast_mul] at h1 h2 ⊢
    linarith [abs_add_le ((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₁ i).coeffs l)
      (((Q % t : ℕ) : ℤ) * w.coeffs l)]

/-- Exact decryption correctness of `shamirBfvRefreshCombine` under `s'` (scaling by `((n!) ^ 2)⁻¹`
modulo `t`): the refreshed noise bound is independent of `B_e`, `B₀`, and `q`. -/
theorem shamirBfvRefresh_decrypt_eq {d t q Q k n B_e B₀ B₁ : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (ct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hphase : BFV.PhaseRel t s ct (BFV.plainLift m) e)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (he₀ : ∀ i ∈ S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (B₀ : ℤ))
    (he₁ : ∀ i ∈ S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (hq : d ≠ 0 → 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B₀) +
      (q % t) * ((Nat.factorial n ^ 2 + S.card * Nat.factorial n ^ 2) * (t - 1))) < q)
    (hQ : d ≠ 0 → 2 * (t * shamirBfvRefreshNoiseBound t Q n S.card B₁ +
      (Q % t) * (Nat.factorial n ^ 2 * (t - 1))) < Q) :
    (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
      BFV.decrypt t s' (shamirBfvRefreshCombine t S ct a'
        (fun i => shamirBfvRefreshShare0 n t ct (shamirShare hkn hnq r s i) (u i) (e₀ i))
        (fun i => shamirBfvRefreshShare1 n t a' (s'_share i) (u i) (e₁ i))) = m := by
  obtain ⟨e_out, hph, he_out⟩ := shamirBfvRefresh_phase_and_noise_le hkn hnq r s S hS s' s'_share
    hs' ct a' m e u e₀ e₁ hphase he he₀ he₁ hq
  have hdec := BFV.decrypt_correct_int s' _ (((Nat.factorial n ^ 2 : ℕ) : ℤ) • BFV.plainLift m)
    e_out hph fun l => by
      have hm := mul_le_mul_of_nonneg_left (BFV.abs_plainLift_le m l)
        (Int.natCast_nonneg (Nat.factorial n ^ 2))
      have hQ' : (2 : ℤ) * ((t : ℤ) * (shamirBfvRefreshNoiseBound t Q n S.card B₁ : ℤ) +
          ((Q % t : ℕ) : ℤ) * ((Nat.factorial n ^ 2 * (t - 1) : ℕ) : ℤ)) < Q := by
        exact_mod_cast hQ (Nat.ne_of_gt (Nat.zero_lt_of_lt l.isLt))
      simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
        Nat.cast_mul] at hQ' ⊢
      nlinarith [he_out l, Int.natCast_nonneg t, Int.natCast_nonneg (Q % t)]
  rw [hdec, map_zsmul, BFV.castPoly_plainLift, ← Int.cast_smul_eq_zsmul (ZMod t), Int.cast_natCast]
  exact cancel_unit_factorial_sq hcop m

/-! ### 4. Unconditional Mod-`q` Share Simulation -/

/-- Adversary view of the mod-`q` share component of `η`-scaled Shamir one-round refresh: corrupt
triples `(s_i, u_i, e₀_i)` for `i ∈ C` paired with all mod-`q` shares `h₀_i` for `i ∈ S`
(excluding the accompanying mod-`Q` shares). -/
abbrev ShamirRefreshModQView (d q : ℕ) {n : ℕ} (S C : Finset (Fin n)) : Type :=
  (C → Negacyclic (ZMod q) d × Negacyclic ℤ d × Negacyclic ℤ d) × (S → Negacyclic (ZMod q) d)

/-- Real mod-`q` share view of `η`-scaled Shamir one-round refresh: draws fresh Shamir randomness,
independent integer masks in `[-B_u, B_u]^d`, and independent smudging errors in `[-B₀, B₀]^d` on
`C` and `S \ C`, exposing corrupt triples on `C` and all `h₀_i` on `S`. -/
@[expose] noncomputable def shamirRefreshModQRealView {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (η B_u B₀ : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (S C : Finset (Fin n)) :
    PMF (ShamirRefreshModQView d q S C) :=
  (PMF.uniformOfFintype (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
    let shares := shamirShare hkn hnq r s
    (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_u).bind fun u_H =>
      (piFintype fun _ : C => polyUniformPMF d B_u).bind fun u_C =>
        (piFintype fun _ : C => polyUniformPMF d B₀).bind fun e_C =>
          (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B₀).map fun e_H =>
            (fun i : C => (shares i.val, u_C i, e_C i),
             fun i : S =>
               if hi : i.val ∈ C then
                 shamirRefreshShare0 n η ct (shares i.val) (u_C ⟨i.val, hi⟩) (e_C ⟨i.val, hi⟩)
               else
                 let j : ↥(S \ C) := ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
                 shamirRefreshShare0 n η ct (shares i.val) (u_H j) (e_H j))

/-- Simulated mod-`q` share view of `η`-scaled Shamir one-round refresh using padding set `L ⊇ C`
(`L.card = k`) via `multiShamirSim` with target `0`: depends only on `(ct, S, C, L, hCL)` and
parameters `(η, B_u, B₀)`, not on `s` or `v`. -/
@[expose] noncomputable def shamirRefreshModQSimView {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (η B_u B₀ : ℕ)
    (ct : Ciphertext d q) (S C L : Finset (Fin n)) (hCL : C ⊆ L) :
    PMF (ShamirRefreshModQView d q S C) :=
  (multiShamirSim hkn hnq (-1) B_u ![ct] ![0] S C L hCL).bind fun tr =>
    (piFintype fun _ : C => polyUniformPMF d B_u).bind fun u_C =>
      (piFintype fun _ : C => polyUniformPMF d B₀).bind fun e_C =>
        (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B₀).map fun e_H =>
          (fun i : C => (tr.1 i, u_C i, e_C i),
           fun i : S =>
             if hi : i.val ∈ C then
               shamirRefreshShare0 n η ct (tr.1 ⟨i.val, hi⟩) (u_C ⟨i.val, hi⟩) (e_C ⟨i.val, hi⟩)
             else
               let j : ↥(S \ C) := ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
               tr.2 0 j + castPoly ((η : ℤ) • e_H j))

/-- Unconditional `CloseTo` closeness of `shamirRefreshModQRealView` and `shamirRefreshModQSimView`
for every unauthorized coalition `C ⊆ L` with `L.card = k` and every `S` (including `C ⊈ S`),
reusing `multiShamir_closeTo` directly. -/
theorem shamirRefreshModQView_closeTo {d q k n B_v : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (η B_u B₀ : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k)
    (hphase : ct.phase s = castPoly v)
    (hv : ∀ l : Fin d, |v.coeffs l| ≤ (B_v : ℤ)) :
    CloseTo (shamirRefreshModQRealView hkn hnq η B_u B₀ s ct S C)
      (shamirRefreshModQSimView hkn hnq η B_u B₀ ct S C L hCL)
      ((((S \ C).card * d * Nat.factorial n ^ 2 * B_v : ℕ) : ℝ≥0) / (2 * B_u + 1) : ℝ≥0) := by
  let post (tr : (C → Negacyclic (ZMod q) d) × (Fin 1 → ↥(S \ C) → Negacyclic (ZMod q) d)) :
      PMF (ShamirRefreshModQView d q S C) :=
    (piFintype fun _ : C => polyUniformPMF d B_u).bind fun u_C =>
      (piFintype fun _ : C => polyUniformPMF d B₀).bind fun e_C =>
        (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B₀).map fun e_H =>
          (fun i : C => (tr.1 i, u_C i, e_C i),
           fun i : S =>
             if hi : i.val ∈ C then
               shamirRefreshShare0 n η ct (tr.1 ⟨i.val, hi⟩) (u_C ⟨i.val, hi⟩) (e_C ⟨i.val, hi⟩)
             else
               let j : ↥(S \ C) := ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
               tr.2 0 j + castPoly ((η : ℤ) • e_H j))
  have heval {α β : Type} (μ : PMF α) (g : α → PMF β) :
      (piFintype fun _ : Fin 1 => μ).bind (fun f => g (f 0)) = μ.bind g := by
    calc (piFintype fun _ : Fin 1 => μ).bind (fun f => g (f 0))
        = ((piFin fun _ : Fin 1 => μ).map (fun v => v 0)).bind g := by
          rw [piFintype_eq_map_piFin _ (Equiv.refl (Fin 1)), _root_.PMF.bind_map,
            _root_.PMF.bind_map]
          rfl
      _ = μ.bind g := by rw [PMF.piFin_map_eval]
  have hreal : shamirRefreshModQRealView hkn hnq η B_u B₀ s ct S C =
      (multiShamirReal hkn hnq (-1) B_u s ![ct] S C).bind post := by
    rw [shamirRefreshModQRealView, multiShamirReal, _root_.PMF.bind_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [_root_.PMF.bind_map]
    refine Eq.trans (b := (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_u).bind fun u_H =>
      post (fun i : C => shamirShare hkn hnq r s i.val,
        fun cIdx i => shamirPartial n (-1) (![ct] cIdx) (shamirShare hkn hnq r s i.val)
          (u_H i))) ?_ ?_
    swap
    · exact (heval (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_u)
        (fun u_H => post (fun i : C => shamirShare hkn hnq r s i.val,
          fun cIdx i => shamirPartial n (-1) (![ct] cIdx) (shamirShare hkn hnq r s i.val)
            (u_H i)))).symm
    dsimp only [post]
    refine congrArg _ (funext fun u_H => congrArg _ (funext fun u_C =>
      congrArg _ (funext fun e_C => congrArg (_root_.PMF.map · _) (funext fun e_H =>
        Prod.ext rfl (funext fun i => ?_)))))
    by_cases hi : i.val ∈ C
    · simp [hi]
    · simp only [hi, ↓reduceDIte, Matrix.cons_val_zero, shamirRefreshShare0, shamirPartial,
        partialScaled, neg_one_smul, map_neg]
      abel
  rw [hreal, show shamirRefreshModQSimView hkn hnq η B_u B₀ ct S C L hCL =
    (multiShamirSim hkn hnq (-1) B_u ![ct] ![0] S C L hCL).bind post from rfl]
  have hms := multiShamir_closeTo (Q := 1) hkn hnq (-1) B_u s ![ct] ![0] ![-v] ![B_v] S C L hCL hL
    (fun cIdx => by
      fin_cases cIdx
      simp [hphase])
    (fun cIdx l => by
      fin_cases cIdx
      simpa using hv l)
  simpa only [Fin.sum_univ_one, Matrix.cons_val_zero] using CloseTo.bind_left hms post

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private theorem poly_const_le {d : ℕ} (c : Fin d → ℤ) (B : ℕ) (h : ∀ l, |c l| ≤ (B : ℤ))
    (l : Fin d) : |(Negacyclic.ofCoeffs c).coeffs l| ≤ (B : ℤ) := by
  simpa [Negacyclic.coeffs_ofCoeffs] using h l

-- W1: `n = 3, k = 1, S = {0, 2}` (missing offline party `1`), `d = 2`, prime `q = 2011` and prime
-- `Q = 4001` (`q % 5 = Q % 5 = 1`), simultaneous key-switching `s → s'` (`s ≠ s'`), proving BGV
-- (`t = 5`), CKKS (`Δ = 1000`, `ε_m = 1`, refreshed slot error `≤ 9 / 1000`), and BFV refresh with
-- non-vacuous noise bounds strictly `< q / 2` and `< Q / 2`.
private example :
    ∃ (hq : Fact (Nat.Prime 2011)) (hQ : Fact (Nat.Prime 4001)),
      let _ := hq
      let _ := hQ
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 2011 := by decide
      let hnQ : 3 < 4001 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {0, 2}
      let s : Negacyclic (ZMod 2011) 2 := Negacyclic.ofCoeffs ![7, 3]
      let s' : Negacyclic (ZMod 4001) 2 := Negacyclic.ofCoeffs ![11, 5]
      let r : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 4
      let r' : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnQ) := fun _ _ => 9
      let sh := shamirShare hkn hnq r s
      let sh' := shamirShare hkn hnQ r' s'
      let a : Negacyclic (ZMod 2011) 2 := Negacyclic.ofCoeffs ![13, 2]
      let a' : Negacyclic (ZMod 4001) 2 := Negacyclic.ofCoeffs ![17, 6]
      let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![7, 3]
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 3]
      let u : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
      let uM : Fin 3 → Negacyclic (ZMod 5) 2 := fun _ => Negacyclic.ofCoeffs ![1, 4]
      let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
      let e₀ : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
      let e₁ : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![-1, 1]
      let ct : Ciphertext 2 2011 := ⟨a, a * s + castPoly v⟩
      let ctB : Ciphertext 2 2011 :=
        ⟨a, a * s + castPoly ((BFV.delta 2011 5 : ℤ) • BFV.plainLift m + e)⟩
      let w : ℂ := (embedInt (by decide : (2 : ℕ) ≠ 0) v 0 - 1) / (1000 : ℂ)
      Nat.factorial 3 ^ 2 * 7 + 5 * shamirRefreshNoiseBound 3 S.card 1 1 < 4001 / 2 ∧
      shamirBfvRefreshNoiseBound 5 4001 3 S.card 1 < 4001 / 2 ∧
      (((ZMod.unitOfCoprime (Nat.factorial 3 ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod 5)ˣ) : ZMod 5) •
        BGV.decrypt 5 s' (shamirRefreshCombine S ct a'
          (fun i => shamirRefreshShare0 3 5 ct (sh i) (u i) (e₀ i))
          (fun i => shamirRefreshShare1 3 5 a' (sh' i) (u i) (e₁ i))) = m ∧
      (∃ v' : Negacyclic ℤ 2,
        (shamirRefreshCombine S ct a'
          (fun i => shamirRefreshShare0 3 1 ct (sh i) (u i) (e₀ i))
          (fun i => shamirRefreshShare1 3 1 a' (sh' i) (u i) (e₁ i))).phase s' = castPoly v' ∧
        ‖embedInt (by decide : (2 : ℕ) ≠ 0) v' 0 /
          (((Nat.factorial 3 ^ 2 : ℕ) : ℝ) * 1000 : ℂ) - w‖ ≤ 9 / 1000) ∧
      (((ZMod.unitOfCoprime (Nat.factorial 3 ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod 5)ˣ) : ZMod 5) •
        BFV.decrypt 5 s' (shamirBfvRefreshCombine 5 S ctB a'
          (fun i => shamirBfvRefreshShare0 3 5 ctB (sh i) (uM i) (e₀ i))
          (fun i => shamirBfvRefreshShare1 3 5 a' (sh' i) (uM i) (e₁ i))) = m := by
  have hq : Fact (Nat.Prime 2011) := ⟨by norm_num⟩
  have hQ : Fact (Nat.Prime 4001) := ⟨by norm_num⟩
  let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![7, 3]
  let u : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
  let e₀ : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
  let e₁ : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![-1, 1]
  let w : ℂ := (embedInt (by decide : (2 : ℕ) ≠ 0) v 0 - 1) / (1000 : ℂ)
  refine ⟨hq, hQ, by decide, by decide, ?_, ?_, ?_⟩
  · exact shamirRefresh_bgvDecrypt_eq (d := 2) (q := 2011) (Q := 4001) (k := 1) (n := 3) (t := 5)
      (B_v := 7) (B_u := 1) (B₀ := 1) (B₁ := 1) (by decide) (by decide) (by decide) _ _ {0, 2}
      (by decide) _ _ (sum_lagrangeInt_smul_shamirShare _ _ _ _ _ (by decide)) _ _ v _ u e₀ e₁
      (by simp [Ciphertext.phase, v]) (by decide) (poly_const_le _ 7 (by decide))
      (fun _ _ => poly_const_le _ 1 (by decide)) (fun _ _ => poly_const_le _ 1 (by decide))
      (fun _ _ => poly_const_le _ 1 (by decide)) (fun _ => by decide) (fun _ => by decide)
  · obtain ⟨v', hph, herr, _⟩ := shamirRefresh_ckks_slot_error_le (d := 2) (q := 2011) (Q := 4001)
      (k := 1) (n := 3) (B_v := 7) (B_u := 1) (B₀ := 1) (B₁ := 1) (by decide) (by decide)
      (by decide) (fun _ _ => 4) (Negacyclic.ofCoeffs ![7, 3]) ({0, 2} : Finset (Fin 3))
      (by decide) (Negacyclic.ofCoeffs ![11, 5])
      (shamirShare (k := 1) (n := 3) (by decide) (by decide) (fun _ _ => 9)
        (Negacyclic.ofCoeffs ![11, 5]))
      (sum_lagrangeInt_smul_shamirShare (k := 1) (n := 3) (by decide) (by decide) _ _ _ (by decide))
      ⟨Negacyclic.ofCoeffs ![13, 2], Negacyclic.ofCoeffs ![13, 2] * Negacyclic.ofCoeffs ![7, 3] +
        castPoly v⟩ (Negacyclic.ofCoeffs ![17, 6]) v u e₀ e₁ 1000 1 (by norm_num) w
      (by simp [Ciphertext.phase]) (poly_const_le _ 7 (by decide))
      (fun _ _ => poly_const_le _ 1 (by decide)) (fun _ _ => poly_const_le _ 1 (by decide))
      (fun _ _ => poly_const_le _ 1 (by decide)) (by decide) 0 (by
        have h : ((1000 : ℝ) : ℂ) * w = embedInt (by decide : (2 : ℕ) ≠ 0) v 0 - 1 := by
          dsimp only [w]
          push_cast
          field_simp
        rw [h]
        norm_num)
    exact ⟨v', hph, herr.trans (by norm_num)⟩
  · exact shamirBfvRefresh_decrypt_eq (d := 2) (t := 5) (q := 2011) (Q := 4001) (k := 1) (n := 3)
      (B_e := 1) (B₀ := 1) (B₁ := 1) (by decide) (by decide) (by decide) _ _ {0, 2} (by decide) _ _
      (sum_lagrangeInt_smul_shamirShare _ _ _ _ _ (by decide)) _ _ _ (Negacyclic.ofCoeffs ![1, 0])
      _ e₀ e₁ (by simp [BFV.PhaseRel, Ciphertext.phase]) (poly_const_le _ 1 (by decide))
      (fun _ _ => poly_const_le _ 1 (by decide)) (fun _ _ => poly_const_le _ 1 (by decide))
      (fun _ => by decide) (fun _ => by decide)

-- W2: Simulation witness at `n = 3, k = 1, S = {0, 2}, C = {1} ⊈ S` (offline corrupt party),
-- `L = {1}`, `d = 2, q = 2011, B_v = 7, B_u = 1000, B₀ = 1`: distance `1008 / 2001 < 1`.
private example :
    ∃ hq : Fact (Nat.Prime 2011),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 2011 := by decide
      let s : Negacyclic (ZMod 2011) 2 := Negacyclic.ofCoeffs ![7, 3]
      let a : Negacyclic (ZMod 2011) 2 := Negacyclic.ofCoeffs ![13, 2]
      let ct : Ciphertext 2 2011 := ⟨a, a * s + castPoly (Negacyclic.ofCoeffs ![7, 3])⟩
      let ε : ℝ≥0 := (((({0, 2} : Finset (Fin 3)) \ {1}).card * 2 * Nat.factorial 3 ^ 2 * 7 : ℕ) :
        ℝ≥0) / (2 * 1000 + 1)
      ε < 1 ∧
      CloseTo (shamirRefreshModQRealView hkn hnq 5 1000 1 s ct {0, 2} {1})
        (shamirRefreshModQSimView hkn hnq 5 1000 1 ct {0, 2} {1} {1} (by decide)) ε := by
  have hq : Fact (Nat.Prime 2011) := ⟨by norm_num⟩
  refine ⟨hq, ?_, ?_⟩
  · norm_num [show (({0, 2} : Finset (Fin 3)) \ {1}).card = 2 by decide, Nat.factorial]
  · exact shamirRefreshModQView_closeTo (d := 2) (q := 2011) (k := 1) (n := 3) (B_v := 7)
      (by decide) (by decide) 5 1000 1 _ _ (Negacyclic.ofCoeffs ![7, 3]) {0, 2} {1} {1}
      (by decide) (by decide) (by simp [Ciphertext.phase]) (poly_const_le _ 7 (by decide))

-- W3: Boundary `d = 0` at `n = 1, k = 0, S = {0}, q = 2, Q = 3, t = 1` with universal inputs and
-- arbitrary noise bounds (all `hwrap`/`hq`/`hQ` guards are vacuous at `d = 0`).
private example (B_v B_u B₀ B₁ B_e : ℕ) (ct : Ciphertext 0 2) (a' s' : Negacyclic (ZMod 3) 0)
    (s : Negacyclic (ZMod 2) 0) (v : Negacyclic ℤ 0) (m : Negacyclic (ZMod 1) 0)
    (u e₀ e₁ : Fin 1 → Negacyclic ℤ 0) (uM : Fin 1 → Negacyclic (ZMod 1) 0) :
    ∃ hq : Fact (Nat.Prime 2),
      let _ := hq
      let sh := shamirShare (by decide : 0 < 1) (by decide : 1 < 2) (fun i => i.elim0) s
      (∃ e_tot : Negacyclic ℤ 0,
        (shamirRefreshCombine {0} ct a'
          (fun i => shamirRefreshShare0 1 1 ct (sh i) (u i) (e₀ i))
          (fun i => shamirRefreshShare1 1 1 a' s' (u i) (e₁ i))).phase s' =
          castPoly (((Nat.factorial 1 ^ 2 : ℕ) : ℤ) • v + (1 : ℤ) • e_tot) ∧
        ∀ l : Fin 0, |e_tot.coeffs l| ≤ (shamirRefreshNoiseBound 1 1 B₀ B₁ : ℤ)) ∧
      BGV.decrypt 1 s' (shamirRefreshCombine {0} ct a'
        (fun i => shamirRefreshShare0 1 1 ct (sh i) (u i) (e₀ i))
        (fun i => shamirRefreshShare1 1 1 a' s' (u i) (e₁ i))) = m ∧
      BFV.decrypt 1 s' (shamirBfvRefreshCombine 1 {0} ct a'
        (fun i => shamirBfvRefreshShare0 1 1 ct (sh i) (uM i) (e₀ i))
        (fun i => shamirBfvRefreshShare1 1 1 a' s' (uM i) (e₁ i))) = m := by
  have hq : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0 {R : Type} (x y : Negacyclic R 0) : x = y := Negacyclic.ext (funext fun l => l.elim0)
  have hvac {P : Prop} : 0 ≠ 0 → P := fun h => absurd rfl h
  have h1 := shamirRefresh_phase_and_noise_le (η := 1) (B_v := B_v) (B_u := B_u) (B₀ := B₀)
    (B₁ := B₁) (by decide : 0 < 1) (by decide : 1 < 2) (fun i => i.elim0) s {0} (by decide) s'
    (fun _ => s') (h0 _ _) ct a' v u e₀ e₁ (h0 _ _) (fun l => l.elim0) (fun _ _ l => l.elim0)
    (fun _ _ l => l.elim0) (fun _ _ l => l.elim0) hvac
  obtain ⟨e_tot, hph, _, hetot, _⟩ := h1
  refine ⟨hq, ⟨e_tot, hph, hetot⟩, ?_, ?_⟩
  · have hbgv := shamirRefresh_bgvDecrypt_eq (B_v := B_v) (B_u := B_u) (B₀ := B₀) (B₁ := B₁)
      (by decide : 0 < 1) (by decide : 1 < 2) (by decide : Nat.Coprime (Nat.factorial 1) 1)
      (fun i => i.elim0) s {0} (by decide) s' (fun _ => s') (h0 _ _) ct a' v m u e₀ e₁
      (h0 _ _) (h0 _ _) (fun l => l.elim0) (fun _ _ l => l.elim0)
      (fun _ _ l => l.elim0) (fun _ _ l => l.elim0) hvac hvac
    exact (h0 _ _).trans hbgv
  · have hbfv := shamirBfvRefresh_decrypt_eq (B_e := B_e) (B₀ := B₀) (B₁ := B₁)
      (by decide : 0 < 1) (by decide : 1 < 2) (by decide : Nat.Coprime (Nat.factorial 1) 1)
      (fun i => i.elim0) s {0} (by decide) s' (fun _ => s') (h0 _ _) ct a' m 0 uM e₀ e₁
      (h0 _ _) (fun l => l.elim0) (fun _ _ l => l.elim0)
      (fun _ _ l => l.elim0) hvac hvac
    exact (h0 _ _).trans hbfv

end Cslib.Crypto.RLWE.ThresholdFHE
