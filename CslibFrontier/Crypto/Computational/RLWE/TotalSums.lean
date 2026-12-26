/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packed Encrypted Inner Products and CKKS Homomorphic Slot Total Sums

Composes the shared arbitrary-step doubling summation engine (`totalSumsPoly`, `totalSumsCt`,
`totalSumsCt_phase_eq`, `totalSumsCt_phase_and_noise_le`) in
`CslibFrontier/Crypto/Computational/RLWE/BSGS.lean` and the packed CRT row/total-sum API
(`SlotBatching.totalSum`, `SlotBatching.bgv_batchEquiv_decrypt_totalSum`) in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean` to deliver packed encrypted
inner products for BGV and approximate slot total sums and packed inner products for CKKS
(background: [BrakerskiGentryVaikuntanathan2014], [CheonKimKimSong2017],
[GentryHaleviSmart2012], [GentryHaleviSmart2012b], [SmartVercauteren2014]):

1. **BGV packed inner product (`bgvInnerProduct`, `batchEquiv_decrypt_bgvInnerProduct`)**: composes
   `Cslib.Crypto.RLWE.mulRelin` and `BGV.mul_phase_and_noise_le` with `SlotBatching.totalSum` and
   `SlotBatching.bgv_batchEquiv_decrypt_totalSum` without re-deriving row/total sums or assuming
   `[NeZero q]`.
2. **Approximate CKKS slot sums and packed inner product (`canonicalEmbed_totalSumsPoly`,
   `ckksTotalSums_phase_and_error_le`, `decrypt_ckksTotalSums_error_le`, `ckksInnerProduct`,
   `decrypt_ckksInnerProduct_error_le`)**: lifts `RLWE.totalSumsPoly` and `RLWE.totalSumsCt` to
   `CKKS.canonicalEmbed` and composes `CKKS.mulRescale_phase_and_error_le` with
   `decrypt_ckksTotalSums_error_le` (deriving `0 < q'` and `0 < Δ'` internally from `hnowrap`).

## Scope

* Scheme-agnostic doubling summation (`totalSumsPoly`, `totalSumsCt`, and their phase/noise
  theorems) lives in `CslibFrontier/Crypto/Computational/RLWE/BSGS.lean`; CRT row/total sums
  (`SlotBatching.rowSum`, `SlotBatching.totalSum`, and their `@[csimp]` implementations and
  BFV/BGV decryption theorems) live in
  `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean`. No asymptotic runtime or
  complexity bound is formalized.
* `ckksTotalSums_phase_and_error_le` guards its modulus-coverage and `q > 0` hypotheses by
  `k ≠ 0 →` (key premises over `Fin k` are vacuous at `k = 0`, where `ct` is returned unchanged
  with zero noise growth). `decrypt_ckksTotalSums_error_le` fixes `k = m - 1`, guards its
  modulus-coverage premise by `1 < m →` (key premises over `Fin (m - 1)` are vacuous at `m = 1`),
  and derives `1 ≤ m` from `j` and `0 < q` from `hnowrap`. `decrypt_ckksInnerProduct_error_le`
  likewise guards its `q'`-coverage premise by `1 < m →` and derives `1 ≤ m` from `j` and both
  `0 < q'` and `0 < Δ'` from `hnowrap` and `hstep`.
* `batchEquiv_decrypt_bgvInnerProduct` composes `SlotBatching.bgv_batchEquiv_decrypt_totalSum`
  and derives `NeZero q` directly from `hdec`.
* Witness examples W1 and W2 are closed `private example`s using exact arithmetic and
  `norm_num` / `decide` (no kernel-evaluation tactics); W3 is universally quantified over
  `rotKeys`, `ct`, `s`, and `v` at `k = 0, q = 0, b = 0, ℓ = 0` and exercises
  `totalSumsCt_phase_eq` and `totalSumsCt_phase_and_noise_le` directly.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.bgvInnerProduct`: packed BGV homomorphic inner product across all `2 ^ m`
  CRT slots.
* `Cslib.Crypto.RLWE.ckksInnerProduct`: packed CKKS homomorphic inner product across all
  `2 ^ m / 2` complex slots.

## Main results

* `Cslib.Crypto.RLWE.batchEquiv_decrypt_bgvInnerProduct`: exact all-slot decryption of
  `bgvInnerProduct`.
* `Cslib.Crypto.RLWE.canonicalEmbed_totalSumsPoly`,
  `Cslib.Crypto.RLWE.ckksTotalSums_phase_and_error_le`,
  `Cslib.Crypto.RLWE.decrypt_ckksTotalSums_error_le`,
  `Cslib.Crypto.RLWE.decrypt_ckksInnerProduct_error_le`: approximate CKKS slot-sum and
  inner-product error bounds.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1--36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409--437.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465--482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850--867.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57--81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib

/-! ### 1. BGV Packed Inner Product -/

/-- Packed BGV homomorphic inner product: multiplies `ct₁` and `ct₂` with relinearization,
materializes, and runs `SlotBatching.totalSum` so every CRT slot holds the sum of slotwise
products. -/
@[expose] def bgvInnerProduct {m q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  SlotBatching.totalSum b ℓ rotKeys swapKey (materializeCiphertext (mulRelin b ℓ rlk ct₁ ct₂))

/-- Exact all-slot decryption of `bgvInnerProduct`: composes `BGV.mul_phase_and_noise_le` with
`SlotBatching.bgv_batchEquiv_decrypt_totalSum`, deriving `NeZero q` directly from `hdec`. -/
theorem batchEquiv_decrypt_bgvInnerProduct {m t q : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotKeys r)
        (fun j => (t : ℤ) • e_rot r j))
    (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
      swapKey fun j => (t : ℤ) • e_swap j)
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) (v₁ v₂ : Negacyclic ℤ (2 ^ m))
    (m₁ m₂ : Negacyclic (ZMod t) (2 ^ m))
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin (2 ^ m), |v₁.coeffs i| ≤ B₁)
    (hv₂ : ∀ i : Fin (2 ^ m), |v₂.coeffs i| ≤ B₂)
    (hdec :
      let B_ks := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
      let B_mul := 2 ^ m * B₁ * B₂ + t * B_ks
      2 * (2 ^ m * B_mul + (2 ^ m - 1) * B_ks * t) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    SlotBatching.batchEquiv hm ζ hprim
      (BGV.decrypt t s (bgvInnerProduct b ℓ rlk rotKeys swapKey ct₁ ct₂)) row col =
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2),
        SlotBatching.batchEquiv hm ζ hprim m₁ r c *
          SlotBatching.batchEquiv hm ζ hprim m₂ r c := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  obtain ⟨hmp, hmmod, hmbd⟩ := BGV.mul_phase_and_noise_le b ℓ B_ksk B₁ B₂ hq s rlk e_rlk
    hrlk he_rlk ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  have hts := SlotBatching.bgv_batchEquiv_decrypt_totalSum hm ζ hprim hq s rotKeys e_rot he_rot
    hrot swapKey e_swap hswap he_swap (materializeCiphertext (mulRelin b ℓ rlk ct₁ ct₂))
    (v₁ * v₂ + (t : ℤ) • (polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_rlk))
    (SlotBatching.batchEquiv hm ζ hprim (m₁ * m₂))
    (by simpa only [materializeCiphertext_eq] using hmp)
    (hmmod.trans (RingEquiv.symm_apply_apply _ _).symm)
    (fun i => (hmbd i).trans_eq (congrArg (Nat.cast (R := ℤ)) (by ring))) hdec row col
  simpa only [bgvInnerProduct, map_mul, Pi.mul_apply] using hts

/-! ### 2. Approximate CKKS Slot Sums and Packed Inner Product -/

private theorem sum_rot_eq_sum {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 1 ≤ m)
    (z : Fin (2 ^ m / 2) → α) (j : Fin (2 ^ m / 2)) :
    (∑ r : Fin (2 ^ (m - 1)),
      z ⟨(j.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩) =
      ∑ r : Fin (2 ^ m / 2), z r := by
  have : NeZero (2 ^ m / 2) := ⟨(halfDim_pos hm).ne'⟩
  have heq_half : 2 ^ (m - 1) = 2 ^ m / 2 := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ two_pos]
  calc _ = ∑ r : Fin (2 ^ m / 2), z (j + r) :=
      Finset.sum_equiv (finCongr heq_half) (fun _ => by simp) fun r _ => by
        congr 1
    _ = ∑ r : Fin (2 ^ m / 2), z r := Equiv.sum_comp (Equiv.addLeft j) z

/-- Under `CKKS.canonicalEmbed`, `totalSumsPoly m (m - 1) p` places the full complex slot sum
`∑ r : Fin (2 ^ m / 2), canonicalEmbed _ p r` in every slot `j`. -/
theorem canonicalEmbed_totalSumsPoly {m : ℕ} (p : Negacyclic ℂ (2 ^ m))
    (j : Fin (2 ^ m / 2)) :
    CKKS.canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (totalSumsPoly m (m - 1) p) j =
      ∑ r : Fin (2 ^ m / 2), CKKS.canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p r := by
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    exact (Nat.not_lt_zero _ j.isLt).elim
  rw [totalSumsPoly_eq_sum, map_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun r _ => CKKS.canonicalEmbed_automorph_five_pow hm r.val p j]
  exact sum_rot_eq_sum hm (CKKS.canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p) j

private theorem embedInt_totalSumsPoly {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (v : Negacyclic ℤ (2 ^ m)) (j : Fin (2 ^ m / 2)) :
    CKKS.embedInt (pow_ne_zero m two_ne_zero) (totalSumsPoly m k v) j =
      ∑ r : Fin (2 ^ k), CKKS.embedInt (pow_ne_zero m two_ne_zero) v
        ⟨(j.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ := by
  simp only [CKKS.embedInt_eq_canonicalEmbedReal, CKKS.canonicalEmbedReal_apply,
    totalSumsPoly_eq_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mapPoly_galoisAutomorph, mapPoly_galoisAutomorph]
  exact CKKS.canonicalEmbed_automorph_five_pow hm r.val _ j

/-- Approximate CKKS phase and canonical-embedding error bound for `totalSumsCt` at arbitrary
step count `k`: proves `‖embedInt _ v_out j - Δ * ∑ r : Fin (2 ^ k), z (j + r)‖ ≤
2 ^ k * E_in + (2 ^ k - 1) * (2 ^ m * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk))`. Modulus premises are
guarded by `k ≠ 0 →` (key premises over `Fin k` are vacuous at `k = 0`). -/
theorem ckksTotalSums_phase_and_error_le {m q k : ℕ} (hm : 1 ≤ m)
    (b ℓ B_ksk : ℕ) {Δ E_in : ℝ}
    (hq_pos : k ≠ 0 → 0 < q) (hq : k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin k → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin k → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin k,
      IsKSK b s
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) s)
        (rotKeys r) (e_rot r))
    (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph : ct.phase s = castPoly v_in)
    (hE : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ E_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (totalSumsCt b ℓ rotKeys ct).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ : ℂ) * ∑ r : Fin (2 ^ k),
              z ⟨(j.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩‖ ≤
          (2 : ℝ) ^ k * E_in +
            ((2 ^ k - 1 : ℕ) : ℝ) *
              (((2 ^ m : ℕ) : ℝ) * ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)) := by
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := totalSumsCt_phase_eq b ℓ 1 B_ksk k hq_pos hq s rotKeys e_rot
    (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot ct v_in hph
  refine ⟨totalSumsPoly m k v_in - e_ks, by simpa only [Nat.cast_one, one_smul] using hph_out,
    fun j => ?_⟩
  have hsub : CKKS.embedInt hd (totalSumsPoly m k v_in - e_ks) j -
      (Δ : ℂ) * ∑ r : Fin (2 ^ k),
        z ⟨(j.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ =
      (∑ r : Fin (2 ^ k), (CKKS.embedInt hd v_in
          ⟨(j.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ -
          (Δ : ℂ) * z ⟨(j.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩))
        - CKKS.embedInt hd e_ks j := by
    rw [CKKS.embedInt_eq_canonicalEmbedReal, CKKS.canonicalEmbedReal_apply, map_sub, map_sub,
      map_sub, Pi.sub_apply, ← CKKS.canonicalEmbedReal_apply, ← CKKS.embedInt_eq_canonicalEmbedReal,
      ← CKKS.canonicalEmbedReal_apply, ← CKKS.embedInt_eq_canonicalEmbedReal,
      embedInt_totalSumsPoly hm k v_in j, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hsub]
  have h1 : ‖∑ r : Fin (2 ^ k), (CKKS.embedInt hd v_in
        ⟨(j.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ -
        (Δ : ℂ) * z ⟨(j.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩)‖ ≤
      (2 : ℝ) ^ k * E_in :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => hE _).trans_eq (by simp))
  have h2 := CKKS.norm_embedInt_le hd e_ks
    (B := (((2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℝ))
    (fun i => by exact_mod_cast hbd_ks i) j
  refine (norm_sub_le _ _).trans (add_le_add h1 (h2.trans_eq ?_))
  push_cast
  ring

/-- Approximate CKKS decryption error for full-slot total sums (`k = m - 1`): derives `1 ≤ m`
from `j` and `0 < q` from `hnowrap`, and guards modulus coverage by `1 < m →` (key premises over
`Fin (m - 1)` are vacuous at `m = 1`). -/
theorem decrypt_ckksTotalSums_error_le {m q : ℕ}
    (b ℓ B_ksk : ℕ) {Δ E_in : ℝ} (hΔ : 0 < Δ)
    (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin (m - 1),
      IsKSK b s
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) s)
        (rotKeys r) (e_rot r))
    (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph : ct.phase s = castPoly v_in)
    (hE : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ E_in)
    (hnowrap : Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
        ((2 : ℝ) ^ (m - 1) * E_in +
          ((2 ^ (m - 1) - 1 : ℕ) : ℝ) *
            (((2 ^ m : ℕ) : ℝ) * ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ))) <
        (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ s (totalSumsCt b ℓ rotKeys ct) j -
        ∑ r : Fin (2 ^ m / 2), z r‖ ≤
      ((2 : ℝ) ^ (m - 1) * E_in +
        ((2 ^ (m - 1) - 1 : ℕ) : ℝ) *
          (((2 ^ m : ℕ) : ℝ) * ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ))) / Δ := by
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    exact (Nat.not_lt_zero _ j.isLt).elim
  have hk_iff : m - 1 ≠ 0 ↔ 1 < m := by omega
  have hq_pos : 0 < q := by
    have hE_in : 0 ≤ E_in := (norm_nonneg _).trans (hE ⟨0, halfDim_pos hm⟩)
    have hnn : 0 ≤ Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
        ((2 : ℝ) ^ (m - 1) * E_in +
          ((2 ^ (m - 1) - 1 : ℕ) : ℝ) *
            (((2 ^ m : ℕ) : ℝ) * ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ))) := by positivity
    exact_mod_cast (by linarith : (0 : ℝ) < q)
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksTotalSums_phase_and_error_le hm b ℓ B_ksk (fun _ => hq_pos)
    (fun h => hq (hk_iff.mp h)) s rotKeys e_rot hrot he_rot ct v_in z hph hE
  have hE_out' : ∀ j' : Fin (2 ^ m / 2),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out j' -
          (Δ : ℂ) * ∑ r : Fin (2 ^ m / 2), z r‖ ≤
        (2 : ℝ) ^ (m - 1) * E_in +
          ((2 ^ (m - 1) - 1 : ℕ) : ℝ) *
            (((2 ^ m : ℕ) : ℝ) * ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)) := fun j' => by
    simpa only [sum_rot_eq_sum hm z j'] using hE_out j'
  exact CKKS.decrypt_approx_error_le (pow_ne_zero m two_ne_zero) hΔ s _ v_out _ hph_out
    (fun i => (CKKS.abs_coeffs_int_le_of_approx hm hΔ.le v_out
      (fun _ => ∑ r : Fin (2 ^ m / 2), z r) (fun _ => le_rfl) hE_out' i).trans_lt hnowrap)
    hE_out' j

/-- Packed CKKS homomorphic inner product: multiplies `ct₁` and `ct₂`, relinearizes, rescales
from `q` to `q'`, materializes, and runs `totalSumsCt` over all `m - 1` doubling steps. -/
@[expose] def ckksInnerProduct {m q q' : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q' ℓ)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q' :=
  totalSumsCt b ℓ rotKeys (materializeCiphertext (CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)))

/-- Approximate decryption error of `ckksInnerProduct` across all `2 ^ m / 2` complex slots:
reuses `CKKS.mulRescale_phase_and_error_le` and `decrypt_ckksTotalSums_error_le`. Guards
`q'`-coverage by `1 < m →` (rotation-key premises over `Fin (m - 1)` are vacuous at `m = 1`) and
derives `1 ≤ m` from `j` and both `0 < q'` and `0 < Δ'` from `hnowrap` and `hstep`. -/
theorem decrypt_ckksInnerProduct_error_le {m q q' : ℕ} [NeZero q]
    (b ℓ B_ksk B_s : ℕ) {Δ₁ Δ' M₁ M₂ E₁ E₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hstep : Δ' = ((q' : ℝ) / (q : ℝ)) * Δ₁ ^ 2)
    (hq : q ≤ 2 ^ (ℓ * b)) (hq' : 1 < m → q' ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly (q := q) s) ((castPoly (q := q) s) ^ 2) rlk e_rlk)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q' ℓ)
    (e_rot : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin (m - 1),
      IsKSK b (castPoly (q := q') s)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := q') s))
        (rotKeys r) (e_rot r))
    (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) (v₁ v₂ : Negacyclic ℤ (2 ^ m))
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ)
    (hph₁ : ct₁.phase (castPoly (q := q) s) = castPoly (q := q) v₁)
    (hph₂ : ct₂.phase (castPoly (q := q) s) = castPoly (q := q) v₂)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hE₁ : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v₂ j - (Δ₁ : ℂ) * z₂ j‖ ≤ E₂)
    (hnowrap :
      let dR : ℝ := ((2 ^ m : ℕ) : ℝ)
      let B_ksR : ℝ := ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)
      let E_mul : ℝ :=
        ((q' : ℝ) / (q : ℝ)) * (Δ₁ * M₁ * E₂ + Δ₁ * M₂ * E₁ + E₁ * E₂ + dR * B_ksR) +
          (dR / 2) * (1 + dR * (B_s : ℝ))
      Δ' * ‖∑ r : Fin (2 ^ m / 2), z₁ r * z₂ r‖ +
          ((2 : ℝ) ^ (m - 1) * E_mul + ((2 ^ (m - 1) - 1 : ℕ) : ℝ) * (dR * B_ksR)) <
        (q' : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let dR : ℝ := ((2 ^ m : ℕ) : ℝ)
    let B_ksR : ℝ := ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)
    let E_mul : ℝ :=
      ((q' : ℝ) / (q : ℝ)) * (Δ₁ * M₁ * E₂ + Δ₁ * M₂ * E₁ + E₁ * E₂ + dR * B_ksR) +
        (dR / 2) * (1 + dR * (B_s : ℝ))
    ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ' (castPoly (q := q') s)
        (ckksInnerProduct b ℓ rlk rotKeys ct₁ ct₂) j -
        ∑ r : Fin (2 ^ m / 2), z₁ r * z₂ r‖ ≤
      ((2 : ℝ) ^ (m - 1) * E_mul + ((2 ^ (m - 1) - 1 : ℕ) : ℝ) * (dR * B_ksR)) / Δ' := by
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    exact (Nat.not_lt_zero _ j.isLt).elim
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun hq0 => by
    have hd2 : (2 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast (by simpa only [pow_one] using Nat.pow_le_pow_right two_pos hm : 2 ≤ 2 ^ m)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    have hEm : (1 : ℝ) ≤ (((2 ^ m : ℕ) : ℝ) / 2) * (1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) := by
      have hterm : 0 ≤ ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ) := by positivity
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hnn1 : 0 ≤ ((2 ^ (m - 1) - 1 : ℕ) : ℝ) *
        (((2 ^ m : ℕ) : ℝ) * ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)) := by positivity
    simp only [hq0, Nat.cast_zero, zero_div, zero_mul, zero_add, hstep] at hnowrap
    nlinarith
  have hΔ' : 0 < Δ' := by
    rw [hstep]
    have hq_pos : 0 < q := NeZero.pos q
    positivity
  obtain ⟨v_mul, hph_mul, hE_mul⟩ := CKKS.mulRescale_phase_and_error_le hd b ℓ B_ksk B_s hq
    hΔ₁ hstep s hs rlk e_rlk hrlk he_rlk ct₁ ct₂ v₁ v₂ z₁ z₂ hph₁ hph₂ hM₁ hM₂ hE₁ hE₂
  let E_mul : ℝ :=
    ((q' : ℝ) / (q : ℝ)) *
      (Δ₁ * M₁ * E₂ + Δ₁ * M₂ * E₁ + E₁ * E₂ +
        ((2 ^ m : ℕ) : ℝ) * ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)) +
      (((2 ^ m : ℕ) : ℝ) / 2) * (1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ))
  have hE_mul' : ∀ j' : Fin (2 ^ m / 2),
      ‖CKKS.embedInt hd v_mul j' - (Δ' : ℂ) * (z₁ j' * z₂ j')‖ ≤ E_mul := fun j' =>
    (hE_mul j').trans_eq (by
      dsimp only [E_mul]
      push_cast
      ring)
  exact decrypt_ckksTotalSums_error_le b ℓ B_ksk hΔ'
    hq' (castPoly (q := q') s)
    rotKeys e_rot hrot he_rot
    (materializeCiphertext (CKKS.rescale q q' (mulRelin b ℓ rlk ct₁ ct₂))) v_mul
    (fun r => z₁ r * z₂ r) (by simpa only [materializeCiphertext_eq] using hph_mul) hE_mul'
    hnowrap j

/-! ### 3. Concrete and Boundary Witnesses -/

-- W1: Closed CKKS packed inner product at `m = 3` (`d = 8`, `N = 4` slots, `k = 2` doubling
-- steps) on non-constant vectors `z₁ = ![1, -2, 3, 1]`, `z₂ = ![2, 1, -1, 4]` (inner product
-- `= 1 ≠ 0`), `s = X` (`s ^ 2 ≠ s`), nonzero masks with `c₂ ≠ 0`, nonzero errors `±1`,
-- `kskEncrypt`, and slotwise decryption error `< 1 / 100`.
private example :
    let q : ℕ := 2 ^ 52
    let q' : ℕ := 2 ^ 30
    let Δ₁ : ℝ := 2 ^ 22
    let Δ' : ℝ := 2 ^ 22
    let z₁ : Fin (2 ^ 3 / 2) → ℂ := ![1, -2, 3, 1]
    let z₂ : Fin (2 ^ 3 / 2) → ℂ := ![2, 1, -1, 4]
    let s : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0]
    let a₁ : Negacyclic (ZMod q) (2 ^ 3) := Negacyclic.ofCoeffs ![1, 2, 0, 0, 0, 0, 0, 0]
    let a₂ : Negacyclic (ZMod q) (2 ^ 3) := Negacyclic.ofCoeffs ![2, 0, 1, 0, 0, 0, 0, 0]
    let rlk := kskEncrypt (d := 2 ^ 3) (q := q) (ℓ := 52) 1 (castPoly s) ((castPoly s) ^ 2)
      (fun _ => Negacyclic.ofCoeffs ![1, 2, 0, 0, 0, 0, 0, 0]) (fun _ => 1)
    let rotKeys : Fin (3 - 1) → KeySwitchKey (2 ^ 3) q' 52 := fun r =>
      kskEncrypt 1 (castPoly s)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 3))
          (odd_powMod_five 3 (2 ^ r.val)) (castPoly s))
        (fun _ => Negacyclic.ofCoeffs ![1, 0, 2, 0, 0, 0, 0, 0]) (fun _ => 1)
    let ct₁ := CKKS.encrypt (castPoly s) a₁ (CKKS.encode (m := 3) (by decide) Δ₁ z₁) 1
    let ct₂ := CKKS.encrypt (castPoly s) a₂ (CKKS.encode (m := 3) (by decide) Δ₁ z₂) (-1)
    s ^ 2 ≠ s ∧ a₁ * a₂ ≠ 0 ∧ (∑ r : Fin (2 ^ 3 / 2), z₁ r * z₂ r) = 1 ∧
      ∀ j : Fin (2 ^ 3 / 2),
        ‖CKKS.decrypt (pow_ne_zero 3 two_ne_zero) Δ' (castPoly s)
            (ckksInnerProduct 1 52 rlk rotKeys ct₁ ct₂) j - 1‖ < 1 / 100 := by
  intro q q' Δ₁ Δ' z₁ z₂ s a₁ a₂ rlk rotKeys ct₁ ct₂
  have hs_ne : s ^ 2 ≠ s := fun h => absurd
    (by simpa only [sq, Negacyclic.coeffs_mul] using congrArg (fun p => p.coeffs 2) h) (by decide)
  have hc2_ne : a₁ * a₂ ≠ 0 := fun h => absurd
    (by simpa only [Negacyclic.coeffs_mul, Negacyclic.coeffs_zero] using
      congrArg (fun p => p.coeffs 0) h) (by decide)
  have hsum : (∑ r : Fin (2 ^ 3 / 2), z₁ r * z₂ r) = 1 := by
    change (∑ r : Fin 4, (![1, -2, 3, 1] : Fin 4 → ℂ) r * (![2, 1, -1, 4] : Fin 4 → ℂ) r) = 1
    norm_num [Fin.sum_univ_four]
  have h1_bd : ∀ i : Fin 8, |(1 : Negacyclic ℤ 8).coeffs i| ≤ (1 : ℕ) := fun i => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> decide
  have hs_bd : ∀ i : Fin 8, |s.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hE : ∀ (z : Fin 4 → ℂ) (e : Negacyclic ℤ 8), (∀ i, |e.coeffs i| ≤ (1 : ℕ)) →
      ∀ j : Fin 4, ‖CKKS.embedInt (pow_ne_zero 3 two_ne_zero)
        (CKKS.encode (m := 3) (by decide) (2 ^ 22) z + e) j - ((2 ^ 22 : ℝ) : ℂ) * z j‖ ≤ 12 :=
    fun z e he j =>
      (CKKS.norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) (2 ^ 22) z e (B := 1)
        (fun i => by exact_mod_cast he i) j).trans (by norm_num)
  refine ⟨hs_ne, hc2_ne, hsum, fun j => ?_⟩
  have hle := decrypt_ckksInnerProduct_error_le (m := 3) (q := q) (q' := q')
    1 52 1 1 (Δ₁ := Δ₁) (Δ' := Δ') (M₁ := 3) (M₂ := 4) (E₁ := 12) (E₂ := 12)
    (by norm_num) (by norm_num) (by decide) (fun _ => by decide)
    s hs_bd rlk (fun _ => 1) (isKSK_kskEncrypt 1 _ _ _ _) (fun _ => h1_bd)
    rotKeys (fun _ _ => 1) (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => h1_bd)
    ct₁ ct₂ _ _ z₁ z₂ (CKKS.phase_encrypt _ _ _ _) (CKKS.phase_encrypt _ _ _ _)
    (show ∀ k : Fin 4, ‖(![1, -2, 3, 1] : Fin 4 → ℂ) k‖ ≤ 3 from fun k => by
      fin_cases k <;> norm_num)
    (show ∀ k : Fin 4, ‖(![2, 1, -1, 4] : Fin 4 → ℂ) k‖ ≤ 4 from fun k => by
      fin_cases k <;> norm_num)
    (hE _ 1 h1_bd) (hE _ (-1) (fun i => by
      simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using h1_bd i))
    (by
      rw [hsum]
      norm_num) j
  rw [hsum] at hle
  exact hle.trans_lt (by norm_num)

-- W2: Closed exact BGV `2 × 2` CRT grand inner product at `m = 2, d = 4, t = 17, ζ = 2` on
-- non-constant matrices `A = ![![1, 2], ![3, 0]]`, `B = ![![2, 1], ![1, 4]]` (distinct nonzero row
-- sums `4, 3`, grand inner product `= 7 ≠ 0`), `s = X` (`s ^ 2 ≠ s`), nonzero masks with `c₂ ≠ 0`,
-- nonzero errors `1`, and `kskEncrypt` for `rlk`, `rotKeys`, and `swapKey`.
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q : ℕ := 2 ^ 20
    let s : Negacyclic (ZMod q) (2 ^ 2) := castPoly (Negacyclic.ofCoeffs ![0, 1, 0, 0])
    let a₁ : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, 0, 0]
    let a₂ : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![2, 0, 1, 0]
    let A : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 2], ![3, 0]]
    let B : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![2, 1], ![1, 4]]
    let m₁ := (SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim).symm A
    let m₂ := (SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim).symm B
    let rlk := kskEncrypt (d := 2 ^ 2) (q := q) (ℓ := 20) 1 s (s ^ 2)
      (fun _ => Negacyclic.ofCoeffs ![1, 2, 0, 0]) (fun _ => (17 : ℤ) • 1)
    let rotKeys : Fin (2 - 1) → KeySwitchKey (2 ^ 2) q 20 := fun r =>
      kskEncrypt 1 s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s)
        (fun _ => Negacyclic.ofCoeffs ![1, 0, 2, 0]) (fun _ => (17 : ℤ) • 1)
    let swapKey := kskEncrypt (d := 2 ^ 2) (q := q) (ℓ := 20) 1 s
      (galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) s)
      (fun _ => Negacyclic.ofCoeffs ![2, 1, 0, 0]) (fun _ => (17 : ℤ) • 1)
    let ct₁ := BGV.encrypt 17 s a₁ 1 m₁
    let ct₂ := BGV.encrypt 17 s a₂ 1 m₂
    s ^ 2 ≠ s ∧ a₁ * a₂ ≠ 0 ∧ A 0 ⟨0, by decide⟩ ≠ A 0 ⟨1, by decide⟩ ∧
      (∑ c : Fin (2 ^ 2 / 2), A 0 c * B 0 c) ≠ (∑ c : Fin (2 ^ 2 / 2), A 1 c * B 1 c) ∧
      ∀ (row : Fin 2) (col : Fin (2 ^ 2 / 2)),
        SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim
          (BGV.decrypt 17 s (bgvInnerProduct 1 20 rlk rotKeys swapKey ct₁ ct₂)) row col = 7 := by
  intro _ hprim q s a₁ a₂ A B m₁ m₂ rlk rotKeys swapKey ct₁ ct₂
  have hs_ne : s ^ 2 ≠ s := fun h => absurd
    (by simpa only [sq, Negacyclic.coeffs_mul, castPoly, coeffs_mapPoly] using
      congrArg (fun p => p.coeffs 2) h) (by decide)
  have hc2_ne : a₁ * a₂ ≠ 0 := fun h => absurd
    (by simpa only [Negacyclic.coeffs_mul, Negacyclic.coeffs_zero] using
      congrArg (fun p => p.coeffs 0) h) (by decide)
  have h1_bd : ∀ i : Fin 4, |(1 : Negacyclic ℤ 4).coeffs i| ≤ (1 : ℕ) := fun i => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> decide
  have hv_bd : ∀ (p : Negacyclic (ZMod 17) 4) (i : Fin 4),
      |(centerLiftPoly p + (17 : ℤ) • (1 : Negacyclic ℤ 4)).coeffs i| ≤ (25 : ℕ) := fun p i => by
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hcl := abs_centerLiftPoly_le p i
    have h1 := h1_bd i
    norm_num at hcl h1 ⊢
    exact (abs_add_le _ _).trans (by split_ifs <;> norm_num <;> linarith)
  refine ⟨hs_ne, hc2_ne, by decide, by decide, fun row col => ?_⟩
  have hcast17 : castPoly (q := 17) (17 : Negacyclic ℤ 4) = 0 := by
    ext i
    simp only [castPoly, coeffs_mapPoly, Negacyclic.coeffs_zero, Pi.zero_apply,
      Int.coe_castRingHom]
    rw [show (17 : Negacyclic ℤ 4) = (17 : ℤ) • 1 by simp]
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one]
    split_ifs <;> decide
  have hdec := batchEquiv_decrypt_bgvInnerProduct (m := 2) (t := 17) (q := q) (by decide) 2
    hprim 1 20 1 25 25 (by decide) s rlk (fun _ => 1) (isKSK_kskEncrypt 1 _ _ _ _) (fun _ => h1_bd)
    rotKeys (fun _ _ => 1) (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => h1_bd)
    swapKey (fun _ => 1) (isKSK_kskEncrypt 1 _ _ _ _) (fun _ => h1_bd)
    ct₁ ct₂ _ _ m₁ m₂ (BGV.phase_encrypt _ _ _ _ _) (BGV.phase_encrypt _ _ _ _ _)
    (by simp [castPoly_centerLiftPoly, hcast17]) (by simp [castPoly_centerLiftPoly, hcast17])
    (hv_bd _) (hv_bd _) (by norm_num) row col
  dsimp only [m₁, m₂] at hdec
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at hdec
  exact hdec.trans (by
    dsimp only [A, B]
    decide)

-- W3: Universally quantified `k = 0, q = 0, b = 0, ℓ = 0` boundary invoking `totalSumsCt_phase_eq`
-- and `totalSumsCt_phase_and_noise_le` directly with vacuous `k ≠ 0 →` key and modulus premises.
private example :
    ∀ (rotKeys : Fin 0 → KeySwitchKey (2 ^ 2) 0 0)
      (ct : Ciphertext (2 ^ 2) 0) (s : Negacyclic (ZMod 0) (2 ^ 2)) (v : Negacyclic ℤ (2 ^ 2)),
      ct.phase s = castPoly v →
      (∃ e_ks : Negacyclic ℤ (2 ^ 2),
        (totalSumsCt 0 0 rotKeys ct).phase s = castPoly (v - (1 : ℤ) • e_ks) ∧
        ∀ i : Fin (2 ^ 2), |e_ks.coeffs i| ≤ 0) ∧
      (∃ e_out : Negacyclic ℤ (2 ^ 2),
        (totalSumsCt 0 0 rotKeys ct).phase s = castPoly v + (1 : ZMod 0) • castPoly e_out ∧
        ∀ i : Fin (2 ^ 2), |e_out.coeffs i| ≤ 0) := fun rotKeys ct s v hph =>
  ⟨by simpa only [totalSumsPoly, Nat.cast_one, pow_zero, Nat.sub_self, zero_mul, Nat.cast_zero]
      using totalSumsCt_phase_eq (m := 2) (q := 0) 0 0 1 0 0
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) s rotKeys
        (fun r => r.elim0) (fun r => r.elim0) (fun r => r.elim0) ct v hph,
   by simpa only [totalSumsPoly, Nat.cast_one, pow_zero, Nat.sub_self, zero_mul, mul_zero,
        add_zero, Nat.cast_zero]
      using totalSumsCt_phase_and_noise_le (m := 2) (q := 0) 0 0 1 0 0 0
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) s rotKeys
        (fun r => r.elim0) (fun r => r.elim0) (fun r => r.elim0) ct (castPoly v) 0
        (by simpa only [map_zero, smul_zero, add_zero] using hph) (fun _ => by simp)⟩

end Cslib.Crypto.RLWE
