/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Baby-Step / Giant-Step Diagonal Transforms for RLWE Ciphertexts

Scheme-agnostic baby-step / giant-step (BSGS) homomorphic diagonal transforms over power-of-two
RLWE ciphertexts `Ciphertext (2 ^ m) q` and negacyclic plaintexts `Negacyclic R (2 ^ m)`, shared
by CRT slot batching (`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean` for
BFV/BGV) and packed CKKS linear transforms
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/BSGSLinear.lean`) (background:
[GentryHaleviSmart2012], [GentryHaleviSmart2012b]):

1. **Rotation step (`rotStep`)**: applies `automorphKeySwitch` with `Nat.powMod`-reduced Galois
   exponent `Nat.powMod 5 r (2 * 2 ^ m)` when `r ≠ 0`, and returns `ct` unchanged without key
   switching when `r = 0` (`rotStep_zero`, `rotStep_of_ne_zero`).
2. **Homomorphic and plaintext BSGS diagonal actions (`bsgsDiag`, `bsgsPoly`)**: factors `n₂ * n₁`
   diagonals into `n₁` baby steps `τ_{5 ^ j}` and `n₂` giant steps `τ_{5 ^ (i * n₁)}`, together
   with the nonzero-index indicator sum `sum_ite_val_eq_zero` used in both BFV/BGV and CKKS noise
   bounds.
3. **Doubling rotate-and-sum engine (`totalSumsPoly`, `totalSumsCt`, `phase_automorph_scaled_le`,
   `totalSumsCt_phase_eq`, `totalSumsCt_phase_and_noise_le`)**: applies `k` sequential doubling
   steps `x ↦ x + τ_{5 ^ (2 ^ r)}(x)` (`r = 0, …, k - 1`) with `materializeCiphertext` after each
   step and `k ≠ 0 →` guards on the modulus premises, shared across BFV/BGV slot batching and CKKS
   total sums and inner products.

## Scope

* All definitions are scheme-agnostic algebraic specifications over `Ciphertext (2 ^ m) q` and
  `Negacyclic R (2 ^ m)`; scheme-specific decoding, CRT slot equivalences (`batchEquiv`), and
  complex canonical-embedding bounds (`canonicalEmbed`) live in
  `CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear` and
  `CslibFrontier.Crypto.Computational.RLWE.CKKS.BSGSLinear`.
* `rotStep` reduces Galois exponents via `Nat.powMod 5 r (2 * 2 ^ m)` and skips key switching at
  `r = 0`. Correctness of `bsgsDiag` requires at most `n₁ - 1` distinct nonzero-shift baby-step
  keys and `n₂ - 1` distinct nonzero-shift giant-step keys (matching
  `SlotBatching.bsgsDiag_phase_and_noise_le` and `CKKS.bsgsDiag_phase_and_error_le`; the array
  entries at index `0` are passed to `rotStep` and ignored by its `r = 0` branch), though the
  unmemoized `let baby` lambda and split `⟨∑ ... .mask, ∑ ... .body⟩` sums recompute under direct
  evaluation; no asymptotic runtime claim or compiled benchmark certificate is made.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rotStep`: rotate a ciphertext by `τ_{5 ^ r}` (skipping key switching at
  `r = 0` and reducing the exponent via `Nat.powMod`).
* `Cslib.Crypto.RLWE.bsgsDiag`: scheme-agnostic baby-step / giant-step homomorphic diagonal
  transform with `n₁` baby steps and `n₂` giant steps.
* `Cslib.Crypto.RLWE.bsgsPoly`: plaintext BSGS diagonal polynomial action over a commutative ring.
* `Cslib.Crypto.RLWE.totalSumsPoly`: `k`-step doubling rotation sum on `Negacyclic R (2 ^ m)`.
* `Cslib.Crypto.RLWE.totalSumsCt`: `k`-step materialized homomorphic rotation-and-add doubling.

## Main results

* `Cslib.Crypto.RLWE.rotStep_of_ne_zero`: equivalence of `rotStep` at `r ≠ 0` with unreduced
  `automorphKeySwitch` at exponent `5 ^ r`.
* `Cslib.Crypto.RLWE.mapPoly_bsgsPoly`: ring-homomorphism commutation of `mapPoly` with `bsgsPoly`.
* `Cslib.Crypto.RLWE.bsgsPoly_eq_nested`: nested baby-step / giant-step factorization of
  `bsgsPoly` at canonical `5 ^ r` exponents.
* `Cslib.Crypto.RLWE.sum_ite_val_eq_zero`: indicator sum over nonzero indices of `Fin n`.
* `Cslib.Crypto.RLWE.phase_automorph_scaled_le`: `η`-scaled phase and `ℓ_∞` noise bound for
  `automorphKeySwitch` (covering `η = 0`).
* `Cslib.Crypto.RLWE.totalSumsPoly_eq_sum`, `Cslib.Crypto.RLWE.totalSumsCt_phase_eq`,
  `Cslib.Crypto.RLWE.totalSumsCt_phase_and_noise_le`: binary-doubling identity, `η`-scaled phase
  decomposition, and geometric `ℓ_∞` noise bound for `totalSumsCt` with `k ≠ 0 →` modulus guards.

## References

Background references only.

* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS vol. 7237,
  pp. 465--482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS vol. 7417,
  pp. 850--867, Springer, 2012.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib

/-- Rotate `ct` by `τ_{5 ^ r}`, returning `ct` unchanged (without key switching) when `r = 0` and
reducing the Galois exponent modulo `2 * 2 ^ m` via `Nat.powMod`. -/
@[expose] def rotStep {m q : ℕ} (b ℓ r : ℕ) (ksk : KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  if r = 0 then ct
  else automorphKeySwitch b ℓ (Nat.powMod 5 r (2 * 2 ^ m)) (odd_powMod_five m r) ksk ct

/-- `rotStep` at shift `0` returns the ciphertext unchanged without key switching. -/
@[simp] theorem rotStep_zero {m q : ℕ} (b ℓ : ℕ) (ksk : KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : rotStep b ℓ 0 ksk ct = ct := rfl

/-- For `r ≠ 0`, `rotStep` agrees with `automorphKeySwitch` at the unreduced exponent `5 ^ r`. -/
theorem rotStep_of_ne_zero {m q : ℕ} (b ℓ : ℕ) {r : ℕ} (hr : r ≠ 0)
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    rotStep b ℓ r ksk ct = automorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) ksk ct := by
  simp only [rotStep, hr, ↓reduceIte, automorphKeySwitch, Ciphertext.mapAut,
    galoisAutomorph_powMod_five]

/-- Baby-step / giant-step homomorphic diagonal transform with `n₁` baby steps `τ_{5 ^ j}` and
`n₂` giant steps `τ_{5 ^ (i * n₁)}`, using pre-rotated integer plaintext diagonals `diagPt`. -/
@[expose] def bsgsDiag {m q : ℕ} (b ℓ n₁ n₂ : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let baby : Fin n₁ → Ciphertext (2 ^ m) q := fun j => rotStep b ℓ j.val (babyKeys j) ct
  let inner : Fin n₂ → Ciphertext (2 ^ m) q := fun i =>
    ⟨∑ j : Fin n₁, ((baby j).mulConst (castPoly (diagPt i j))).mask,
     ∑ j : Fin n₁, ((baby j).mulConst (castPoly (diagPt i j))).body⟩
  ⟨∑ i : Fin n₂, (rotStep b ℓ (i.val * n₁) (giantKeys i) (inner i)).mask,
   ∑ i : Fin n₂, (rotStep b ℓ (i.val * n₁) (giantKeys i) (inner i)).body⟩

/-- Plaintext BSGS diagonal polynomial action `∑ i, ∑ j, τ_{5 ^ (i * n₁)}(d i j) *
τ_{5 ^ (i * n₁ + j)}(p)` over a commutative ring `R`, reducing exponents modulo `2 * 2 ^ m` via
`Nat.powMod`. -/
@[expose] def bsgsPoly {R : Type*} [CommRing R] {m n₁ n₂ : ℕ}
    (d : Fin n₂ → Fin n₁ → Negacyclic R (2 ^ m)) (p : Negacyclic R (2 ^ m)) :
    Negacyclic R (2 ^ m) :=
  ∑ i : Fin n₂, ∑ j : Fin n₁,
    galoisAutomorph (Nat.powMod 5 (i.val * n₁) (2 * 2 ^ m))
        (odd_powMod_five m (i.val * n₁)) (d i j) *
      galoisAutomorph (Nat.powMod 5 (i.val * n₁ + j.val) (2 * 2 ^ m))
        (odd_powMod_five m (i.val * n₁ + j.val)) p

/-- Ring-homomorphism map `mapPoly φ` commutes with `bsgsPoly`. -/
theorem mapPoly_bsgsPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n₁ n₂ : ℕ} (d : Fin n₂ → Fin n₁ → Negacyclic R (2 ^ m))
    (p : Negacyclic R (2 ^ m)) :
    mapPoly φ (bsgsPoly d p) = bsgsPoly (fun i j => mapPoly φ (d i j)) (mapPoly φ p) := by
  simp only [bsgsPoly, map_sum, map_mul, mapPoly_galoisAutomorph]

/-- Nested baby-step / giant-step factorization of `bsgsPoly` at canonical `5 ^ r` exponents. -/
theorem bsgsPoly_eq_nested {R : Type*} [CommRing R] {m n₁ n₂ : ℕ}
    (d : Fin n₂ → Fin n₁ → Negacyclic R (2 ^ m)) (p : Negacyclic R (2 ^ m)) :
    bsgsPoly d p = ∑ i : Fin n₂, galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five)
      (∑ j : Fin n₁, d i j * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) p) := by
  simp only [bsgsPoly, galoisAutomorph_powMod_five, map_sum, map_mul,
    galoisAutomorph_comp, ← pow_add]

/-- Summing a constant `c` over nonzero indices of `Fin n` equals `(n - 1) • c`. -/
theorem sum_ite_val_eq_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (c : M) :
    ∑ i : Fin n, (if i.val = 0 then (0 : M) else c) = (n - 1) • c := by
  cases n with
  | zero => simp
  | succ k => simp [Fin.sum_univ_succ]

/-! ### Doubling Rotate-and-Sum Engine -/

/-- `k`-step doubling rotation sum on `Negacyclic R (2 ^ m)`: iterates
`x ↦ x + τ_{5 ^ (2 ^ r)}(x)` for `r = 0, …, k - 1`, reducing exponents modulo `2 * 2 ^ m` via
`Nat.powMod`. -/
@[expose] def totalSumsPoly {R : Type*} [CommRing R] (m : ℕ) :
    ℕ → Negacyclic R (2 ^ m) → Negacyclic R (2 ^ m)
  | 0, p => p
  | k + 1, p =>
      let cur := totalSumsPoly m k p
      cur + galoisAutomorph (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ k)) cur

/-- Ring-homomorphism map `mapPoly φ` commutes with `totalSumsPoly`. -/
theorem mapPoly_totalSumsPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m k : ℕ) (p : Negacyclic R (2 ^ m)) :
    mapPoly φ (totalSumsPoly m k p) = totalSumsPoly m k (mapPoly φ p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [totalSumsPoly, map_add, mapPoly_galoisAutomorph, ih]

/-- Binary-doubling identity: `totalSumsPoly m k p` equals the sum of all `2 ^ k` rotations
`∑ j : Fin (2 ^ k), τ_{5 ^ j}(p)`. -/
theorem totalSumsPoly_eq_sum {R : Type*} [CommRing R] (m k : ℕ) (p : Negacyclic R (2 ^ m)) :
    totalSumsPoly m k p =
      ∑ j : Fin (2 ^ k), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) p := by
  induction k with
  | zero =>
      simp [totalSumsPoly, galoisAutomorph_one]
  | succ k ih =>
      dsimp only [totalSumsPoly]
      rw [galoisAutomorph_powMod_five, ih, map_sum]
      have hsplit : (∑ j : Fin (2 ^ (k + 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) p) =
          (∑ j : Fin (2 ^ k), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) p) +
          ∑ j : Fin (2 ^ k), galoisAutomorph (5 ^ (2 ^ k + j.val)) (Odd.pow odd_five) p := by
        calc (∑ j : Fin (2 ^ (k + 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) p)
            = ∑ j : Fin (2 ^ k + 2 ^ k), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) p :=
              Finset.sum_equiv (finCongr (by rw [pow_succ, mul_two])) (fun _ => by simp)
                fun j _ => by simp only [finCongr_apply, Fin.val_cast]
          _ = _ := by
              rw [Fin.sum_univ_add]
              simp only [Fin.val_castAdd, Fin.val_natAdd]
      rw [hsplit]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [galoisAutomorph_comp, ← pow_add]

/-- `k`-step homomorphic doubling rotation sum: iterates
`cur ↦ materializeCiphertext (cur + rotStep b ℓ (2 ^ r) (rotKeys r) cur)` for `r = 0, …, k - 1`,
materializing after every step. -/
@[expose] def totalSumsCt {m q : ℕ} (b ℓ : ℕ) :
    ∀ {k : ℕ}, (Fin k → KeySwitchKey (2 ^ m) q ℓ) →
      Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q
  | 0, _, ct => ct
  | k + 1, rotKeys, ct =>
      let cur := totalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct
      materializeCiphertext (cur + rotStep b ℓ (2 ^ k) (rotKeys (Fin.last k)) cur)

/-- At `k = 0`, `totalSumsCt` returns `ct` unchanged without consulting `rotKeys`. -/
@[simp] theorem totalSumsCt_zero {m q : ℕ} (b ℓ : ℕ)
    (rotKeys : Fin 0 → KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    totalSumsCt b ℓ rotKeys ct = ct := rfl

/-- Exact `η`-scaled phase and `ℓ_∞` noise bound for `automorphKeySwitch` (covering `η = 0`). -/
theorem phase_automorph_scaled_le {m q : ℕ} [NeZero q] (b ℓ η B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (g : ℕ) (hg : Odd g) (s : Negacyclic (ZMod q) (2 ^ m))
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : IsKSK b s (galoisAutomorph g hg s) ksk fun j => (η : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext (2 ^ m) q) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (automorphKeySwitch b ℓ g hg ksk ct).phase s =
        galoisAutomorph g hg (ct.phase s) - castPoly ((η : ℤ) • e_ks) ∧
      ∀ i : Fin (2 ^ m), |e_ks.coeffs i| ≤ (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) := by
  rcases Nat.eq_zero_or_pos η with rfl | hη
  · obtain ⟨hph, _⟩ := phase_automorphKeySwitch_noise_le b ℓ 0 hq g hg s ksk
      (fun _ => 0) (by simpa only [Nat.cast_zero, zero_smul] using hksk) (fun _ _ => by simp) ct
    exact ⟨0, by simpa only [Nat.cast_zero, zero_smul, map_zero, sub_zero,
      show (fun _ : Fin ℓ => (0 : Negacyclic ℤ (2 ^ m))) = 0 from rfl, dotProduct_zero] using hph,
      fun _ => by simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero, Nat.cast_nonneg]⟩
  · obtain ⟨hph, hbd⟩ := phase_automorphKeySwitch_noise_le b ℓ (η * B_ksk) hq g hg s ksk
      (fun j => (η : ℤ) • e_int j) hksk (fun j i => by
        simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast,
          Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (he j i) (Nat.cast_nonneg η)) ct
    rw [show (fun j => (η : ℤ) • e_int j) = (η : ℤ) • e_int from rfl, dotProduct_smul] at hph hbd
    refine ⟨_, hph, fun i => ?_⟩
    have hbd' := hbd i
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at hbd'
    have hηZ : (0 : ℤ) < η := Int.natCast_pos.mpr hη
    exact le_of_mul_le_mul_left (hbd'.trans_eq (by
      push_cast
      ring)) hηZ

/-- Exact `η`-scaled phase and `ℓ_∞` noise bound for `rotStep`: returns zero noise at `r = 0`
(requiring no positivity or modulus-decomposition premise) and delegates to
`phase_automorph_scaled_le` at `r ≠ 0`. -/
theorem rotStep_phase_and_noise_le {m q b ℓ η B_ksk : ℕ} (r : ℕ)
    (hq_pos : r ≠ 0 → 0 < q) (hq : r ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ksk : KeySwitchKey (2 ^ m) q ℓ)
    (c : Ciphertext (2 ^ m) q) (w : Negacyclic ℤ (2 ^ m)) (hc : c.phase s = castPoly w)
    (hksk : r ≠ 0 → ∃ e_i : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ r) (Odd.pow odd_five) s) ksk (fun k => (η : ℤ) • e_i k) ∧
      ∀ k l, |(e_i k).coeffs l| ≤ B_ksk) :
    ∃ e : Negacyclic ℤ (2 ^ m),
      (rotStep b ℓ r ksk c).phase s =
        castPoly (galoisAutomorph (5 ^ r) (Odd.pow odd_five) w + (η : ℤ) • e) ∧
      ∀ l, |e.coeffs l| ≤
        ((if r = 0 then 0 else ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℤ) := by
  by_cases hr : r = 0
  · subst hr
    exact ⟨0, by simp [rotStep, hc, galoisAutomorph_one], fun _ => by simp⟩
  · have : NeZero q := ⟨(hq_pos hr).ne'⟩
    obtain ⟨e_i, hi, hei⟩ := hksk hr
    obtain ⟨e, hp, he⟩ := phase_automorph_scaled_le b ℓ η B_ksk (hq hr) (5 ^ r) (Odd.pow odd_five)
      s ksk e_i hi hei c
    refine ⟨-e, ?_, fun l => by simpa [hr] using he l⟩
    simp only [rotStep_of_ne_zero b ℓ hr, hp, hc, ← mapPoly_galoisAutomorph, smul_neg,
      ← sub_eq_add_neg, map_sub]

private theorem totalSumsCt_phase_eq_gen {m q : ℕ} (b ℓ η B_ksk k : ℕ)
    (hq_pos : k ≠ 0 → 0 < q) (hq : k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin k → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin k → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin k,
      IsKSK b s
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) s)
        (rotKeys r) (fun j => (η : ℤ) • e_rot r j))
    (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (msg : Negacyclic (ZMod q) (2 ^ m))
    (hph : ct.phase s = msg) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (totalSumsCt b ℓ rotKeys ct).phase s =
        totalSumsPoly m k msg - (η : ZMod q) • castPoly e_ks ∧
      ∀ i : Fin (2 ^ m),
        |e_ks.coeffs i| ≤ ((2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) := by
  induction k with
  | zero =>
      exact ⟨0, by simp [totalSumsCt, totalSumsPoly, hph], fun _ => by simp⟩
  | succ k ih =>
      have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have : NeZero q := ⟨(hq_pos hk1).ne'⟩
      obtain ⟨e_prev, hph_prev, hbd_prev⟩ := ih (fun _ => hq_pos hk1) (fun _ => hq hk1)
        (fun r => rotKeys r.castSucc) (fun r => e_rot r.castSucc)
        (fun r => hrot r.castSucc) (fun r => he_rot r.castSucc)
      have hcop : Nat.Coprime (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) (2 ^ m) :=
        (Nat.coprime_two_right.mpr (odd_powMod_five m (2 ^ k))).pow_right m
      let τ : Negacyclic ℤ (2 ^ m) →+* Negacyclic ℤ (2 ^ m) :=
        galoisAutomorph (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ k))
      obtain ⟨e_step, hph_step, hbd_step⟩ := by
        simpa only [rotStep, (Nat.two_pow_pos k).ne', ↓reduceIte] using
          phase_automorph_scaled_le b ℓ η B_ksk (hq hk1)
            (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ k))
            s (rotKeys (Fin.last k)) (e_rot (Fin.last k)) (hrot (Fin.last k))
            (he_rot (Fin.last k)) (totalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct)
      refine ⟨e_prev + τ e_prev + e_step, ?_, fun i => ?_⟩
      · rw [totalSumsCt, materializeCiphertext_eq, Ciphertext.phase_add, rotStep,
          ite_eq_right (Nat.two_pow_pos k).ne', hph_step, hph_prev]
        simp only [totalSumsPoly, τ, Nat.cast_smul_eq_nsmul, map_sub, map_add, map_nsmul,
          smul_add, ← mapPoly_galoisAutomorph]
        abel
      · have hτ := abs_galoisAutomorph_le (odd_powMod_five m (2 ^ k)) hcop hbd_prev i
        have hsum : |(e_prev + τ e_prev + e_step).coeffs i| ≤
            |e_prev.coeffs i| + |(τ e_prev).coeffs i| + |e_step.coeffs i| := by
          simp only [Negacyclic.coeffs_add, Pi.add_apply]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        refine hsum.trans ((add_le_add (add_le_add (hbd_prev i) hτ) (hbd_step i)).trans_eq ?_)
        have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        exact_mod_cast (by
          rw [show 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 by
            rw [pow_succ]
            omega]
          ring :
          (2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) +
            (2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) +
            ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk =
          (2 ^ (k + 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk))

/-- Exact integer error decomposition of `totalSumsCt` at noise scale `η`: yields `e_ks` with
`(totalSumsCt b ℓ rotKeys ct).phase s = castPoly (totalSumsPoly m k v_in - η • e_ks)` and
`‖e_ks‖_∞ ≤ (2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)`. Modulus premises are guarded by
`k ≠ 0 →` (key premises over `Fin k` are vacuous at `k = 0`). -/
theorem totalSumsCt_phase_eq {m q : ℕ} (b ℓ η B_ksk k : ℕ)
    (hq_pos : k ≠ 0 → 0 < q) (hq : k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin k → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin k → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin k,
      IsKSK b s
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) s)
        (rotKeys r) (fun j => (η : ℤ) • e_rot r j))
    (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v_in) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (totalSumsCt b ℓ rotKeys ct).phase s =
        castPoly (totalSumsPoly m k v_in - (η : ℤ) • e_ks) ∧
      ∀ i : Fin (2 ^ m),
        |e_ks.coeffs i| ≤ ((2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) := by
  obtain ⟨e_ks, hph_out, hbd⟩ :=
    totalSumsCt_phase_eq_gen b ℓ η B_ksk k hq_pos hq s rotKeys e_rot hrot he_rot ct _ hph
  refine ⟨e_ks, ?_, hbd⟩
  rw [hph_out, ← mapPoly_totalSumsPoly, map_sub, natCast_zsmul, map_nsmul, Nat.cast_smul_eq_nsmul]

private theorem abs_totalSumsPoly_le {m : ℕ} (k : ℕ) {p : Negacyclic ℤ (2 ^ m)} {B : ℕ}
    (hp : ∀ i : Fin (2 ^ m), |p.coeffs i| ≤ B) :
    ∀ i : Fin (2 ^ m), |(totalSumsPoly m k p).coeffs i| ≤ (2 ^ k * B : ℕ) := by
  induction k with
  | zero =>
      intro i
      simpa [totalSumsPoly] using hp i
  | succ k ih =>
      intro i
      have hcop : Nat.Coprime (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) (2 ^ m) :=
        (Nat.coprime_two_right.mpr (odd_powMod_five m (2 ^ k))).pow_right m
      have hτ := abs_galoisAutomorph_le (odd_powMod_five m (2 ^ k)) hcop ih i
      simp only [totalSumsPoly, Negacyclic.coeffs_add, Pi.add_apply]
      calc |(totalSumsPoly m k p).coeffs i +
              (galoisAutomorph (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m))
                (odd_powMod_five m (2 ^ k)) (totalSumsPoly m k p)).coeffs i|
          ≤ |(totalSumsPoly m k p).coeffs i| +
              |(galoisAutomorph (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m))
                (odd_powMod_five m (2 ^ k)) (totalSumsPoly m k p)).coeffs i| := abs_add_le _ _
        _ ≤ ((2 ^ k * B + 2 ^ k * B : ℕ) : ℤ) := by
              push_cast at ih hτ ⊢
              linarith [ih i, hτ]
        _ = (2 ^ (k + 1) * B : ℕ) := by
              rw [pow_succ]
              ring_nf

/-- Phase and exact geometric `ℓ_∞` noise bound for `totalSumsCt` at noise scale `η`:
proves phase `totalSumsPoly m k msg + (η : ZMod q) • castPoly e_out` with
`‖e_out‖_∞ ≤ 2 ^ k * B_in + (2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)`. Modulus premises
are guarded by `k ≠ 0 →` (key premises over `Fin k` are vacuous at `k = 0`). -/
theorem totalSumsCt_phase_and_noise_le {m q : ℕ} (b ℓ η B_ksk B_in k : ℕ)
    (hq_pos : k ≠ 0 → 0 < q) (hq : k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin k → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin k → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin k,
      IsKSK b s
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) s)
        (rotKeys r) (fun j => (η : ℤ) • e_rot r j))
    (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (msg : Negacyclic (ZMod q) (2 ^ m))
    (e_in : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = msg + (η : ZMod q) • castPoly e_in)
    (he_in : ∀ i : Fin (2 ^ m), |e_in.coeffs i| ≤ B_in) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (totalSumsCt b ℓ rotKeys ct).phase s =
        totalSumsPoly m k msg + (η : ZMod q) • castPoly e_out ∧
      ∀ i : Fin (2 ^ m),
        |e_out.coeffs i| ≤
          (2 ^ k * B_in + (2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) := by
  obtain ⟨e_ks, hph_out, hbd_ks⟩ :=
    totalSumsCt_phase_eq_gen b ℓ η B_ksk k hq_pos hq s rotKeys e_rot hrot he_rot ct _ hph
  refine ⟨totalSumsPoly m k e_in - e_ks, ?_, fun i => ?_⟩
  · have hlin : totalSumsPoly m k (msg + (η : ZMod q) • castPoly e_in) =
        totalSumsPoly m k msg + (η : ZMod q) • castPoly (totalSumsPoly m k e_in) := by
      simp only [totalSumsPoly_eq_sum, map_add, Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul,
        map_nsmul, ← Finset.smul_sum, ← mapPoly_galoisAutomorph, ← map_sum]
    rw [hph_out, hlin, map_sub, smul_sub]
    abel
  · simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (abs_totalSumsPoly_le k he_in i) (hbd_ks i))

end Cslib.Crypto.RLWE
