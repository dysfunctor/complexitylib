/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Basic
public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-Independent Homomorphic Bitonic Sorting over TFHE

Formalizes an oblivious homomorphic Batcher bitonic sorting network on `2 ^ depth` TFHE LWE
ciphertexts encrypting bounded natural numbers `a < B` at stride `S` and scale `⌊q / (2 * d)⌋`,
with output noise bounded independently of `depth` and composing directly with `Cslib.BitonicSort`
(background: [Batcher1968], [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Negacyclic ReLU lookup table** (`tfheReluLUT`, `isNegacyclicLUT_tfheReluLUT`,
   `tfheReluLUT_add_eq`, `tfheReluLUT_sub_add_eq_zero`): a single lookup table on `ZMod (2 * d)`
   that is flat on radius-`r` windows around every `S * u` (`0 ≤ u < B`, returning
   `S * u * ⌊q / (2 * d)⌋`) and vanishes on radius-`r` windows around every `-S * u`
   (`0 ≤ u < B`), including across the wrap-around boundary at `0`, whenever `2 * r < S` and
   `2 * S * (B - 1) + 2 * r < d`.
2. **Depth-independent homomorphic compare-and-swap** (`tfheCompareSwap`,
   `tfheCompareSwap_phase_and_noise_le`): computes `(min a b, max a b)` via three programmable
   bootstrappings (`ct_pos := ReLU(ct_a - ct_b)`, `ct_min := ReLU(ct_a - ct_pos)`,
   `ct_max := ReLU(ct_b + ct_pos)`), materializing `ct_pos` once and refreshing both outputs to
   noise at most `pbsNoiseBound` without requiring `2 * d ∣ q`.
3. **Homomorphic bitonic sorting network** (`tfheBitonicSort`,
   `tfheBitonicSort_phase_and_noise_le`): mirrors
   `Cslib.BitonicSort.sort` on `Fin (Cslib.BitonicSort.arity depth) →
   LWECiphertext n q` while storing each intermediate layer in `Vector.ofFn`, preserving the
   slot encoding with output noise at most `if depth = 0 then B_in else pbsNoiseBound`.
4. **Decoding and ordering** (`tfheBitonicDecode`, `tfheBitonicSort_decrypt_eq_sort`,
   `tfheBitonicSort_decrypt_monotone`, `tfheBitonicSort_decrypt_antitone`,
   `tfheBitonicSort_decrypt_perm`): recovers `Cslib.BitonicSort.sort id depth ascending ms`
   slotwise via `ZMod.modulusSwitch (2 * d)` divided by `S`, inheriting monotonicity,
   antitonicity, and permutation preservation from `Cslib.BitonicSort`.

## Scope

* Plaintext integers lie in `{0, ..., B - 1}` and are encoded at stride `S` and scale
  `⌊q / (2 * d)⌋` under a binary LWE secret `s_in : Fin n → Bool`. No `2 * d ∣ q` divisibility is
  assumed; the rounding remainder `q % (2 * d)` is tracked explicitly in the margin and decoding
  inequalities.
* All bounds are deterministic worst-case bounds reusing `TFHE.phase_pbs` and
  `TFHE.exists_offset_mod_eq`; probabilistic noise distributions and runtime bounds are out of
  scope. As in `Cslib.BitonicSort.sort`, `tfheBitonicSort` returns a
  function out of a vector-stored layer pipeline, so callers evaluating multiple outputs should
  avoid rebuilding the outer function repeatedly.
* On `tfheBitonicSort_phase_and_noise_le`, all key, modulus, stride, dimension, and margin
  premises are gated on `depth ≠ 0` (at `depth = 0`, `tfheBitonicSort` is the identity). On
  `tfheBitonicSort_decrypt_eq_sort` and `tfheBitonicSort_decrypt_perm`, `0 < q` is derived from
  the decoding budget, `0 < S` is requested only when `depth = 0` and `1 < B` (at `B ≤ 1`,
  every message is `0` and `0 / S = 0`), and `S * (B - 1) < 2 * d` is requested only at
  `depth = 0`. On `tfheBitonicSort_decrypt_monotone` and `tfheBitonicSort_decrypt_antitone`, all
  premises are gated on `depth ≠ 0` because `Fin (arity 0)` is a subsingleton.
* Homomorphic addition, subtraction, and mask materialization reuse `Add`/`Sub (LWECiphertext n q)`
  and `materializeLWECt` from `CslibFrontier.Crypto.Computational.RLWE.TFHE`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheReluLUT`: negacyclic ReLU lookup table on `ZMod (2 * d)` with
  stride `S`, message bound `B`, and flatness radius `r`.
* `Cslib.Crypto.RLWE.TFHE.tfheCompareSwap`: three-PBS homomorphic compare-and-swap gate returning
  `(ct_min, ct_max)` with refreshed noise.
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicSort`: oblivious homomorphic bitonic sorting network on
  `Fin (Cslib.BitonicSort.arity depth) → LWECiphertext n q`.
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicDecode`: nearest-integer modulus-switch decoder for
  stride-`S`, `⌊q / (2 * d)⌋`-scaled LWE ciphertexts.

## Main results

* `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_tfheReluLUT`,
  `Cslib.Crypto.RLWE.TFHE.tfheReluLUT_add_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheReluLUT_sub_add_eq_zero`: negacyclicity and nonnegative/nonpositive
  flat-window evaluation lemmas for `tfheReluLUT`.
* `Cslib.Crypto.RLWE.TFHE.tfheCompareSwap_phase_and_noise_le`: phase identity and refreshed
  `pbsNoiseBound` noise bound for `tfheCompareSwap`.
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicSort_phase_and_noise_le`: depth-independent phase and noise
  invariant for `tfheBitonicSort` matching `Cslib.BitonicSort.sort id depth ascending ms`.
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicSort_decrypt_eq_sort`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicSort_decrypt_monotone`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicSort_decrypt_antitone`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicSort_decrypt_perm`: exact slotwise decoding, monotonicity,
  antitonicity, and permutation preservation of `tfheBitonicSort`.

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], Proceedings of the
  Spring Joint Computer Conference, AFIPS Conference Proceedings 32, pp. 307--314, 1968.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, Lecture Notes in Computer Science 10031, pp. 3--33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, Lecture Notes in Computer Science 8042, pp. 75--92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.BitonicSort
open scoped _root_.Matrix

/-! ### 1. Negacyclic ReLU Lookup Table -/

/-- Negacyclic ReLU lookup table on `ZMod (2 * d)` with stride `S`, message bound `B`, and
flatness radius `r`, outputting `S * k * ⌊q / (2 * d)⌋` for `x` within `r` of `S * k`
(`0 ≤ k < B`), `0` on the remaining nonnegative half below `d`, and the negated value on
`[d, 2 * d)`. -/
@[expose] def tfheReluLUT (d q S B r : ℕ) (x : ZMod (2 * d)) : ZMod q :=
  if x.val < d then
    if x.val ≤ S * (B - 1) + r then
      (((S * ((x.val + r) / S) : ℕ) * (q / (2 * d) : ℕ) : ℕ) : ZMod q)
    else 0
  else
    let y := x.val - d
    if y ≤ S * (B - 1) + r then
      -((((S * ((y + r) / S) : ℕ) * (q / (2 * d) : ℕ) : ℕ) : ZMod q))
    else 0

private theorem neg_natCast_val {M t : ℕ} (ht0 : 0 < t) (ht : t < M) :
    (-((t : ℕ) : ZMod M)).val = M - t := by
  have heq : -((t : ℕ) : ZMod M) = ((M - t : ℕ) : ZMod M) := by
    apply neg_eq_of_add_eq_zero_left
    rw [← Nat.cast_add, Nat.sub_add_cancel ht.le, ZMod.natCast_self]
  rw [heq]
  exact ZMod.val_natCast_of_lt (by omega)

/-- `tfheReluLUT` is negacyclic (`f (k + d) = -f k`) for all parameters `d, q, S, B, r`. -/
theorem isNegacyclicLUT_tfheReluLUT (d q S B r : ℕ) :
    IsNegacyclicLUT d q (tfheReluLUT d q S B r) := by
  intro k
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [tfheReluLUT]
  · have : NeZero (2 * d) := ⟨by omega⟩
    have hk : k.val < 2 * d := ZMod.val_lt k
    have hadd : (k + (d : ZMod (2 * d))).val = if k.val < d then k.val + d else k.val - d := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.add_mod_eq_ite]
      rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
      split_ifs <;> omega
    dsimp only [tfheReluLUT]
    rw [hadd]
    by_cases hlt : k.val < d
    · simp only [hlt, ↓reduceIte, show ¬ (k.val + d < d) by omega, Nat.add_sub_cancel]
      split_ifs <;> simp
    · simp only [hlt, ↓reduceIte, show k.val - d < d by omega]
      split_ifs <;> simp

/-- Nonnegative flat-window evaluation of `tfheReluLUT`: for `u < B` and `|δ| ≤ r`,
`tfheReluLUT` evaluates to `S * u * ⌊q / (2 * d)⌋`, including across wrap-around at `u = 0`. -/
theorem tfheReluLUT_add_eq {d q S B r u : ℕ} (hu : u < B) (hS : 2 * r < S)
    (hd : S * (B - 1) + 2 * r < d) {δ : ℤ} (hδ : |δ| ≤ r) :
    tfheReluLUT d q S B r (((S * u : ℕ) : ZMod (2 * d)) + (δ : ZMod (2 * d))) =
      (((S * u : ℕ) * (q / (2 * d) : ℕ) : ℕ) : ZMod q) := by
  have hSu_le : S * u ≤ S * (B - 1) := Nat.mul_le_mul_left S (by omega)
  have hδ_le := abs_le.mp hδ
  rcases Int.le_total 0 δ with hδ0 | hδ0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hδ0
    have hk : k ≤ r := by omega
    have hval : (((S * u : ℕ) : ZMod (2 * d)) + (k : ZMod (2 * d))).val = S * u + k := by
      rw [← Nat.cast_add]
      exact ZMod.val_natCast_of_lt (by omega)
    have hdiv : (S * u + k + r) / S = u := by
      rw [add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    simp only [Int.cast_natCast, tfheReluLUT, hval, show S * u + k < d by omega, ↓reduceIte,
      show S * u + k ≤ S * (B - 1) + r by omega, hdiv]
  · obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.mpr hδ0)
    have hδ' : δ = -(k : ℤ) := by omega
    have hk : k ≤ r := by omega
    subst hδ'
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have hval : (0 : ZMod (2 * d)).val = 0 := ZMod.val_zero
        simp [tfheReluLUT, hval, show 0 < d by omega, Nat.div_eq_of_lt (by omega : r < S)]
      · have hval : (-((k : ℕ) : ZMod (2 * d))).val = 2 * d - k :=
          neg_natCast_val hk0 (by omega)
        simp only [mul_zero, Nat.cast_zero, zero_add, Int.cast_neg, Int.cast_natCast, tfheReluLUT,
          hval, show ¬ (2 * d - k < d) by omega, ↓reduceIte,
          show ¬ (2 * d - k - d ≤ S * (B - 1) + r) by omega, zero_mul]
    · have hkS : k ≤ S * u := by
        have : S ≤ S * u := Nat.le_mul_of_pos_right S hu0
        omega
      have hsub : ((S * u : ℕ) : ZMod (2 * d)) - (k : ZMod (2 * d)) =
          ((S * u - k : ℕ) : ZMod (2 * d)) := (Nat.cast_sub hkS).symm
      have hval : (((S * u : ℕ) : ZMod (2 * d)) + -((k : ℕ) : ZMod (2 * d))).val = S * u - k := by
        rw [← sub_eq_add_neg, hsub]
        exact ZMod.val_natCast_of_lt (by omega)
      have hdiv : (S * u - k + r) / S = u := by
        rw [show S * u - k + r = S * u + (r - k) by omega, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), add_zero]
      simp only [Int.cast_neg, Int.cast_natCast, tfheReluLUT, hval, show S * u - k < d by omega,
        ↓reduceIte, show S * u - k ≤ S * (B - 1) + r by omega, hdiv]

/-- Nonpositive flat-window evaluation of `tfheReluLUT`: for `a ≤ b < B` and `|δ| ≤ r`,
`tfheReluLUT` vanishes at `S * a - S * b + δ`. -/
theorem tfheReluLUT_sub_add_eq_zero {d q S B r a b : ℕ} (hab : a ≤ b) (hb : b < B)
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d) {δ : ℤ} (hδ : |δ| ≤ r) :
    tfheReluLUT d q S B r
      (((S * a : ℕ) : ZMod (2 * d)) - ((S * b : ℕ) : ZMod (2 * d)) + (δ : ZMod (2 * d))) = 0 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have h2S : 2 * S * (B - 1) = 2 * (S * (B - 1)) := mul_assoc 2 S (B - 1)
    simpa only [sub_self, mul_zero, Nat.cast_zero, zero_mul] using
      tfheReluLUT_add_eq (d := d) (q := q) (u := 0) (by omega : 0 < B) hS (by omega) hδ
  · set u := b - a
    have hu_pos : 0 < u := by omega
    have hSu_lo : S ≤ S * u := Nat.le_mul_of_pos_right S hu_pos
    have hSu_hi : S * u ≤ S * (B - 1) := Nat.mul_le_mul_left S (by omega)
    have h2S : 2 * S * (B - 1) = 2 * (S * (B - 1)) := mul_assoc 2 S (B - 1)
    have hδ_le := abs_le.mp hδ
    set t := ((S * u : ℤ) - δ).toNat
    have ht_eq : (t : ℤ) = (S * u : ℤ) - δ := Int.toNat_of_nonneg (by omega)
    have ht_lo : 0 < t := by omega
    have ht_hi : t ≤ S * (B - 1) + r := by omega
    have hx : ((S * a : ℕ) : ZMod (2 * d)) - ((S * b : ℕ) : ZMod (2 * d)) + (δ : ZMod (2 * d)) =
        -((t : ℕ) : ZMod (2 * d)) := by
      have hz : ((S * a : ℕ) : ℤ) - ((S * b : ℕ) : ℤ) + δ = -(t : ℤ) := by
        have hmul : S * a + S * u = S * b := by rw [← Nat.mul_add, Nat.add_sub_cancel' hab]
        omega
      have := congrArg (Int.cast (R := ZMod (2 * d))) hz
      simpa only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast] using this
    rw [hx, tfheReluLUT, neg_natCast_val ht_lo (by omega)]
    simp only [show ¬ (2 * d - t < d) by omega, ↓reduceIte,
      show ¬ (2 * d - t - d ≤ S * (B - 1) + r) by omega]

/-! ### 2. Depth-Independent Homomorphic Compare-and-Swap -/

/-- Three-PBS homomorphic compare-and-swap gate returning `(ct_min, ct_max)` with refreshed noise,
materializing the intermediate ReLU ciphertext `ct_pos` once. -/
def tfheCompareSwap {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct_a ct_b : LWECiphertext n q) : LWECiphertext n q × LWECiphertext n q :=
  let lut := tfheReluLUT d q S B r
  let ct_pos := materializeLWECt (pbs b_g b_ks bk ksk lut (ct_a - ct_b))
  (pbs b_g b_ks bk ksk lut (ct_a - ct_pos), pbs b_g b_ks bk ksk lut (ct_b + ct_pos))

private theorem abs_scaled_signed_sub_le {d q S B B_e : ℕ} [NeZero d] [NeZero q]
    {z e : ℤ} (hz_bd : |z| ≤ (S * (B - 1) : ℕ)) (he_bd : |e| ≤ B_e) :
    ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * ((z * (q / (2 * d) : ℕ) + e : ℤ) : ℚ) -
        (((z : ZMod (2 * d)).val : ℚ) + (k_wrap : ℚ) * ((2 * d : ℕ) : ℚ))| ≤
      (2 * d : ℚ) / q * (B_e : ℚ) +
        ((S * (B - 1) : ℕ) : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hv : ((z : ZMod (2 * d)).val : ℤ) = z % (2 * d : ℤ) := by
    rw [ZMod.val_intCast]
    push_cast
    rfl
  have hkz : (z : ℚ) = ((z : ZMod (2 * d)).val : ℚ) + (z / (2 * d : ℤ) : ℤ) * (2 * d : ℚ) := by
    exact_mod_cast (by linarith [Int.emod_add_mul_ediv z (2 * d : ℤ)] :
      z = ((z : ZMod (2 * d)).val : ℤ) + z / (2 * d : ℤ) * (2 * d : ℤ))
  have hdiv : (2 * d : ℚ) * ((q / (2 * d) : ℕ) : ℚ) + ((q % (2 * d) : ℕ) : ℚ) = q := by
    exact_mod_cast Nat.div_add_mod q (2 * d)
  have hdiff : (2 * d : ℚ) / q * ((z * (q / (2 * d) : ℕ) + e : ℤ) : ℚ) -
      (((z : ZMod (2 * d)).val : ℚ) + ((z / (2 * d : ℤ) : ℤ) : ℚ) * ((2 * d : ℕ) : ℚ)) =
      (2 * d : ℚ) / q * (e : ℚ) - (z : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hq_pos.ne']
    linear_combination (z : ℚ) * hdiv + (q : ℚ) * hkz
  refine ⟨z / (2 * d : ℤ), hdiff ▸ (abs_sub _ _).trans ?_⟩
  simp only [abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
  gcongr
  · exact_mod_cast he_bd
  · exact_mod_cast hz_bd

private theorem pbs_relu_of_signed {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks S B r B_e : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : 4 * d * B_e + 2 * (S * (B - 1)) * (q % (2 * d)) +
      q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (ct : LWECiphertext n q) (z e : ℤ)
    (hz_bd : |z| ≤ (S * (B - 1) : ℕ)) (he_bd : |e| ≤ B_e)
    (hct : ct.phase (binarySecret q s_in) = ((z * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q))
    (out : ZMod q)
    (hlut : ∀ δ : ℤ, |δ| ≤ r →
      tfheReluLUT d q S B r ((z : ZMod (2 * d)) + (δ : ZMod (2 * d))) = out) :
    ∃ e_out : ℤ,
      (pbs b_g b_ks bk ksk (tfheReluLUT d q S B r) ct).phase (binarySecret q s_in) =
        out + (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  obtain ⟨μ_ms, e_out, _, hms_bd, hpbs_ph, hpbs_bd⟩ := phase_pbs b_g b_ks B_rgsw B_lweks hq_g
    hq_ks S_rlwe s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk _
    (isNegacyclicLUT_tfheReluLUT d q S B r) ct (z * (q / (2 * d) : ℕ) + e) hct
  obtain ⟨δ, hδ_q, hμ⟩ := exists_offset_mod_eq (M := 2 * d) μ_ms (z : ZMod (2 * d))
    ((2 * d : ℚ) / q * ((z * (q / (2 * d) : ℕ) + e : ℤ) : ℚ)) _
    ((1 + (BitString.weight s_in : ℚ)) / 2) hms_bd (abs_scaled_signed_sub_le hz_bd he_bd)
  have hδ : |δ| ≤ r := by
    have hm : 4 * (d : ℚ) * (B_e : ℚ) + 2 * ((S * (B - 1) : ℕ) : ℚ) * ((q % (2 * d) : ℕ) : ℚ) +
        (q : ℚ) * (1 + (BitString.weight s_in : ℚ)) ≤ 2 * (q : ℚ) * (r : ℚ) := by
      exact_mod_cast hmargin
    have htr : (2 * d : ℚ) / q * (B_e : ℚ) +
        ((S * (B - 1) : ℕ) : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (BitString.weight s_in : ℚ)) / 2 ≤ (r : ℚ) :=
      (mul_le_mul_iff_left₀ (by positivity : (0 : ℚ) < 2 * q)).mp (by
        field_simp
        linarith)
    exact_mod_cast hδ_q.trans htr
  exact ⟨e_out, by rwa [hμ, hlut δ hδ] at hpbs_ph, hpbs_bd⟩

/-- Phase identity and refreshed `pbsNoiseBound` noise bound for `tfheCompareSwap`: given
`ct_a, ct_b` encrypting `a, b < B` at stride `S` and scale `⌊q / (2 * d)⌋` with noise at most
`B_in`, the two outputs encrypt `min a b` and `max a b` with noise at most `pbsNoiseBound`. -/
theorem tfheCompareSwap_phase_and_noise_le {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks S B r B_in : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : 4 * d * (B_in + max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (ct_a ct_b : LWECiphertext n q) (a b : ℕ) (ha : a < B) (hb : b < B)
    (hct_a : ∃ e_a : ℤ, ct_a.phase (binarySecret q s_in) =
      ((((S * a : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e_a : ℤ) : ZMod q) ∧ |e_a| ≤ B_in)
    (hct_b : ∃ e_b : ℤ, ct_b.phase (binarySecret q s_in) =
      ((((S * b : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e_b : ℤ) : ZMod q) ∧ |e_b| ≤ B_in) :
    let out := tfheCompareSwap b_g b_ks S B r bk ksk ct_a ct_b
    (∃ e_min : ℤ, out.1.phase (binarySecret q s_in) =
      ((((S * min a b : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e_min : ℤ) : ZMod q) ∧
      |e_min| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ)) ∧
    (∃ e_max : ℤ, out.2.phase (binarySecret q s_in) =
      ((((S * max a b : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e_max : ℤ) : ZMod q) ∧
      |e_max| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ)) := by
  obtain ⟨e_a, hph_a, he_a⟩ := hct_a
  obtain ⟨e_b, hph_b, he_b⟩ := hct_b
  have hea := abs_le.mp he_a
  have heb := abs_le.mp he_b
  have h2S : 2 * S * (B - 1) = 2 * (S * (B - 1)) := mul_assoc 2 S (B - 1)
  have hml := le_max_left B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)
  have hmr := le_max_right B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)
  have hS_bd {u : ℕ} (hu : u < B) : S * u ≤ S * (B - 1) := Nat.mul_le_mul_left S (by omega)
  have hS_a := hS_bd ha
  have hS_b := hS_bd hb
  set Δ : ℕ := q / (2 * d)
  let B_tot := B_in + max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)
  let step := pbs_relu_of_signed b_g b_ks B_rgsw B_lweks S B r B_tot hq_g hq_ks s_in S_rlwe
    bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk hmargin
  let ct_pos := materializeLWECt (pbs b_g b_ks bk ksk (tfheReluLUT d q S B r) (ct_a - ct_b))
  obtain ⟨e_pos, hph_pos, he_pos⟩ := step (ct_a - ct_b) ((S * a : ℕ) - (S * b : ℕ))
    (e_a - e_b) (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩)
    (by
      rw [LWECiphertext.phase_sub, hph_a, hph_b]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      ring)
    (((S * (a - b) : ℕ) * (Δ : ℕ) : ℕ) : ZMod q)
    (fun δ hδ => by
      rcases Nat.le_total a b with hab | hba
      · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
          tfheReluLUT_sub_add_eq_zero hab hb hS hd hδ, Nat.sub_eq_zero_of_le hab]
        simp
      · rw [show ((S * a : ℕ) : ℤ) - ((S * b : ℕ) : ℤ) = ((S * (a - b) : ℕ) : ℤ) by
          have := Nat.mul_le_mul_left S hba
          rw [Nat.mul_sub]
          omega, Int.cast_natCast]
        exact tfheReluLUT_add_eq (by omega) hS (by omega) hδ)
  have hep := abs_le.mp he_pos
  have refresh (ct : LWECiphertext n q) (u : ℕ) (hu : u < B) (e : ℤ) (he : |e| ≤ B_tot)
      (hph : ct.phase (binarySecret q s_in) = ((((S * u : ℕ) : ℤ) * (Δ : ℕ) + e : ℤ) : ZMod q)) :
      ∃ e_out : ℤ, (pbs b_g b_ks bk ksk (tfheReluLUT d q S B r) ct).phase (binarySecret q s_in) =
        ((((S * u : ℕ) : ℤ) * (Δ : ℕ) + e_out : ℤ) : ZMod q) ∧
        |e_out| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using
      step ct ((S * u : ℕ) : ℤ) e
        (by simpa only [abs_of_nonneg (Int.natCast_nonneg _)] using Int.ofNat_le.mpr (hS_bd hu))
        he hph (((S * u : ℕ) * (Δ : ℕ) : ℕ) : ZMod q)
        (fun δ hδ => by simpa only [Int.cast_natCast] using tfheReluLUT_add_eq hu hS (by omega) hδ)
  refine ⟨refresh (ct_a - ct_pos) (min a b) (by omega) (e_a - e_pos)
    (abs_le.mpr ⟨by omega, by omega⟩) (by
      have hcast : ((min a b : ℕ) : ZMod q) = (a : ℕ) - (a - b : ℕ) :=
        eq_sub_of_add_eq (by rw [← Nat.cast_add, show min a b + (a - b) = a by omega])
      simp only [LWECiphertext.phase_sub, ct_pos, materializeLWECt_eq, hph_a, hph_pos, Int.cast_add,
        Int.cast_mul, Int.cast_sub, Int.cast_natCast, hcast, Nat.cast_mul]
      ring),
    refresh (ct_b + ct_pos) (max a b) (by omega) (e_b + e_pos)
    (abs_le.mpr ⟨by omega, by omega⟩) (by
      have hmul : S * max a b = S * b + S * (a - b) :=
        (congrArg (S * ·) (show max a b = b + (a - b) by omega)).trans (Nat.mul_add _ _ _)
      simp only [LWECiphertext.phase_add, ct_pos, materializeLWECt_eq, hph_b, hph_pos, hmul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
      ring)⟩

/-! ### 3. Homomorphic Bitonic Sorting Network -/

private def tfheCompareLayerVec {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ascending : Bool) (cts : Vector (LWECiphertext n q) (k + k)) :
    Vector (LWECiphertext n q) (k + k) :=
  let pairs := Vector.ofFn fun i : Fin k =>
    tfheCompareSwap b_g b_ks S B r bk ksk (cts.get (Fin.castAdd k i)) (cts.get (Fin.natAdd k i))
  Vector.ofFn (Fin.addCases
    (fun i => if ascending then (pairs.get i).1 else (pairs.get i).2)
    (fun i => if ascending then (pairs.get i).2 else (pairs.get i).1))

private def tfheBitonicMergeVec {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    (depth : ℕ) → Bool → Vector (LWECiphertext n q) (arity depth) →
      Vector (LWECiphertext n q) (arity depth)
  | 0, _, cts => cts
  | depth + 1, ascending, cts =>
    let compared := tfheCompareLayerVec b_g b_ks S B r bk ksk ascending cts
    let lo := tfheBitonicMergeVec b_g b_ks S B r bk ksk depth ascending
      (Vector.ofFn (compared.get ∘ Fin.castAdd (arity depth)))
    let hi := tfheBitonicMergeVec b_g b_ks S B r bk ksk depth ascending
      (Vector.ofFn (compared.get ∘ Fin.natAdd (arity depth)))
    Vector.ofFn (n := arity depth + arity depth) (Fin.append lo.get hi.get)

private def tfheBitonicSortVec {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    (depth : ℕ) → Bool → Vector (LWECiphertext n q) (arity depth) →
      Vector (LWECiphertext n q) (arity depth)
  | 0, _, cts => cts
  | depth + 1, ascending, cts =>
    let lo := tfheBitonicSortVec b_g b_ks S B r bk ksk depth true
      (Vector.ofFn (cts.get ∘ Fin.castAdd (arity depth)))
    let hi := tfheBitonicSortVec b_g b_ks S B r bk ksk depth false
      (Vector.ofFn (cts.get ∘ Fin.natAdd (arity depth)))
    tfheBitonicMergeVec b_g b_ks S B r bk ksk (depth + 1) ascending
      (Vector.ofFn (Fin.append lo.get hi.get))

/-- Homomorphic Batcher bitonic sorter on `2 ^ depth` ciphertexts, returning `cts` unchanged at
`depth = 0` and storing every intermediate layer in `Vector` for `depth ≥ 1`. -/
def tfheBitonicSort {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (depth : ℕ) (ascending : Bool) (cts : Fin (arity depth) → LWECiphertext n q) :
    Fin (arity depth) → LWECiphertext n q :=
  match depth with
  | 0 => cts
  | depth + 1 =>
    (tfheBitonicSortVec b_g b_ks S B r bk ksk (depth + 1) ascending (Vector.ofFn cts)).get

private def EncSlot (d q n S B B_e : ℕ) (s_in : Fin n → Bool)
    (ct : LWECiphertext n q) (a : ℕ) : Prop :=
  a < B ∧ ∃ e : ℤ,
    ct.phase (binarySecret q s_in) = ((((S * a : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) ∧
    |e| ≤ B_e

private theorem compareLayer_id_eq {k : ℕ} (ascending : Bool) (ms : Fin (k + k) → ℕ) (i : Fin k) :
    compareLayer id ascending ms (Fin.castAdd k i) =
      (if ascending then min (ms (Fin.castAdd k i)) (ms (Fin.natAdd k i))
       else max (ms (Fin.castAdd k i)) (ms (Fin.natAdd k i))) ∧
    compareLayer id ascending ms (Fin.natAdd k i) =
      (if ascending then max (ms (Fin.castAdd k i)) (ms (Fin.natAdd k i))
       else min (ms (Fin.castAdd k i)) (ms (Fin.natAdd k i))) := by
  constructor <;> cases ascending <;>
    dsimp only [compareLayer, compareLayer.source, Function.comp_def, id] <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> omega

private theorem encSlot_compareLayerVec {d q ℓ ℓ_ks n k : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks S B r B_in : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : ∀ t j i, |(e₀ t j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ t j i, |(e₁ t j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : 4 * d * (B_in + max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (ascending : Bool) (cts : Vector (LWECiphertext n q) (k + k)) (ms : Fin (k + k) → ℕ)
    (hct : ∀ i, EncSlot d q n S B B_in s_in (cts.get i) (ms i)) (j : Fin (k + k)) :
    EncSlot d q n S B (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) s_in
      ((tfheCompareLayerVec b_g b_ks S B r bk ksk ascending cts).get j)
      (compareLayer id ascending ms j) := by
  dsimp only [tfheCompareLayerVec]
  rw [Vector.get_ofFn]
  have hswap (i : Fin k) :=
    tfheCompareSwap_phase_and_noise_le b_g b_ks B_rgsw B_lweks S B r B_in hq_g hq_ks hS hd s_in
      S_rlwe bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk hmargin _ _ _ _
      (hct (Fin.castAdd k i)).1 (hct (Fin.natAdd k i)).1
      (hct (Fin.castAdd k i)).2 (hct (Fin.natAdd k i)).2
  cases j using Fin.addCases with
  | left i =>
    have ⟨hlo, _⟩ := compareLayer_id_eq ascending ms i
    rw [Fin.addCases_left, hlo]
    cases ascending
    · simp only [Bool.false_eq_true, ↓reduceIte, Vector.get_ofFn]
      exact ⟨max_lt (hct (Fin.castAdd k i)).1 (hct (Fin.natAdd k i)).1, (hswap i).2⟩
    · simp only [↓reduceIte, Vector.get_ofFn]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) (hct (Fin.castAdd k i)).1, (hswap i).1⟩
  | right i =>
    have ⟨_, hhi⟩ := compareLayer_id_eq ascending ms i
    rw [Fin.addCases_right, hhi]
    cases ascending
    · simp only [Bool.false_eq_true, ↓reduceIte, Vector.get_ofFn]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) (hct (Fin.castAdd k i)).1, (hswap i).1⟩
    · simp only [↓reduceIte, Vector.get_ofFn]
      exact ⟨max_lt (hct (Fin.castAdd k i)).1 (hct (Fin.natAdd k i)).1, (hswap i).2⟩

private theorem encSlot_bitonicMergeVec {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks S B r B_in : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : ∀ t j i, |(e₀ t j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ t j i, |(e₁ t j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : 8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (depth : ℕ) (ascending : Bool) (cts : Vector (LWECiphertext n q) (arity depth))
    (ms : Fin (arity depth) → ℕ)
    (hct : ∀ i, EncSlot d q n S B B_in s_in (cts.get i) (ms i)) (j : Fin (arity depth)) :
    EncSlot d q n S B
      (if depth = 0 then B_in else pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) s_in
      ((tfheBitonicMergeVec b_g b_ks S B r bk ksk depth ascending cts).get j)
      (merge id depth ascending ms j) := by
  induction depth generalizing B_in ascending with
  | zero => exact hct j
  | succ depth ih =>
    set B_pbs := pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks
    have hlay := encSlot_compareLayerVec b_g b_ks B_rgsw B_lweks S B r B_in hq_g hq_ks hS hd
      s_in S_rlwe bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk
      (by nlinarith [le_max_left B_in B_pbs]) ascending cts ms hct
    have hm2 : 8 * d * max B_pbs B_pbs + 2 * (S * (B - 1)) * (q % (2 * d)) +
        q * (1 + BitString.weight s_in) ≤ 2 * q * r := by
      rw [max_self]
      nlinarith [le_max_right B_in B_pbs]
    dsimp only [arity] at cts ms j hct hlay ⊢
    dsimp only [tfheBitonicMergeVec, merge]
    rw [Vector.get_ofFn]
    have half (f : Fin (arity depth) → Fin (arity depth + arity depth)) (i : Fin (arity depth)) :
        EncSlot d q n S B (if depth + 1 = 0 then B_in else B_pbs) s_in
          ((tfheBitonicMergeVec b_g b_ks S B r bk ksk depth ascending
            (Vector.ofFn ((tfheCompareLayerVec b_g b_ks S B r bk ksk ascending cts).get ∘ f))).get
            i)
          (merge id depth ascending (compareLayer id ascending ms ∘ f) i) := by
      simpa only [ite_self, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using
        ih B_pbs hm2 ascending _ _
          (fun t => by simpa only [Vector.get_ofFn, Function.comp_def] using hlay (f t)) i
    cases j using Fin.addCases with
    | left i => simpa only [Fin.append_left] using half (Fin.castAdd (arity depth)) i
    | right i => simpa only [Fin.append_right] using half (Fin.natAdd (arity depth)) i

private theorem encSlot_bitonicSortVec {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks S B r B_in : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : ∀ t j i, |(e₀ t j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ t j i, |(e₁ t j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : 8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (depth : ℕ) (ascending : Bool) (cts : Vector (LWECiphertext n q) (arity depth))
    (ms : Fin (arity depth) → ℕ)
    (hct : ∀ i, EncSlot d q n S B B_in s_in (cts.get i) (ms i)) (j : Fin (arity depth)) :
    EncSlot d q n S B
      (if depth = 0 then B_in else pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) s_in
      ((tfheBitonicSortVec b_g b_ks S B r bk ksk depth ascending cts).get j)
      (sort id depth ascending ms j) := by
  induction depth generalizing ascending with
  | zero => exact hct j
  | succ depth ih =>
    set B_sub := if depth = 0 then B_in else pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks
    have hhm : 8 * d * max B_sub (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r := by
      have : max B_sub (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) ≤
          max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) := by
        dsimp only [B_sub]
        split_ifs
        · exact le_rfl
        · rw [max_self]
          exact le_max_right _ _
      nlinarith
    refine encSlot_bitonicMergeVec b_g b_ks B_rgsw B_lweks S B r B_sub hq_g hq_ks hS hd
      s_in S_rlwe bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk hhm (depth + 1) ascending _ _
      (fun t => ?_) j
    dsimp only [arity] at t cts ms hct ⊢
    cases t using Fin.addCases with
    | left i =>
      rw [Vector.get_ofFn, Fin.append_left, Fin.append_left]
      exact ih true _ _ (fun u => by
        simpa only [Vector.get_ofFn, Function.comp_def] using hct (Fin.castAdd _ u)) i
    | right i =>
      rw [Vector.get_ofFn, Fin.append_right, Fin.append_right]
      exact ih false _ _ (fun u => by
        simpa only [Vector.get_ofFn, Function.comp_def] using hct (Fin.natAdd _ u)) i

/-- Depth-independent phase identity and noise bound for `tfheBitonicSort`: for any `depth : ℕ`,
every output slot `i` encrypts `Cslib.BitonicSort.sort id depth ascending ms i` at stride `S` and
scale `⌊q / (2 * d)⌋` with noise at most `if depth = 0 then B_in else pbsNoiseBound`. All key,
modulus, stride, dimension, and margin premises are gated on `depth ≠ 0`. -/
theorem tfheBitonicSort_phase_and_noise_le {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    (b_g b_ks B_rgsw B_lweks S B r B_in depth : ℕ)
    (hq_pos : depth ≠ 0 → 0 < q)
    (hq_g : depth ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : depth ≠ 0 → 2 * r < S) (hd : depth ≠ 0 → 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : depth ≠ 0 → IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : depth ≠ 0 → ∀ t j i, |(e₀ t j).coeffs i| ≤ B_rgsw)
    (he₁ : depth ≠ 0 → ∀ t j i, |(e₁ t j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : depth ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : depth ≠ 0 → ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : depth ≠ 0 →
      8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (ascending : Bool) (cts : Fin (arity depth) → LWECiphertext n q) (ms : Fin (arity depth) → ℕ)
    (hms : ∀ i, ms i < B)
    (hct : ∀ i, ∃ e : ℤ, (cts i).phase (binarySecret q s_in) =
      ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ B_in)
    (i : Fin (arity depth)) :
    sort id depth ascending ms i < B ∧
    ∃ e_out : ℤ,
      (tfheBitonicSort b_g b_ks S B r bk ksk depth ascending cts i).phase
          (binarySecret q s_in) =
        ((((S * sort id depth ascending ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e_out : ℤ) :
          ZMod q) ∧
      |e_out| ≤
        ((if depth = 0 then B_in else pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) :
          ℤ) := by
  cases depth with
  | zero => exact ⟨hms i, hct i⟩
  | succ depth =>
    have hne : depth + 1 ≠ 0 := Nat.succ_ne_zero depth
    have : NeZero q := ⟨(hq_pos hne).ne'⟩
    exact encSlot_bitonicSortVec b_g b_ks B_rgsw B_lweks S B r B_in (hq_g hne) (hq_ks hne)
      (hS hne) (hd hne) s_in S_rlwe bk e₀ e₁ (hbk hne) (he₀ hne) (he₁ hne) ksk e_ksk (hksk hne)
      (he_ksk hne) (hmargin hne) (depth + 1) ascending (Vector.ofFn cts) ms
      (fun j => ⟨hms j, by simpa only [Vector.get_ofFn] using hct j⟩) i

/-! ### 4. Decoding and Ordering -/

/-- Decode a stride-`S`, `⌊q / (2 * d)⌋`-scaled LWE ciphertext to a natural number via
nearest-integer modulus switching to `ZMod (2 * d)` followed by division by `S`. -/
@[expose] def tfheBitonicDecode (d q n S : ℕ) (s_in : Fin n → Bool)
    (ct : LWECiphertext n q) : ℕ :=
  (ZMod.modulusSwitch (2 * d) (ct.phase (binarySecret q s_in))).val / S

/-- Exact slotwise decryption of `tfheBitonicSort` to `Cslib.BitonicSort.sort id depth ascending
ms`. `0 < q` is derived from `hdec`; `0 < S` is requested only at `depth = 0` with `1 < B`,
`S * (B - 1) < 2 * d` only at `depth = 0`, and all PBS premises on `depth ≠ 0`. -/
theorem tfheBitonicSort_decrypt_eq_sort {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    (b_g b_ks B_rgsw B_lweks S B r B_in depth : ℕ)
    (hS_pos : depth = 0 → 1 < B → 0 < S) (hfit : depth = 0 → S * (B - 1) < 2 * d)
    (hq_g : depth ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : depth ≠ 0 → 2 * r < S) (hd : depth ≠ 0 → 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : depth ≠ 0 → IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : depth ≠ 0 → ∀ t j i, |(e₀ t j).coeffs i| ≤ B_rgsw)
    (he₁ : depth ≠ 0 → ∀ t j i, |(e₁ t j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : depth ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : depth ≠ 0 → ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : depth ≠ 0 →
      8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) *
        (if depth = 0 then B_in else pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    (ascending : Bool) (cts : Fin (arity depth) → LWECiphertext n q) (ms : Fin (arity depth) → ℕ)
    (hms : ∀ i, ms i < B)
    (hct : ∀ i, ∃ e : ℤ, (cts i).phase (binarySecret q s_in) =
      ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ B_in)
    (i : Fin (arity depth)) :
    tfheBitonicDecode d q n S s_in (tfheBitonicSort b_g b_ks S B r bk ksk depth ascending cts i) =
      sort id depth ascending ms i := by
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  obtain ⟨hlt, e_out, hph, hbd⟩ := tfheBitonicSort_phase_and_noise_le b_g b_ks B_rgsw B_lweks
    S B r B_in depth (fun _ => Nat.zero_lt_of_lt hdec) hq_g hq_ks hS hd s_in S_rlwe bk e₀ e₁
    hbk he₀ he₁ ksk e_ksk hksk he_ksk hmargin ascending cts ms hms hct i
  have hfit' : S * (B - 1) < 2 * d := by
    by_cases h0 : depth = 0
    · exact hfit h0
    · have := hd h0
      have := mul_assoc 2 S (B - 1)
      omega
  have hSa : S * sort id depth ascending ms i < 2 * d :=
    lt_of_le_of_lt (Nat.mul_le_mul_left S (by omega)) hfit'
  set m : ZMod (2 * d) := ((S * sort id depth ascending ms i : ℕ) : ZMod (2 * d))
  have hm_val : m.val = S * sort id depth ascending ms i := ZMod.val_natCast_of_lt hSa
  rw [tfheBitonicDecode, hph, show ((((S * sort id depth ascending ms i : ℕ) : ℤ) *
      (q / (2 * d) : ℕ) + e_out : ℤ) : ZMod q) =
      ((((q / (2 * d) : ℕ) : ℤ) * (m.val : ℤ) + e_out : ℤ) : ZMod q) by rw [hm_val, mul_comm],
    Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hdec, hm_val]
  by_cases hS0 : S = 0
  · subst hS0
    have hB1 : B ≤ 1 := by
      by_contra hgt
      have h0 : depth = 0 := by_contra fun hn => Nat.not_lt_zero _ (hS hn)
      exact absurd (hS_pos h0 (by omega)) (lt_irrefl 0)
    simp [show sort id depth ascending ms i = 0 by omega]
  · exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hS0)

private theorem decrypt_eq_sort_succ {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    (b_g b_ks B_rgsw B_lweks S B r B_in depth : ℕ)
    (hq_g : depth + 1 ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : depth + 1 ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : depth + 1 ≠ 0 → 2 * r < S) (hd : depth + 1 ≠ 0 → 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : depth + 1 ≠ 0 → IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : depth + 1 ≠ 0 → ∀ t j i, |(e₀ t j).coeffs i| ≤ B_rgsw)
    (he₁ : depth + 1 ≠ 0 → ∀ t j i, |(e₁ t j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : depth + 1 ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : depth + 1 ≠ 0 → ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : depth + 1 ≠ 0 →
      8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (hdec : depth + 1 ≠ 0 →
      2 * (2 * d) * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
        2 * (2 * d - 1) * (q % (2 * d)) < q)
    (ascending : Bool) (cts : Fin (arity (depth + 1)) → LWECiphertext n q)
    (ms : Fin (arity (depth + 1)) → ℕ) (hms : depth + 1 ≠ 0 → ∀ i, ms i < B)
    (hct : depth + 1 ≠ 0 → ∀ i, ∃ e : ℤ, (cts i).phase (binarySecret q s_in) =
      ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ B_in) :
    (fun i => tfheBitonicDecode d q n S s_in
      (tfheBitonicSort b_g b_ks S B r bk ksk (depth + 1) ascending cts i)) =
      sort id (depth + 1) ascending ms :=
  have hne := Nat.succ_ne_zero depth
  funext (tfheBitonicSort_decrypt_eq_sort b_g b_ks B_rgsw B_lweks S B r B_in (depth + 1)
    (fun h => absurd h hne) (fun h => absurd h hne) hq_g hq_ks hS hd s_in S_rlwe bk e₀ e₁
    hbk he₀ he₁ ksk e_ksk hksk he_ksk hmargin (by simpa only [hne, ↓reduceIte] using hdec hne)
    ascending cts ms (hms hne) (hct hne))

/-- Ascending `tfheBitonicSort` decrypts to a nondecreasing tuple. All premises are gated on
`depth ≠ 0` because `Fin (arity 0)` is a subsingleton. -/
theorem tfheBitonicSort_decrypt_monotone {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    (b_g b_ks B_rgsw B_lweks S B r B_in depth : ℕ)
    (hq_g : depth ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : depth ≠ 0 → 2 * r < S) (hd : depth ≠ 0 → 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : depth ≠ 0 → IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : depth ≠ 0 → ∀ t j i, |(e₀ t j).coeffs i| ≤ B_rgsw)
    (he₁ : depth ≠ 0 → ∀ t j i, |(e₁ t j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : depth ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : depth ≠ 0 → ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : depth ≠ 0 →
      8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (hdec : depth ≠ 0 →
      2 * (2 * d) * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
        2 * (2 * d - 1) * (q % (2 * d)) < q)
    (cts : Fin (arity depth) → LWECiphertext n q) (ms : Fin (arity depth) → ℕ)
    (hms : depth ≠ 0 → ∀ i, ms i < B)
    (hct : depth ≠ 0 → ∀ i, ∃ e : ℤ, (cts i).phase (binarySecret q s_in) =
      ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ B_in) :
    Monotone (fun i =>
      tfheBitonicDecode d q n S s_in (tfheBitonicSort b_g b_ks S B r bk ksk depth true cts i)) :=
  match depth with
  | 0 => fun i j _ => by simp [Subsingleton.elim (α := Fin 1) i j]
  | depth + 1 =>
    decrypt_eq_sort_succ b_g b_ks B_rgsw B_lweks S B r B_in depth hq_g hq_ks hS hd s_in S_rlwe bk
      e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk hmargin hdec true cts ms hms hct ▸
      monotone_sort id (depth + 1) ms

/-- Descending `tfheBitonicSort` decrypts to a nonincreasing tuple. All premises are gated on
`depth ≠ 0` because `Fin (arity 0)` is a subsingleton. -/
theorem tfheBitonicSort_decrypt_antitone {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    (b_g b_ks B_rgsw B_lweks S B r B_in depth : ℕ)
    (hq_g : depth ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : depth ≠ 0 → 2 * r < S) (hd : depth ≠ 0 → 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : depth ≠ 0 → IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : depth ≠ 0 → ∀ t j i, |(e₀ t j).coeffs i| ≤ B_rgsw)
    (he₁ : depth ≠ 0 → ∀ t j i, |(e₁ t j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : depth ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : depth ≠ 0 → ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : depth ≠ 0 →
      8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (hdec : depth ≠ 0 →
      2 * (2 * d) * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
        2 * (2 * d - 1) * (q % (2 * d)) < q)
    (cts : Fin (arity depth) → LWECiphertext n q) (ms : Fin (arity depth) → ℕ)
    (hms : depth ≠ 0 → ∀ i, ms i < B)
    (hct : depth ≠ 0 → ∀ i, ∃ e : ℤ, (cts i).phase (binarySecret q s_in) =
      ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ B_in) :
    Antitone (fun i =>
      tfheBitonicDecode d q n S s_in
        (tfheBitonicSort b_g b_ks S B r bk ksk depth false cts i)) :=
  match depth with
  | 0 => fun i j _ => by simp [Subsingleton.elim (α := Fin 1) i j]
  | depth + 1 =>
    decrypt_eq_sort_succ b_g b_ks B_rgsw B_lweks S B r B_in depth hq_g hq_ks hS hd s_in S_rlwe bk
      e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk hmargin hdec false cts ms hms hct ▸
      antitone_sort id (depth + 1) ms

/-- The decrypted output of `tfheBitonicSort` is a permutation of the input messages `ms`. -/
theorem tfheBitonicSort_decrypt_perm {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    (b_g b_ks B_rgsw B_lweks S B r B_in depth : ℕ)
    (hS_pos : depth = 0 → 1 < B → 0 < S) (hfit : depth = 0 → S * (B - 1) < 2 * d)
    (hq_g : depth ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : depth ≠ 0 → 2 * r < S) (hd : depth ≠ 0 → 2 * S * (B - 1) + 2 * r < d)
    (s_in : Fin n → Bool) (S_rlwe : Negacyclic (ZMod q) d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : depth ≠ 0 → IsBootstrappingKey b_g S_rlwe s_in bk e₀ e₁)
    (he₀ : depth ≠ 0 → ∀ t j i, |(e₀ t j).coeffs i| ≤ B_rgsw)
    (he₁ : depth ≠ 0 → ∀ t j i, |(e₁ t j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : depth ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ksk e_ksk)
    (he_ksk : depth ≠ 0 → ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hmargin : depth ≠ 0 →
      8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) *
        (if depth = 0 then B_in else pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    (ascending : Bool) (cts : Fin (arity depth) → LWECiphertext n q) (ms : Fin (arity depth) → ℕ)
    (hms : ∀ i, ms i < B)
    (hct : ∀ i, ∃ e : ℤ, (cts i).phase (binarySecret q s_in) =
      ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ B_in) :
    (List.ofFn (fun i => tfheBitonicDecode d q n S s_in
        (tfheBitonicSort b_g b_ks S B r bk ksk depth ascending cts i))).Perm
      (List.ofFn ms) := by
  have heq : (fun i => tfheBitonicDecode d q n S s_in
      (tfheBitonicSort b_g b_ks S B r bk ksk depth ascending cts i)) =
      sort id depth ascending ms :=
    funext (tfheBitonicSort_decrypt_eq_sort b_g b_ks B_rgsw B_lweks S B r B_in depth hS_pos hfit
      hq_g hq_ks hS hd s_in S_rlwe bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk hmargin hdec
      ascending cts ms hms hct)
  rw [heq]
  exact sort_perm id depth ascending ms

/-! ### 5. Non-Vacuity Witnesses -/

private def witSIn : Fin 2 → Bool := ![true, false]

private def witSRlwe : Negacyclic (ZMod (2 ^ 24 - 1)) 32 :=
  Negacyclic.ofCoeffs fun i => if i.val % 2 = 0 then 1 else 0

private def witErr (sign : ℤ) : Negacyclic ℤ 32 :=
  Negacyclic.ofCoeffs fun i => if i.val % 2 = 0 then sign else -sign

private def witBK : Fin 2 → RGSWCiphertext 32 (2 ^ 24 - 1) 6 := fun k =>
  rgswEncrypt 4 witSRlwe (if witSIn k then 1 else 0)
    (fun j => Negacyclic.ofCoeffs fun i => ((k.val + j.val + i.val + 1 : ℕ) : ZMod (2 ^ 24 - 1)))
    (fun j => Negacyclic.ofCoeffs fun i => ((2 * j.val + i.val + 3 : ℕ) : ZMod (2 ^ 24 - 1)))
    (fun _ => witErr 1) (fun _ => witErr (-1))

private def witKSK : LWEKeySwitchKey 32 2 (2 ^ 24 - 1) 6 where
  entries j t :=
    let a : Fin 2 → ZMod (2 ^ 24 - 1) := ![((j.val + 1 : ℕ) : _), ((t.val + 2 : ℕ) : _)]
    let e : ℤ := if (j.val + t.val) % 2 = 0 then 1 else -1
    ⟨a, a ⬝ᵥ binarySecret (2 ^ 24 - 1) witSIn + (2 ^ (t.val * 4) : _) * witSRlwe.coeffs j +
      (e : _)⟩

private def witEnc (a : Fin 2 → ZMod (2 ^ 24 - 1)) (m : ℕ) (e : ℤ) :
    LWECiphertext 2 (2 ^ 24 - 1) :=
  ⟨a, a ⬝ᵥ binarySecret (2 ^ 24 - 1) witSIn +
    ((((5 * m : ℕ) : ℤ) * ((2 ^ 24 - 1) / (2 * 32) : ℕ) + e : ℤ) : ZMod (2 ^ 24 - 1))⟩

private theorem phase_witEnc (a : Fin 2 → ZMod (2 ^ 24 - 1)) (m : ℕ) (e : ℤ) :
    (witEnc a m e).phase (binarySecret (2 ^ 24 - 1) witSIn) =
      ((((5 * m : ℕ) : ℤ) * ((2 ^ 24 - 1) / (2 * 32) : ℕ) + e : ℤ) : ZMod (2 ^ 24 - 1)) := by
  simp only [witEnc, LWECiphertext.phase, add_sub_cancel_left]

private theorem wit_weight : BitString.weight witSIn = 1 := by
  decide

private theorem wit_hbk : IsBootstrappingKey 4 witSRlwe witSIn witBK
    (fun _ _ => witErr 1) (fun _ _ => witErr (-1)) :=
  fun _ => isRGSW_rgswEncrypt 4 witSRlwe _ _ _ _ _

private theorem wit_hksk : IsLWEKeySwitchKey 4 (binarySecret (2 ^ 24 - 1) witSIn) witSRlwe.coeffs
    witKSK (fun j t => if (j.val + t.val) % 2 = 0 then 1 else -1) := fun j t => by
  simp only [witKSK, LWECiphertext.phase]
  ring

private theorem wit_margin :
    8 * 32 * max 3 (pbsNoiseBound 2 32 4 6 1 4 6 1) +
      2 * (5 * (3 - 1)) * ((2 ^ 24 - 1) % (2 * 32)) +
      (2 ^ 24 - 1) * (1 + BitString.weight witSIn) ≤ 2 * (2 ^ 24 - 1) * 2 := by
  rw [wit_weight]
  dsimp only [pbsNoiseBound]
  norm_num

private theorem wit_he (sign : ℤ) (hs : |sign| ≤ (1 : ℕ)) (t : Fin 2) (j : Fin 6) (i : Fin 32) :
    |((fun _ _ => witErr sign) t j).coeffs i| ≤ (1 : ℕ) := by
  dsimp only [witErr, Negacyclic.coeffs_ofCoeffs]
  split_ifs
  · exact hs
  · simpa only [abs_neg] using hs

private theorem wit_heksk (j : Fin 32) (t : Fin 6) :
    |if (j.val + t.val) % 2 = 0 then (1 : ℤ) else -1| ≤ (1 : ℕ) := by
  split_ifs <;> norm_num

private theorem wit_dec :
    2 * (2 * 32) * pbsNoiseBound 2 32 4 6 1 4 6 1 +
      2 * (2 * 32 - 1) * ((2 ^ 24 - 1) % (2 * 32)) < 2 ^ 24 - 1 := by
  dsimp only [pbsNoiseBound]
  norm_num

-- Witness 1: `depth = 2` (`4` elements `![2, 0, 2, 1]`), ascending, with non-divisible modulus
-- `q = 2 ^ 24 - 1` (`q % 64 = 63`), mixed secret `![true, false]`, non-constant RLWE secret,
-- distinct nonzero masks, distinct nonzero input errors `1, -2, 3, -1`, and nonzero BK/KSK noise.
private example :
    let q := 2 ^ 24 - 1
    let ms : Fin (arity 2) → ℕ := ![2, 0, 2, 1]
    let cts : Fin (arity 2) → LWECiphertext 2 q :=
      ![witEnc ![3, 5] 2 1, witEnc ![7, 11] 0 (-2), witEnc ![13, 17] 2 3, witEnc ![19, 23] 1 (-1)]
    let out := fun i => tfheBitonicDecode 32 q 2 5 witSIn
      (tfheBitonicSort 4 4 5 3 2 witBK witKSK 2 true cts i)
    out = ![0, 1, 2, 2] ∧ Monotone out ∧ (List.ofFn out).Perm (List.ofFn ms) := by
  intro q ms cts out
  have hms : ∀ i, ms i < 3 := fun i => by fin_cases i <;> decide
  have hct : ∀ i, ∃ e : ℤ, (cts i).phase (binarySecret q witSIn) =
      ((((5 * ms i : ℕ) : ℤ) * (q / (2 * 32) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ (3 : ℕ) :=
    fun i => by
      fin_cases i
      · exact ⟨1, phase_witEnc _ 2 1, by norm_num⟩
      · exact ⟨-2, phase_witEnc _ 0 (-2), by norm_num⟩
      · exact ⟨3, phase_witEnc _ 2 3, by norm_num⟩
      · exact ⟨-1, phase_witEnc _ 1 (-1), by norm_num⟩
  have heq : ∀ i, out i = sort id 2 true ms i :=
    tfheBitonicSort_decrypt_eq_sort 4 4 1 1 5 3 2 3 2 (fun h _ => absurd h (by decide))
      (by omega) (by norm_num)
      (by norm_num) (by omega) (by omega) witSIn witSRlwe witBK _ _ (fun _ => wit_hbk)
      (fun _ => wit_he 1 (by norm_num)) (fun _ => wit_he (-1) (by norm_num))
      witKSK _ (fun _ => wit_hksk) (fun _ => wit_heksk) (fun _ => wit_margin)
      wit_dec true cts ms hms hct
  have hsort : sort id 2 true ms = ![0, 1, 2, 2] := funext fun i => by fin_cases i <;> decide
  refine ⟨funext fun i => (heq i).trans (congrFun hsort i), ?_, ?_⟩
  · exact tfheBitonicSort_decrypt_monotone 4 4 1 1 5 3 2 3 2 (by norm_num) (by norm_num)
      (by omega) (by omega) witSIn witSRlwe witBK _ _ (fun _ => wit_hbk)
      (fun _ => wit_he 1 (by norm_num)) (fun _ => wit_he (-1) (by norm_num))
      witKSK _ (fun _ => wit_hksk) (fun _ => wit_heksk) (fun _ => wit_margin)
      (fun _ => wit_dec) cts ms (fun _ => hms) (fun _ => hct)
  · exact tfheBitonicSort_decrypt_perm 4 4 1 1 5 3 2 3 2 (by omega) (by omega) (by norm_num)
      (by norm_num) (by omega) (by omega) witSIn witSRlwe witBK _ _ (fun _ => wit_hbk)
      (fun _ => wit_he 1 (by norm_num)) (fun _ => wit_he (-1) (by norm_num))
      witKSK _ (fun _ => wit_hksk) (fun _ => wit_heksk) (fun _ => wit_margin)
      wit_dec true cts ms hms hct

-- Witness 2: `depth = 1` (`2` elements `![0, 2]`), descending (`ascending = false`), with
-- distinct nonzero masks, distinct nonzero input errors `2, -3`, and nonzero BK/KSK noise.
private example :
    let q := 2 ^ 24 - 1
    let cts : Fin (arity 1) → LWECiphertext 2 q := ![witEnc ![5, 7] 0 2, witEnc ![11, 13] 2 (-3)]
    let out := fun i => tfheBitonicDecode 32 q 2 5 witSIn
      (tfheBitonicSort 4 4 5 3 2 witBK witKSK 1 false cts i)
    out = ![2, 0] ∧ Antitone out := by
  intro q cts out
  let ms : Fin (arity 1) → ℕ := ![0, 2]
  have hms : ∀ i, ms i < 3 := fun i => by fin_cases i <;> decide
  have hct : ∀ i, ∃ e : ℤ, (cts i).phase (binarySecret q witSIn) =
      ((((5 * ms i : ℕ) : ℤ) * (q / (2 * 32) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ (3 : ℕ) :=
    fun i => by
      fin_cases i
      · exact ⟨2, phase_witEnc _ 0 2, by norm_num⟩
      · exact ⟨-3, phase_witEnc _ 2 (-3), by norm_num⟩
  have heq : ∀ i, out i = sort id 1 false ms i :=
    tfheBitonicSort_decrypt_eq_sort 4 4 1 1 5 3 2 3 1 (by omega) (by omega) (by norm_num)
      (by norm_num) (by omega) (by omega) witSIn witSRlwe witBK _ _ (fun _ => wit_hbk)
      (fun _ => wit_he 1 (by norm_num)) (fun _ => wit_he (-1) (by norm_num))
      witKSK _ (fun _ => wit_hksk) (fun _ => wit_heksk) (fun _ => wit_margin)
      wit_dec false cts ms hms hct
  have hsort : sort id 1 false ms = ![2, 0] := funext fun i => by fin_cases i <;> decide
  exact ⟨funext fun i => (heq i).trans (congrFun hsort i),
    tfheBitonicSort_decrypt_antitone 4 4 1 1 5 3 2 3 1 (by norm_num) (by norm_num) (by omega)
      (by omega) witSIn witSRlwe witBK _ _ (fun _ => wit_hbk)
      (fun _ => wit_he 1 (by norm_num)) (fun _ => wit_he (-1) (by norm_num))
      witKSK _ (fun _ => wit_hksk) (fun _ => wit_heksk) (fun _ => wit_margin)
      (fun _ => wit_dec) cts ms (fun _ => hms) (fun _ => hct)⟩

-- Witness 3: `depth = 0` boundary with universally quantified arbitrary `bk`, `ksk` and zero
-- gadget lengths (`ℓ = ℓ_ks = 0`, no modulus coverage needed), including `(B = 1, S = 0)`.
private example
    (bk : Fin 2 → RGSWCiphertext 32 (2 ^ 24 - 1) 0)
    (ksk : LWEKeySwitchKey 32 2 (2 ^ 24 - 1) 0) :
    let q := 2 ^ 24 - 1
    let cts : Fin (arity 0) → LWECiphertext 2 q := ![witEnc ![3, 5] 2 1]
    let cts0 : Fin (arity 0) → LWECiphertext 2 q := ![witEnc ![3, 5] 0 1]
    tfheBitonicDecode 32 q 2 5 witSIn
      (tfheBitonicSort 0 0 5 3 0 bk ksk 0 true cts ⟨0, by decide⟩) = 2 ∧
    tfheBitonicDecode 32 q 2 0 witSIn
      (tfheBitonicSort 0 0 0 1 0 bk ksk 0 true cts0 ⟨0, by decide⟩) = 0 := by
  intro q cts cts0
  refine ⟨?_, ?_⟩
  · exact tfheBitonicSort_decrypt_eq_sort 0 0 0 0 5 3 0 1 0 (fun _ _ => by omega)
      (fun _ => by omega) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) witSIn 0 bk (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      ksk (fun _ => Fin.elim0) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (by norm_num [q]) true cts ![2]
      (fun i => by
        fin_cases i
        decide)
      (fun i => by
        fin_cases i
        exact ⟨1, phase_witEnc _ 2 1, by norm_num⟩)
      ⟨0, by decide⟩
  · exact tfheBitonicSort_decrypt_eq_sort 0 0 0 0 0 1 0 1 0 (fun _ h => absurd h (by decide))
      (fun _ => by omega) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) witSIn 0 bk (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      ksk (fun _ => Fin.elim0) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (by norm_num [q]) true cts0 ![0]
      (fun i => by
        fin_cases i
        decide)
      (fun i => by
        fin_cases i
        exact ⟨1, phase_witEnc _ 0 1, by norm_num⟩)
      ⟨0, by decide⟩

end Cslib.Crypto.RLWE.TFHE
