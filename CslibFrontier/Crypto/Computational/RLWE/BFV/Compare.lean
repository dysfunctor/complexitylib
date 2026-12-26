/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import CslibFrontier.Tactic.LinarithCast
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Homomorphic Equality, Sign, Comparison, and Selection in BFV

Defines and verifies exact finite-field polynomial evaluation for equality, sign, strict
half-range less-than, and slotwise selection in scale-invariant BFV over `ZMod t` for an odd prime
`t`, lifted componentwise across all `2 ^ m` SIMD slots via `SlotBatching.batchEquiv` (background:
[Brakerski2012], [FanVercauteren2012], [SmartVercauteren2014]):

1. **Finite-field comparison polynomials** (`eqPoly`, `signPoly`, `signPolyCoeff`, `ltPoly`):
   over a prime `t`, `eqPoly t = 1 - X ^ (t - 1)` evaluates to the equality indicator via
   `ZMod.pow_card_sub_one_eq_one`. For odd `t`, `signPoly t` is purely odd (`coeff_signPoly_even`),
   has degree at most `t - 2` (`natDegree_signPoly_le`), has computable odd coefficients
   `signPolyCoeff t k` (`coeff_signPoly_odd`), vanishes at `0` (`eval_signPoly_zero`), and for odd
   prime `t` evaluates to `1` on `[1, (t - 1) / 2]` (`eval_signPoly_pos`) and `-1` on
   `[(t + 1) / 2, t - 1]` (`eval_signPoly_neg`). The polynomial
   `ltPoly t = 2⁻¹ * (signPoly t + X ^ (t - 1))` evaluates on `b - a` to `1` if `a.val < b.val`
   and `0` otherwise whenever `a.val, b.val ≤ (t - 1) / 2` (`eval_ltPoly_sub_eq_ite`).
2. **Homomorphic BFV operations and noise bounds** (`bfvPow`, `bfvEq`, `bfvSelect`, `bfvOddSum`,
   `bfvSign`, `bfvLt`): all six operations and their `ℕ`-valued worst-case `ℓ_∞` noise bounds
   (`bfvScalarMulNoise`, `bfvPowNoise`, `bfvEqNoise`, `bfvSelectNoise`, `bfvOddSumNoise`,
   `bfvSignNoise`, `bfvLtNoise`) are computable and `@[expose]`, reusing `BFV.mulNoise`,
   `BFV.mul_phaseRel_le`, and `RLWE.materializeCiphertext` (avoiding recursive `Fin d` closure
   stacking). `bfvPow` uses binary square-and-multiply and requires relinearization keys only when
   `2 ≤ n`; `bfvOddSum` skips zero coefficients; `bfvEq` requires relinearization keys only when
   `3 ≤ t`, and `bfvSign` only when `5 ≤ t`.
3. **Decryption correctness and SIMD slotwise lifting** (`bfvEq_decrypt_correct`,
   `bfvSelect_decrypt_correct`, `bfvSign_decrypt_correct`, `bfvLt_decrypt_correct`, and
   `batchEquiv_decrypt_bfv*`): exact polynomial decryption under the BFV guard
   `2 * (t * B + (q % t) * (t - 1)) < q`, and simultaneous componentwise evaluation across all
   `2 × (2 ^ m / 2)` CRT slots.

## Scope

All bounds are deterministic worst-case `ℓ_∞` coefficient noise bounds over the single-modulus
scale-invariant BFV scheme (`BFV.Basic` and `BFV`), using the unsigned base-`2 ^ b`
relinearization of `RLWE.Tensor` and `⌊tensorNoiseBound⌋₊` for integer multiplication noise. As
in `BFV.Leveled`, a phase-and-noise theorem whose multiplication bound reaches `q / 2` holds
trivially via `centerLiftPoly`; the decryption-correctness theorems enforce
`2 * (t * B + (q % t) * (t - 1)) < q` and therefore guarantee non-trivial noise below `q / 2`.
RNS variants, sub-Gaussian noise tails, baby-step/giant-step polynomial evaluation (e.g.
Paterson–Stockmeyer), and full-range comparison beyond `(t - 1) / 2` are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.eqPoly`, `Cslib.Crypto.RLWE.BFV.signPoly`,
  `Cslib.Crypto.RLWE.BFV.signPolyCoeff`, `Cslib.Crypto.RLWE.BFV.ltPoly`: exact equality, odd sign,
  computable odd sign coefficients, and half-range less-than polynomials over `ZMod t`.
* `Cslib.Crypto.RLWE.BFV.bfvPow`, `Cslib.Crypto.RLWE.BFV.bfvEq`,
  `Cslib.Crypto.RLWE.BFV.bfvSelect`, `Cslib.Crypto.RLWE.BFV.bfvOddSum`,
  `Cslib.Crypto.RLWE.BFV.bfvSign`, `Cslib.Crypto.RLWE.BFV.bfvLt`: computable homomorphic BFV
  exponentiation, equality, selection, odd-polynomial summation, sign, and less-than.
* `Cslib.Crypto.RLWE.BFV.bfvScalarMulNoise`, `Cslib.Crypto.RLWE.BFV.bfvPowNoise`,
  `Cslib.Crypto.RLWE.BFV.bfvEqNoise`, `Cslib.Crypto.RLWE.BFV.bfvSelectNoise`,
  `Cslib.Crypto.RLWE.BFV.bfvOddSumNoise`, `Cslib.Crypto.RLWE.BFV.bfvSignNoise`,
  `Cslib.Crypto.RLWE.BFV.bfvLtNoise`: `ℕ`-valued worst-case `ℓ_∞` noise bounds for the operations
  above (reusing `Cslib.Crypto.RLWE.BFV.mulNoise` for multiplication).

## Main results

* `Cslib.Crypto.RLWE.BFV.eval_eqPoly_sub`, `Cslib.Crypto.RLWE.BFV.eval_signPoly_zero`,
  `Cslib.Crypto.RLWE.BFV.eval_signPoly_pos`, `Cslib.Crypto.RLWE.BFV.eval_signPoly_neg`,
  `Cslib.Crypto.RLWE.BFV.coeff_signPoly_even`, `Cslib.Crypto.RLWE.BFV.coeff_signPoly_odd`,
  `Cslib.Crypto.RLWE.BFV.natDegree_signPoly_le`, `Cslib.Crypto.RLWE.BFV.eval_ltPoly_sub_eq_ite`:
  exact evaluation, parity, coefficient, and degree properties of the comparison polynomials.
* `Cslib.Crypto.RLWE.BFV.phase_nsmul_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvPow_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvEq_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvSelect_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvOddSum_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvSign_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvLt_phase_and_noise_le`: phase invariants and noise bounds.
* `Cslib.Crypto.RLWE.BFV.bfvEq_decrypt_correct`,
  `Cslib.Crypto.RLWE.BFV.bfvSelect_decrypt_correct`,
  `Cslib.Crypto.RLWE.BFV.bfvSign_decrypt_correct`,
  `Cslib.Crypto.RLWE.BFV.bfvLt_decrypt_correct`: exact ring-level decryption correctness.
* `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_bfvEq`,
  `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_bfvSelect`,
  `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_bfvSign`,
  `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_bfvLt`: exact SIMD slotwise decryption correctness.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology – CRYPTO 2012, LNCS 7417, pp. 868–886, Springer,
  2012 (background on scale-invariant encryption at a single modulus).
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012 (background on
  the ring-LWE BFV scheme, relinearization, and multiplicative noise growth).
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014 (background on CRT slot batching and
  componentwise homomorphic polynomial evaluation).
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open Polynomial

/-! ### Exact Finite-Field Comparison Polynomials -/

/-- Equality indicator polynomial `1 - X ^ (t - 1)` over `ZMod t`. -/
@[expose] noncomputable def eqPoly (t : ℕ) : Polynomial (ZMod t) :=
  1 - X ^ (t - 1)

/-- Odd sign polynomial
`∑ c ∈ Icc 1 ((t - 1) / 2), ((X + C c) ^ (t - 1) - (X - C c) ^ (t - 1))` over `ZMod t`. -/
@[expose] noncomputable def signPoly (t : ℕ) : Polynomial (ZMod t) :=
  ∑ c ∈ Finset.Icc 1 ((t - 1) / 2),
    ((X + C (c : ZMod t)) ^ (t - 1) - (X - C (c : ZMod t)) ^ (t - 1))

/-- Explicit computable odd-degree coefficient `(signPoly t).coeff (2 * k + 1)` over `ZMod t`. -/
@[expose] def signPolyCoeff (t k : ℕ) : ZMod t :=
  ∑ c ∈ Finset.Icc 1 ((t - 1) / 2),
    2 * (c : ZMod t) ^ (t - 2 - 2 * k) * ((t - 1).choose (2 * k + 1) : ZMod t)

/-- Half-range strict less-than polynomial `2⁻¹ * (signPoly t + X ^ (t - 1))` over `ZMod t`. -/
@[expose] noncomputable def ltPoly (t : ℕ) : Polynomial (ZMod t) :=
  C ((2 : ZMod t)⁻¹) * (signPoly t + X ^ (t - 1))

private theorem pow_sub_one_eq_ite {t : ℕ} [Fact t.Prime] (x : ZMod t) :
    x ^ (t - 1) = if x = 0 then 0 else 1 := by
  have ht : t - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : t.Prime).one_lt
  by_cases hx : x = 0
  · subst hx
    simp [ht]
  · simp [hx, ZMod.pow_card_sub_one_eq_one hx]

private theorem even_sub_one_of_odd {t : ℕ} (ht : Odd t) : Even (t - 1) := by
  obtain ⟨k, rfl⟩ := ht
  exact ⟨k, by omega⟩

/-- Over a prime field `ZMod t`, `(eqPoly t).eval (a - b)` equals `1` if `a = b` and `0`
otherwise. -/
theorem eval_eqPoly_sub {t : ℕ} [Fact t.Prime] (a b : ZMod t) :
    (eqPoly t).eval (a - b) = if a = b then 1 else 0 := by
  simp only [eqPoly, eval_sub, eval_one, eval_pow, eval_X, pow_sub_one_eq_ite, sub_eq_zero]
  split_ifs <;> norm_num

private theorem eval_signPoly {t : ℕ} (x : ZMod t) :
    (signPoly t).eval x =
      ∑ c ∈ Finset.Icc 1 ((t - 1) / 2),
        ((x + (c : ZMod t)) ^ (t - 1) - (x - (c : ZMod t)) ^ (t - 1)) := by
  change evalRingHom x (signPoly t) = _
  simp only [signPoly, map_sum, map_sub, map_pow, map_add, coe_evalRingHom, eval_X, eval_C]

private theorem eval_signPoly_neg_arg {t : ℕ} (ht : Odd t) (x : ZMod t) :
    (signPoly t).eval (-x) = -(signPoly t).eval x := by
  have hev := even_sub_one_of_odd ht
  simp only [eval_signPoly, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : (-x + (c : ZMod t)) ^ (t - 1) = (x - (c : ZMod t)) ^ (t - 1) := by
    rw [show -x + (c : ZMod t) = -(x - (c : ZMod t)) by ring, hev.neg_pow]
  have h2 : (-x - (c : ZMod t)) ^ (t - 1) = (x + (c : ZMod t)) ^ (t - 1) := by
    rw [show -x - (c : ZMod t) = -(x + (c : ZMod t)) by ring, hev.neg_pow]
  rw [h1, h2]
  ring

/-- For odd `t`, `signPoly t` vanishes at `0`. -/
theorem eval_signPoly_zero {t : ℕ} (ht : Odd t) : (signPoly t).eval 0 = 0 := by
  have hev := even_sub_one_of_odd ht
  simp only [eval_signPoly, zero_add, zero_sub]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [hev.neg_pow, sub_self]

/-- For a prime `t` and `1 ≤ x.val ≤ (t - 1) / 2`, `(signPoly t).eval x = 1`. -/
theorem eval_signPoly_pos {t : ℕ} [Fact t.Prime] {x : ZMod t}
    (hx1 : 1 ≤ x.val) (hxh : x.val ≤ (t - 1) / 2) : (signPoly t).eval x = 1 := by
  have ht2 : t ≠ 2 := by omega
  obtain ⟨r, hr⟩ := (Fact.out : t.Prime).odd_of_ne_two ht2
  have ht2h : 2 * ((t - 1) / 2) = t - 1 := by omega
  simp only [eval_signPoly, pow_sub_one_eq_ite]
  have hterm : ∀ c ∈ Finset.Icc 1 ((t - 1) / 2),
      ((if x + (c : ZMod t) = 0 then (0 : ZMod t) else 1) -
        if x - (c : ZMod t) = 0 then 0 else 1) =
      if c = x.val then 1 else 0 := fun c hc => by
    obtain ⟨hc1, hch⟩ := Finset.mem_Icc.mp hc
    have hadd : x + (c : ZMod t) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_add, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hsub : x - (c : ZMod t) = 0 ↔ c = x.val := by
      rw [sub_eq_zero]
      constructor
      · intro heq
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (by omega), eq_comm] at hv
      · rintro rfl
        simp
    simp only [hadd, ↓reduceIte, hsub]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_Icc, hx1, hxh]

/-- For an odd prime `t` and `(t + 1) / 2 ≤ x.val`, `(signPoly t).eval x = -1`. -/
theorem eval_signPoly_neg {t : ℕ} [Fact t.Prime] (ht2 : t ≠ 2) {x : ZMod t}
    (hxh : (t + 1) / 2 ≤ x.val) : (signPoly t).eval x = -1 := by
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  obtain ⟨r, hr⟩ := hodd
  have hxlt : x.val < t := ZMod.val_lt x
  have hne : x ≠ 0 := fun h => by
    subst h
    simp only [ZMod.val_zero] at hxh
    omega
  have hneg_val : (-x).val = t - x.val := by
    rw [ZMod.neg_val' x, Nat.mod_eq_of_lt (by omega)]
  have h1 := eval_signPoly_pos (x := -x) (by omega) (by omega)
  rw [eval_signPoly_neg_arg ⟨r, hr⟩] at h1
  exact neg_eq_iff_eq_neg.mp h1

private theorem X_sub_C_eq_add_neg {R : Type*} [Ring R] (a : R) : X - C a = X + C (-a) := by
  rw [map_neg, sub_eq_add_neg]

/-- For odd `t`, every even-degree coefficient of `signPoly t` is `0`. -/
theorem coeff_signPoly_even {t : ℕ} (ht : Odd t) (k : ℕ) :
    (signPoly t).coeff (2 * k) = 0 := by
  have hev := even_sub_one_of_odd ht
  simp only [signPoly, finsetSum_coeff, coeff_sub]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [X_sub_C_eq_add_neg, coeff_X_add_C_pow, coeff_X_add_C_pow]
  rcases le_or_gt (2 * k) (t - 1) with hle | hgt
  · have hev' : Even (t - 1 - 2 * k) := by
      obtain ⟨j, hj⟩ := hev
      exact ⟨j - k, by omega⟩
    rw [hev'.neg_pow, sub_self]
  · simp [Nat.choose_eq_zero_of_lt hgt]

/-- For odd `t` and any `k : ℕ`, `(signPoly t).coeff (2 * k + 1) = signPolyCoeff t k`. -/
theorem coeff_signPoly_odd {t : ℕ} (ht : Odd t) (k : ℕ) :
    (signPoly t).coeff (2 * k + 1) = signPolyCoeff t k := by
  have hev := even_sub_one_of_odd ht
  simp only [signPoly, signPolyCoeff, finsetSum_coeff, coeff_sub]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [X_sub_C_eq_add_neg, coeff_X_add_C_pow, coeff_X_add_C_pow]
  rcases lt_or_ge k ((t - 1) / 2) with hk | hk
  · have hodd' : Odd (t - 1 - (2 * k + 1)) := by
      obtain ⟨j, hj⟩ := hev
      exact ⟨j - k - 1, by omega⟩
    rw [hodd'.neg_pow, show t - 1 - (2 * k + 1) = t - 2 - 2 * k by omega]
    ring
  · have hgt : t - 1 < 2 * k + 1 := by
      obtain ⟨j, hj⟩ := hev
      omega
    simp [Nat.choose_eq_zero_of_lt hgt]

/-- `signPoly t` has degree at most `t - 2`. -/
theorem natDegree_signPoly_le (t : ℕ) : (signPoly t).natDegree ≤ t - 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
  obtain ⟨hc1, hch⟩ := Finset.mem_Icc.mp hc
  have ht3 : 3 ≤ t := by omega
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [coeff_sub, X_sub_C_eq_add_neg, coeff_X_add_C_pow, coeff_X_add_C_pow]
  rcases eq_or_lt_of_le (show t - 1 ≤ m by omega) with rfl | hgt
  · simp
  · simp [Nat.choose_eq_zero_of_lt hgt]

/-- For a prime `t` and half-range inputs `a.val, b.val ≤ (t - 1) / 2`,
`(ltPoly t).eval (b - a)` equals `1` if `a.val < b.val` and `0` otherwise. -/
theorem eval_ltPoly_sub_eq_ite {t : ℕ} [Fact t.Prime] {a b : ZMod t}
    (ha : a.val ≤ (t - 1) / 2) (hb : b.val ≤ (t - 1) / 2) :
    (ltPoly t).eval (b - a) = if a.val < b.val then 1 else 0 := by
  by_cases ht2 : t = 2
  · subst ht2
    have ha0 : a.val = 0 := by omega
    have hb0 : b.val = 0 := by omega
    have hab : b - a = 0 := sub_eq_zero.mpr (ZMod.val_injective 2 (by omega))
    simp [ltPoly, signPoly, hab, ha0, hb0]
  have hp : t.Prime := Fact.out
  have hodd : Odd t := hp.odd_of_ne_two ht2
  have h2ne : (2 : ZMod t) ≠ 0 := by
    intro h0
    have hdvd : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using h0)
    exact ht2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hinv : (2 : ZMod t)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
  simp only [ltPoly, eval_mul, eval_C, eval_add, eval_pow, eval_X, pow_sub_one_eq_ite]
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · have hne : b - a ≠ 0 := fun h => by
      have := congrArg ZMod.val (sub_eq_zero.mp h)
      omega
    have hval : (b - a).val = b.val - a.val := ZMod.val_sub (le_of_lt hlt)
    rw [ite_eq_left hlt, ite_eq_right hne, eval_signPoly_pos (by omega) (by omega),
      one_add_one_eq_two, hinv]
  · have hab : b - a = 0 := sub_eq_zero.mpr (ZMod.val_injective t heq.symm)
    rw [heq, ite_eq_right (lt_irrefl _), hab, ite_eq_left rfl, eval_signPoly_zero hodd]
    simp
  · have hne : b - a ≠ 0 := fun h => by
      have := congrArg ZMod.val (sub_eq_zero.mp h)
      omega
    have hval : (b - a).val = t - (a.val - b.val) := by
      have h1 : (-(b - a)).val = a.val - b.val := by
        rw [neg_sub]
        exact ZMod.val_sub (le_of_lt hgt)
      have h2 := ZMod.neg_val' (-(b - a))
      rw [neg_neg, h1, Nat.mod_eq_of_lt (by omega)] at h2
      exact h2
    rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_right hne, eval_signPoly_neg ht2 (by omega),
      neg_add_cancel, mul_zero]

private theorem aeval_signPoly_eq_sum {t d : ℕ} (ht : Odd t) (x : Negacyclic (ZMod t) d) :
    aeval x (signPoly t) =
      ∑ k ∈ Finset.range ((t - 1) / 2), signPolyCoeff t k • x ^ (2 * k + 1) := by
  have h1 : signPoly t =
      ∑ k ∈ Finset.range ((t - 1) / 2), C (signPolyCoeff t k) * X ^ (2 * k + 1) := by
    ext n
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [coeff_signPoly_even ht k]
      exact (Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)).symm
    · rcases lt_or_ge k ((t - 1) / 2) with hk | hk
      · rw [coeff_signPoly_odd ht k]
        have hcond : ∀ j ∈ Finset.range ((t - 1) / 2),
            (if 2 * k + 1 = 2 * j + 1 then signPolyCoeff t j else 0) =
            if j = k then signPolyCoeff t j else 0 := fun j _ => by
          split_ifs with h1 h2 h2 <;> first | rfl | omega
        rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq' _ k]
        simp [Finset.mem_range, hk]
      · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_signPoly_le t).trans_lt (by omega))]
        exact (Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_range] at hj
          exact ite_eq_right (by omega)).symm
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

/-! ### Homomorphic Noise Combinators and Operations -/

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for multiplying a BFV ciphertext by a scalar `c : ℕ`. -/
@[expose] def bfvScalarMulNoise (t q c B : ℕ) : ℕ :=
  c * B + (c - 1) * (q % t)

/-- Binary square-and-multiply in BFV: computes the `n`-th power of `ct` using `BFV.mul`,
materializing intermediate products so recursive calls do not stack `Fin d` closures. -/
@[expose] def bfvPow (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => trivialCt t (plainLift (1 : Negacyclic (ZMod t) d))
  | 1 => ct
  | n + 2 =>
    let half := bfvPow t b ℓ rlk ct ((n + 2) / 2)
    let sq := materializeCiphertext (BFV.mul t b ℓ rlk half half)
    if (n + 2) % 2 = 0 then sq else materializeCiphertext (BFV.mul t b ℓ rlk sq ct)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` tracked along `bfvPow`. -/
@[expose] def bfvPowNoise (d t q b ℓ B_ksk B_s B : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => B
  | n + 2 =>
    let hB := bfvPowNoise d t q b ℓ B_ksk B_s B ((n + 2) / 2)
    let sB := mulNoise d t q b ℓ B_ksk B_s hB hB
    if (n + 2) % 2 = 0 then sB else mulNoise d t q b ℓ B_ksk B_s sB B

/-- Homomorphic equality `1 - (ct_a - ct_b) ^ (t - 1)` in BFV, materializing the difference and
output ciphertexts. -/
@[expose] def bfvEq (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) : Ciphertext d q :=
  let diff := materializeCiphertext (ct_a - ct_b)
  materializeCiphertext
    (trivialCt t (plainLift (1 : Negacyclic (ZMod t) d)) - bfvPow t b ℓ rlk diff (t - 1))

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `bfvEq`. -/
@[expose] def bfvEqNoise (d t q b ℓ B_ksk B_s B_a B_b : ℕ) : ℕ :=
  bfvPowNoise d t q b ℓ B_ksk B_s (B_a + B_b + q % t) (t - 1) + q % t

/-- Homomorphic selection `ct_y + ct_c * (ct_x - ct_y)` in BFV, materializing the difference and
output ciphertexts. -/
@[expose] def bfvSelect (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct_c ct_x ct_y : Ciphertext d q) : Ciphertext d q :=
  let diff := materializeCiphertext (ct_x - ct_y)
  materializeCiphertext (ct_y + BFV.mul t b ℓ rlk ct_c diff)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `bfvSelect`. -/
@[expose] def bfvSelectNoise (d t q b ℓ B_ksk B_s B_c B_x B_y : ℕ) : ℕ :=
  B_y + mulNoise d t q b ℓ B_ksk B_s B_c (B_x + B_y + q % t) + q % t

/-- Evaluate an odd polynomial `∑ k ∈ range n, c k * X ^ (2 * k + 1)` homomorphically in BFV,
skipping zero coefficients and materializing each accumulated partial sum. -/
@[expose] def bfvOddSum (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (c : ℕ → ZMod t) (ct : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => 0
  | n + 1 =>
    let acc := bfvOddSum t b ℓ rlk c ct n
    if c n = 0 then acc
    else materializeCiphertext (acc + ((c n).val : ZMod q) • bfvPow t b ℓ rlk ct (2 * n + 1))

/-- Worst-case `ℓ_∞` noise bound in `ℕ` tracked along `bfvOddSum` (skipping zero coefficients). -/
@[expose] def bfvOddSumNoise (d t q b ℓ B_ksk B_s B : ℕ) (c : ℕ → ZMod t) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let acc := bfvOddSumNoise d t q b ℓ B_ksk B_s B c n
    if c n = 0 then acc
    else
      acc + bfvScalarMulNoise t q (c n).val (bfvPowNoise d t q b ℓ B_ksk B_s B (2 * n + 1)) + q % t

/-- Homomorphic evaluation of `signPoly t` in BFV, summing only odd powers. -/
@[expose] def bfvSign (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : Ciphertext d q :=
  bfvOddSum t b ℓ rlk (signPolyCoeff t) ct ((t - 1) / 2)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `bfvSign`. -/
@[expose] def bfvSignNoise (d t q b ℓ B_ksk B_s B : ℕ) : ℕ :=
  bfvOddSumNoise d t q b ℓ B_ksk B_s B (signPolyCoeff t) ((t - 1) / 2)

/-- Homomorphic evaluation of `ltPoly t` on `ct_b - ct_a` in BFV, materializing intermediate
difference, sum, and output ciphertexts. -/
@[expose] def bfvLt (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) : Ciphertext d q :=
  let diff := materializeCiphertext (ct_b - ct_a)
  let sum := materializeCiphertext (bfvSign t b ℓ rlk diff + bfvPow t b ℓ rlk diff (t - 1))
  materializeCiphertext (((2 : ZMod t)⁻¹.val : ZMod q) • sum)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `bfvLt`. -/
@[expose] def bfvLtNoise (d t q b ℓ B_ksk B_s B_a B_b : ℕ) : ℕ :=
  let B_d := B_b + B_a + q % t
  bfvScalarMulNoise t q (2 : ZMod t)⁻¹.val
    (bfvSignNoise d t q b ℓ B_ksk B_s B_d + bfvPowNoise d t q b ℓ B_ksk B_s B_d (t - 1) + q % t)

/-! ### Phase and Noise Invariants -/

private theorem phase_sub_noise_le {d t q B₁ B₂ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : PhaseRel t s ct₁ (plainLift m₁) v₁) (hph₂ : PhaseRel t s ct₂ (plainLift m₂) v₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t s (ct₁ - ct₂) (plainLift (m₁ - m₂)) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ (B₁ + B₂ + q % t : ℕ) := by
  let w := addWrap (m₁ - m₂) m₂
  refine ⟨v₁ - v₂ + ((q % t : ℕ) : ℤ) • w, ?_, fun i => ?_⟩
  · have hw : plainLift m₁ = plainLift (m₁ - m₂) + plainLift m₂ - (t : ℤ) • w := by
      have h := plainLift_add_eq (m₁ - m₂) m₂
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    have hrearr : (delta q t : ℤ) • (plainLift m₁ - plainLift m₂) + (v₁ - v₂) =
        (delta q t : ℤ) • plainLift (m₁ - m₂) + (v₁ - v₂) - (delta q t : ℤ) • ((t : ℤ) • w) := by
      rw [hw]
      simp only [smul_sub, smul_add]
      abel
    rw [PhaseRel, phaseRel_sub hph₁ hph₂, hrearr, map_sub, castPoly_delta_mul_t]
    simp only [map_add, map_sub, sub_neg_eq_add]
    abel
  · simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
    have h1 := abs_add_le (v₁.coeffs i - v₂.coeffs i) (((q % t : ℕ) : ℤ) * w.coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at h1
    linarith [abs_sub (v₁.coeffs i) (v₂.coeffs i), hv₁ i, hv₂ i,
      mul_le_mul_of_nonneg_left (abs_addWrap_le_one (m₁ - m₂) m₂ i) (Int.natCast_nonneg (q % t))]

/-- Phase and noise bound for `ℕ`-scalar multiplication in BFV, validating `bfvScalarMulNoise`. -/
theorem phase_nsmul_noise_le {d t q c B : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t s ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∃ v' : Negacyclic ℤ d,
      PhaseRel t s ((c : ZMod q) • ct) (plainLift ((c : ZMod t) • m)) v' ∧
      ∀ i : Fin d, |v'.coeffs i| ≤ (bfvScalarMulNoise t q c B : ℕ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · refine ⟨0, ?_, fun i => by simp [bfvScalarMulNoise]⟩
    rw [PhaseRel, Nat.cast_zero, Ciphertext.phase_smul, zero_smul, Nat.cast_zero, zero_smul,
      plainLift_zero, smul_zero, add_zero, map_zero]
  · let w : Negacyclic ℤ d :=
      Negacyclic.ofCoeffs fun i => ((c * (m.coeffs i).val / t : ℕ) : ℤ)
    have hlift : (c : ℤ) • plainLift m = plainLift ((c : ZMod t) • m) + (t : ℤ) • w := by
      ext i
      have hval : (((c : ZMod t) • m).coeffs i).val = c * (m.coeffs i).val % t := by
        have hcast : ((c * (m.coeffs i).val : ℕ) : ZMod t) = ((c : ZMod t) • m).coeffs i := by
          simp
        rw [← hcast, ZMod.val_natCast]
      simp only [Negacyclic.coeffs_smul, Negacyclic.coeffs_add, coeffs_plainLift, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]
      change (c : ℤ) * ((m.coeffs i).val : ℤ) =
        ((((c : ZMod t) • m).coeffs i).val : ℤ) + (t : ℤ) * ((c * (m.coeffs i).val / t : ℕ) : ℤ)
      rw [hval]
      exact_mod_cast (Nat.mod_add_div (c * (m.coeffs i).val) t).symm
    have hw : ∀ i : Fin d, |w.coeffs i| ≤ ((c - 1 : ℕ) : ℤ) := fun i => by
      dsimp only [w]
      rw [Negacyclic.coeffs_ofCoeffs, abs_of_nonneg (Int.natCast_nonneg _)]
      have hlt : c * (m.coeffs i).val < t * c := by
        rw [mul_comm]
        exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (m.coeffs i)) hc
      exact_mod_cast Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul hlt)
    refine ⟨(c : ℤ) • v - ((q % t : ℕ) : ℤ) • w, ?_, fun i => ?_⟩
    · have hsm := phaseRel_smul (c : ℤ) hph
      rw [PhaseRel, Int.cast_natCast, hlift, smul_add] at hsm
      rw [PhaseRel, hsm, show (delta q t : ℤ) • plainLift ((c : ZMod t) • m) +
          (delta q t : ℤ) • ((t : ℤ) • w) + (c : ℤ) • v =
          (delta q t : ℤ) • plainLift ((c : ZMod t) • m) + (c : ℤ) • v +
            (delta q t : ℤ) • ((t : ℤ) • w) by abel,
        map_add, castPoly_delta_mul_t]
      simp only [map_add, map_sub]
      abel
    · simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, bfvScalarMulNoise, Nat.cast_add, Nat.cast_mul]
      have h1 := abs_sub ((c : ℤ) * v.coeffs i) (((q % t : ℕ) : ℤ) * w.coeffs i)
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
        abs_of_nonneg (Int.natCast_nonneg _)] at h1
      linarith [mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg c),
        mul_le_mul_of_nonneg_left (hw i) (Int.natCast_nonneg (q % t))]

/-- Phase and noise bound for `bfvPow`: if `ct` encrypts `m` with noise at most `B`, then
`bfvPow t b ℓ rlk ct n` encrypts `m ^ n` with noise at most `bfvPowNoise ... B n`. Relinearization
keys and modulus bounds are only required when `2 ≤ n`. -/
theorem bfvPow_phase_and_noise_le {d t q b ℓ B_ksk B_s B : ℕ}
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t (castPoly s) ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∀ n : ℕ,
      (2 ≤ n → 0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
        ∃ e_int : Fin ℓ → Negacyclic ℤ d,
          IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧
          ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) →
      ∃ v' : Negacyclic ℤ d,
        PhaseRel t (castPoly s) (bfvPow t b ℓ rlk ct n) (plainLift (m ^ n)) v' ∧
        ∀ i : Fin d, |v'.coeffs i| ≤ (bfvPowNoise d t q b ℓ B_ksk B_s B n : ℕ)
  | 0, _ => ⟨0, by simpa [bfvPow] using phaseRel_trivialCt (plainLift (1 : Negacyclic (ZMod t) d)),
      fun i => by simp [bfvPowNoise]⟩
  | 1, _ => ⟨v, by simpa [bfvPow] using hph, fun i => by simpa [bfvPowNoise] using hv i⟩
  | n + 2, hkey => by
    obtain ⟨hq0, hq, hs, e_int, hrlk, he⟩ := hkey (by omega)
    have : NeZero q := ⟨hq0.ne'⟩
    obtain ⟨vh, hph_h, hvh⟩ :=
      bfvPow_phase_and_noise_le s rlk ct m v hph hv ((n + 2) / 2) (fun _ => hkey (by omega))
    obtain ⟨vs, hph_s, hvs⟩ := mul_phaseRel_le b ℓ B_ksk B_s _ _ hq s hs rlk e_int hrlk he
      ⟨vh, hph_h, hvh⟩ ⟨vh, hph_h, hvh⟩
    rw [bfvPow, bfvPowNoise]
    dsimp only
    simp only [materializeCiphertext_eq]
    split_ifs with heven
    · have hexp : m ^ ((n + 2) / 2) * m ^ ((n + 2) / 2) = m ^ (n + 2) := by
        rw [← pow_add]
        congr 1
        omega
      exact ⟨vs, hexp ▸ hph_s, hvs⟩
    · obtain ⟨vp, hph_p, hvp⟩ := mul_phaseRel_le b ℓ B_ksk B_s _ _ hq s hs rlk e_int hrlk he
        ⟨vs, hph_s, hvs⟩ ⟨v, hph, hv⟩
      have hexp : m ^ ((n + 2) / 2) * m ^ ((n + 2) / 2) * m = m ^ (n + 2) := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      exact ⟨vp, hexp ▸ hph_p, hvp⟩

/-- Phase and noise bound for `bfvEq`: `bfvEq t b ℓ rlk ct_a ct_b` encrypts
`aeval (m_a - m_b) (eqPoly t)` with noise at most `bfvEqNoise ...`. Relinearization keys are only
required when `3 ≤ t`. -/
theorem bfvEq_phase_and_noise_le {d t q b ℓ B_ksk B_s B_a B_b : ℕ} [NeZero t]
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift m_a) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift m_b) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → 0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvEq t b ℓ rlk ct_a ct_b)
        (plainLift (aeval (m_a - m_b) (eqPoly t))) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ (bfvEqNoise d t q b ℓ B_ksk B_s B_a B_b : ℕ) := by
  obtain ⟨vd, hph_d, hvd⟩ := phase_sub_noise_le (castPoly s) ct_a ct_b m_a m_b v_a v_b
    hph_a hph_b hv_a hv_b
  obtain ⟨vp, hph_p, hvp⟩ := bfvPow_phase_and_noise_le s rlk _ _ vd hph_d hvd (t - 1) fun h =>
    hkey (by omega)
  obtain ⟨v, hph, hv⟩ := phase_sub_noise_le (B₁ := 0) (castPoly s) (trivialCt t (plainLift 1)) _
    1 _ 0 vp (phaseRel_trivialCt _) hph_p (by simp) hvp
  refine ⟨v, ?_, fun i => by simpa only [bfvEqNoise, zero_add] using hv i⟩
  simpa only [bfvEq, materializeCiphertext_eq, eqPoly, map_sub, map_one, map_pow, aeval_X] using hph

/-- Phase and noise bound for `bfvSelect`: `bfvSelect t b ℓ rlk ct_c ct_x ct_y` encrypts
`m_y + m_c * (m_x - m_y)` with noise at most `bfvSelectNoise ...`. -/
theorem bfvSelect_phase_and_noise_le {d t q b ℓ B_ksk B_s B_c B_x B_y : ℕ} [NeZero t]
    (hq_pos : 0 < q) (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext d q) (m_c m_x m_y : Negacyclic (ZMod t) d)
    (v_c v_x v_y : Negacyclic ℤ d)
    (hph_c : PhaseRel t (castPoly s) ct_c (plainLift m_c) v_c)
    (hph_x : PhaseRel t (castPoly s) ct_x (plainLift m_x) v_x)
    (hph_y : PhaseRel t (castPoly s) ct_y (plainLift m_y) v_y)
    (hv_c : ∀ i : Fin d, |v_c.coeffs i| ≤ B_c) (hv_x : ∀ i : Fin d, |v_x.coeffs i| ≤ B_x)
    (hv_y : ∀ i : Fin d, |v_y.coeffs i| ≤ B_y) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvSelect t b ℓ rlk ct_c ct_x ct_y)
        (plainLift (m_y + m_c * (m_x - m_y))) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ (bfvSelectNoise d t q b ℓ B_ksk B_s B_c B_x B_y : ℕ) := by
  have : NeZero q := ⟨hq_pos.ne'⟩
  obtain ⟨vd, hph_d, hvd⟩ := phase_sub_noise_le (castPoly s) ct_x ct_y m_x m_y v_x v_y
    hph_x hph_y hv_x hv_y
  obtain ⟨vm, hph_m, hvm⟩ := mul_phaseRel_le b ℓ B_ksk B_s _ _ hq s hs rlk e_int hrlk he
    ⟨v_c, hph_c, hv_c⟩ ⟨vd, hph_d, hvd⟩
  obtain ⟨hadd, hbd⟩ := phase_add_noise_le (castPoly s) ct_y _ m_y _ v_y vm hph_y hph_m hv_y hvm
  refine ⟨_, ?_, hbd⟩
  simpa only [bfvSelect, materializeCiphertext_eq] using hadd

/-- Phase and noise bound for `bfvOddSum`: validates `bfvOddSum` and `bfvOddSumNoise` for odd
polynomials `∑ k ∈ range n, c k * X ^ (2 * k + 1)`. Relinearization keys and modulus bounds are
only required when some nonzero coefficient has index `1 ≤ k < n`. -/
theorem bfvOddSum_phase_and_noise_le {d t q b ℓ B_ksk B_s B : ℕ} [NeZero t]
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) (c : ℕ → ZMod t) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t (castPoly s) ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∀ n : ℕ,
      ((∃ k, 1 ≤ k ∧ k < n ∧ c k ≠ 0) →
        0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
        ∃ e_int : Fin ℓ → Negacyclic ℤ d,
          IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧
          ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) →
      ∃ v' : Negacyclic ℤ d,
        PhaseRel t (castPoly s) (bfvOddSum t b ℓ rlk c ct n)
          (plainLift (∑ k ∈ Finset.range n, c k • m ^ (2 * k + 1))) v' ∧
        ∀ i : Fin d, |v'.coeffs i| ≤ (bfvOddSumNoise d t q b ℓ B_ksk B_s B c n : ℕ)
  | 0, _ => ⟨0, by simp [bfvOddSum, PhaseRel, Ciphertext.phase],
      fun i => by simp [bfvOddSumNoise]⟩
  | n + 1, hkey => by
    obtain ⟨va, hph_a, hva⟩ :=
      bfvOddSum_phase_and_noise_le s rlk c ct m v hph hv n
        fun ⟨k, hk1, hkn, hck⟩ => hkey ⟨k, hk1, by omega, hck⟩
    rw [bfvOddSum, bfvOddSumNoise]
    dsimp only
    by_cases hc : c n = 0
    · rw [ite_eq_left hc, ite_eq_left hc]
      refine ⟨va, ?_, hva⟩
      simpa only [Finset.sum_range_succ, hc, zero_smul, add_zero] using hph_a
    · rw [ite_eq_right hc, ite_eq_right hc, materializeCiphertext_eq]
      obtain ⟨vp, hph_p, hvp⟩ :=
        bfvPow_phase_and_noise_le s rlk ct m v hph hv (2 * n + 1)
          fun h => hkey ⟨n, by omega, Nat.lt_succ_self n, hc⟩
      obtain ⟨vs, hph_s, hvs⟩ :=
        phase_nsmul_noise_le (c := (c n).val) (castPoly s) _ _ vp hph_p hvp
      rw [ZMod.natCast_zmod_val] at hph_s
      obtain ⟨hadd, hbd⟩ := phase_add_noise_le (castPoly s) _ _ _ _ va vs hph_a hph_s hva hvs
      refine ⟨_, ?_, hbd⟩
      simpa only [Finset.sum_range_succ] using hadd

/-- Phase and noise bound for `bfvSign`: for odd `t`, `bfvSign t b ℓ rlk ct` encrypts
`aeval m (signPoly t)` with noise at most `bfvSignNoise ...`. Relinearization keys are only
required when `5 ≤ t`. -/
theorem bfvSign_phase_and_noise_le {d t q b ℓ B_ksk B_s B : ℕ} (ht : Odd t)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t (castPoly s) ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hkey : 5 ≤ t → 0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) :
    ∃ v' : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvSign t b ℓ rlk ct) (plainLift (aeval m (signPoly t))) v' ∧
      ∀ i : Fin d, |v'.coeffs i| ≤ (bfvSignNoise d t q b ℓ B_ksk B_s B : ℕ) := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  rw [aeval_signPoly_eq_sum ht m]
  exact bfvOddSum_phase_and_noise_le s rlk (signPolyCoeff t) ct m v hph hv ((t - 1) / 2)
    fun ⟨_, _, hkn, _⟩ => hkey (by omega)

/-- Phase and noise bound for `bfvLt`: for odd `t`, `bfvLt t b ℓ rlk ct_a ct_b` encrypts
`aeval (m_b - m_a) (ltPoly t)` with noise at most `bfvLtNoise ...`. Relinearization keys and
modulus bounds are only required when `3 ≤ t`. -/
theorem bfvLt_phase_and_noise_le {d t q b ℓ B_ksk B_s B_a B_b : ℕ} (ht : Odd t)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift m_a) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift m_b) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → 0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvLt t b ℓ rlk ct_a ct_b)
        (plainLift (aeval (m_b - m_a) (ltPoly t))) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ (bfvLtNoise d t q b ℓ B_ksk B_s B_a B_b : ℕ) := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨vd, hph_d, hvd⟩ := phase_sub_noise_le (castPoly s) ct_b ct_a m_b m_a v_b v_a
    hph_b hph_a hv_b hv_a
  obtain ⟨vs, hph_s, hvs⟩ := bfvSign_phase_and_noise_le ht s rlk _ _ vd hph_d hvd
    fun h => hkey (by omega)
  obtain ⟨vp, hph_p, hvp⟩ := bfvPow_phase_and_noise_le s rlk _ _ vd hph_d hvd (t - 1)
    fun h => hkey (by omega)
  obtain ⟨hadd, hadd_bd⟩ := phase_add_noise_le (castPoly s) _ _ _ _ vs vp hph_s hph_p hvs hvp
  obtain ⟨vf, hph_f, hvf⟩ := phase_nsmul_noise_le (c := (2 : ZMod t)⁻¹.val) (castPoly s) _ _ _
    hadd hadd_bd
  rw [ZMod.natCast_zmod_val] at hph_f
  refine ⟨vf, ?_, hvf⟩
  simpa only [bfvLt, materializeCiphertext_eq, ltPoly, map_mul, aeval_C, map_add, map_pow,
    aeval_X, Algebra.smul_def] using hph_f

/-! ### Decryption Correctness and SIMD Slotwise Theorems -/

/-- BFV homomorphic equality decryption correctness. -/
theorem bfvEq_decrypt_correct {d t q b ℓ B_ksk B_s B_a B_b : ℕ} [NeZero t]
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift m_a) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift m_b) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : 2 * (t * bfvEqNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvEq t b ℓ rlk ct_a ct_b) = aeval (m_a - m_b) (eqPoly t) := by
  obtain ⟨v, hph, hv⟩ := bfvEq_phase_and_noise_le s rlk ct_a ct_b m_a m_b v_a v_b
    hph_a hph_b hv_a hv_b fun h => ⟨by omega, hkey h⟩
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ v hph hv hdec

/-- BFV homomorphic selection decryption correctness. -/
theorem bfvSelect_decrypt_correct {d t q b ℓ B_ksk B_s B_c B_x B_y : ℕ} [NeZero t]
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext d q) (m_c m_x m_y : Negacyclic (ZMod t) d)
    (v_c v_x v_y : Negacyclic ℤ d)
    (hph_c : PhaseRel t (castPoly s) ct_c (plainLift m_c) v_c)
    (hph_x : PhaseRel t (castPoly s) ct_x (plainLift m_x) v_x)
    (hph_y : PhaseRel t (castPoly s) ct_y (plainLift m_y) v_y)
    (hv_c : ∀ i : Fin d, |v_c.coeffs i| ≤ B_c) (hv_x : ∀ i : Fin d, |v_x.coeffs i| ≤ B_x)
    (hv_y : ∀ i : Fin d, |v_y.coeffs i| ≤ B_y)
    (hdec : 2 * (t * bfvSelectNoise d t q b ℓ B_ksk B_s B_c B_x B_y + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvSelect t b ℓ rlk ct_c ct_x ct_y) = m_y + m_c * (m_x - m_y) := by
  obtain ⟨v, hph, hv⟩ := bfvSelect_phase_and_noise_le (by omega) hq s hs rlk e_int hrlk he
    ct_c ct_x ct_y m_c m_x m_y v_c v_x v_y hph_c hph_x hph_y hv_c hv_x hv_y
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ v hph hv hdec

/-- BFV homomorphic sign decryption correctness for odd `t`. -/
theorem bfvSign_decrypt_correct {d t q b ℓ B_ksk B_s B : ℕ} (ht : Odd t)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t (castPoly s) ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hkey : 5 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : 2 * (t * bfvSignNoise d t q b ℓ B_ksk B_s B + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvSign t b ℓ rlk ct) = aeval m (signPoly t) := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨v', hph', hv'⟩ := bfvSign_phase_and_noise_le ht s rlk ct m v hph hv
    fun h => ⟨by omega, hkey h⟩
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ v' hph' hv' hdec

/-- BFV homomorphic less-than decryption correctness for odd `t`. -/
theorem bfvLt_decrypt_correct {d t q b ℓ B_ksk B_s B_a B_b : ℕ} (ht : Odd t)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift m_a) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift m_b) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : 2 * (t * bfvLtNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvLt t b ℓ rlk ct_a ct_b) = aeval (m_b - m_a) (ltPoly t) := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨vf, hph_f, hvf⟩ := bfvLt_phase_and_noise_le ht s rlk ct_a ct_b m_a m_b v_a v_b
    hph_a hph_b hv_a hv_b fun h => ⟨by omega, hkey h⟩
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ vf hph_f hvf hdec

private theorem batchEquiv_aeval {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (p : Polynomial (ZMod t))
    (a : Negacyclic (ZMod t) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (aeval a p) row col = p.eval (batchEquiv hm ζ hprim a row col) := by
  let φ : Negacyclic (ZMod t) (2 ^ m) →+* ZMod t :=
    (Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp (batchEquiv hm ζ hprim).toRingHom)
  change φ (aeval a p) = _
  rw [aeval_def, hom_eval₂, Subsingleton.elim (φ.comp (algebraMap (ZMod t) _)) (RingHom.id _)]
  rfl

private theorem five_le_of_isPrimitiveRoot {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) {ζ : ZMod t}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) : 5 ≤ t := by
  have h4 : 4 ≤ 2 * 2 ^ m := by
    have : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
    omega
  have hdvd : 2 * 2 ^ m ∣ t - 1 :=
    hprim.dvd_of_pow_eq_one (t - 1) (ZMod.pow_card_sub_one_eq_one (hprim.ne_zero (by omega)))
  have hle : 2 * 2 ^ m ≤ t - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : t.Prime).one_lt) hdvd
  omega

/-- SIMD slotwise BFV equality: slot `(row, col)` decrypts to `1` if `u_a row col = u_b row col`
and `0` otherwise. -/
theorem batchEquiv_decrypt_bfvEq {m t q b ℓ B_ksk B_s B_a B_b : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_a ct_b : Ciphertext (2 ^ m) q) (u_a u_b : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v_a v_b : Negacyclic ℤ (2 ^ m))
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift ((batchEquiv hm ζ hprim).symm u_a)) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift ((batchEquiv hm ζ hprim).symm u_b)) v_b)
    (hv_a : ∀ i : Fin (2 ^ m), |v_a.coeffs i| ≤ B_a)
    (hv_b : ∀ i : Fin (2 ^ m), |v_b.coeffs i| ≤ B_b)
    (hdec : 2 * (t * bfvEqNoise (2 ^ m) t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (decrypt t (castPoly s) (bfvEq t b ℓ rlk ct_a ct_b)) row col =
      if u_a row col = u_b row col then 1 else 0 := by
  rw [bfvEq_decrypt_correct s rlk ct_a ct_b _ _ v_a v_b hph_a hph_b hv_a hv_b
      (fun _ => ⟨hq, hs, e_int, hrlk, he⟩) hdec,
    batchEquiv_aeval, map_sub, Pi.sub_apply, Pi.sub_apply, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, eval_eqPoly_sub]

/-- SIMD slotwise BFV selection: when `u_c row col ∈ {0, 1}`, slot `(row, col)` decrypts to
`if u_c row col = 1 then u_x row col else u_y row col`. -/
theorem batchEquiv_decrypt_bfvSelect {m t q b ℓ B_ksk B_s B_c B_x B_y : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext (2 ^ m) q) (u_c u_x u_y : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v_c v_x v_y : Negacyclic ℤ (2 ^ m))
    (hph_c : PhaseRel t (castPoly s) ct_c (plainLift ((batchEquiv hm ζ hprim).symm u_c)) v_c)
    (hph_x : PhaseRel t (castPoly s) ct_x (plainLift ((batchEquiv hm ζ hprim).symm u_x)) v_x)
    (hph_y : PhaseRel t (castPoly s) ct_y (plainLift ((batchEquiv hm ζ hprim).symm u_y)) v_y)
    (hv_c : ∀ i : Fin (2 ^ m), |v_c.coeffs i| ≤ B_c)
    (hv_x : ∀ i : Fin (2 ^ m), |v_x.coeffs i| ≤ B_x)
    (hv_y : ∀ i : Fin (2 ^ m), |v_y.coeffs i| ≤ B_y)
    (hdec : 2 * (t * bfvSelectNoise (2 ^ m) t q b ℓ B_ksk B_s B_c B_x B_y + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) (hc : u_c row col = 1 ∨ u_c row col = 0) :
    batchEquiv hm ζ hprim (decrypt t (castPoly s) (bfvSelect t b ℓ rlk ct_c ct_x ct_y)) row col =
      if u_c row col = 1 then u_x row col else u_y row col := by
  rw [bfvSelect_decrypt_correct hq s hs rlk e_int hrlk he ct_c ct_x ct_y _ _ _ v_c v_x v_y
      hph_c hph_x hph_y hv_c hv_x hv_y hdec,
    map_add, map_mul, map_sub]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, RingEquiv.apply_symm_apply]
  rcases hc with h1 | h0
  · simp [h1]
  · simp [h0]

/-- SIMD slotwise BFV sign: slot `(row, col)` decrypts to `0` at `0`, `1` on
`1 ≤ val ≤ (t - 1) / 2`, and `-1` on `(t + 1) / 2 ≤ val`. -/
theorem batchEquiv_decrypt_bfvSign {m t q b ℓ B_ksk B_s B : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : PhaseRel t (castPoly s) ct (plainLift ((batchEquiv hm ζ hprim).symm u)) v)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B)
    (hdec : 2 * (t * bfvSignNoise (2 ^ m) t q b ℓ B_ksk B_s B + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (decrypt t (castPoly s) (bfvSign t b ℓ rlk ct)) row col =
      if u row col = 0 then 0 else if (u row col).val ≤ (t - 1) / 2 then 1 else -1 := by
  have ht5 : 5 ≤ t := five_le_of_isPrimitiveRoot hm hprim
  have ht2 : t ≠ 2 := by omega
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  rw [bfvSign_decrypt_correct hodd s rlk ct _ v hph hv (fun _ => ⟨hq, hs, e_int, hrlk, he⟩) hdec,
    batchEquiv_aeval, RingEquiv.apply_symm_apply]
  by_cases h0 : u row col = 0
  · rw [ite_eq_left h0, h0, eval_signPoly_zero hodd]
  · rw [ite_eq_right h0]
    have hpos : 1 ≤ (u row col).val := by
      have hne : (u row col).val ≠ 0 := fun hv0 =>
        h0 (by simpa using congrArg (Nat.cast (R := ZMod t)) hv0)
      omega
    by_cases hle : (u row col).val ≤ (t - 1) / 2
    · rw [ite_eq_left hle, eval_signPoly_pos hpos hle]
    · rw [ite_eq_right hle, eval_signPoly_neg ht2 (by omega)]

/-- SIMD slotwise BFV strict less-than: on half-range slots
`(u_a row col).val, (u_b row col).val ≤ (t - 1) / 2`, slot `(row, col)` decrypts to
`if (u_a row col).val < (u_b row col).val then 1 else 0`. -/
theorem batchEquiv_decrypt_bfvLt {m t q b ℓ B_ksk B_s B_a B_b : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_a ct_b : Ciphertext (2 ^ m) q) (u_a u_b : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v_a v_b : Negacyclic ℤ (2 ^ m))
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift ((batchEquiv hm ζ hprim).symm u_a)) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift ((batchEquiv hm ζ hprim).symm u_b)) v_b)
    (hv_a : ∀ i : Fin (2 ^ m), |v_a.coeffs i| ≤ B_a)
    (hv_b : ∀ i : Fin (2 ^ m), |v_b.coeffs i| ≤ B_b)
    (hdec : 2 * (t * bfvLtNoise (2 ^ m) t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2))
    (ha : (u_a row col).val ≤ (t - 1) / 2) (hb : (u_b row col).val ≤ (t - 1) / 2) :
    batchEquiv hm ζ hprim (decrypt t (castPoly s) (bfvLt t b ℓ rlk ct_a ct_b)) row col =
      if (u_a row col).val < (u_b row col).val then 1 else 0 := by
  have ht5 : 5 ≤ t := five_le_of_isPrimitiveRoot hm hprim
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two (by omega)
  rw [bfvLt_decrypt_correct hodd s rlk ct_a ct_b _ _ v_a v_b
      hph_a hph_b hv_a hv_b (fun _ => ⟨hq, hs, e_int, hrlk, he⟩) hdec,
    batchEquiv_aeval, map_sub, Pi.sub_apply, Pi.sub_apply, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, eval_ltPoly_sub_eq_ite ha hb]

/-! ### Witnesses -/

private def cmpQ : ℕ := 2 ^ 33

private def cmpKey : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]

private def cmpMask₀ : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![3, 7]
private def cmpMask₁ : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![11, 13]
private def cmpMask₂ : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![17, 19]
private def cmpMask₃ : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![23, 29]
private def cmpMaskR : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![5, 31]

private def cmpNoise₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
private def cmpNoise₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 1]
private def cmpNoise₂ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
private def cmpNoise₃ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 1]
private def cmpNoiseR : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 0]

private def cmpRlk : KeySwitchKey (2 ^ 1) cmpQ 3 :=
  kskEncrypt 11 (castPoly cmpKey) (castPoly cmpKey ^ 2) (fun _ => cmpMaskR) (fun _ => cmpNoiseR)

private def cmpSlots (r₀ r₁ : ZMod 5) : Fin 2 → Fin (2 ^ 1 / 2) → ZMod 5 :=
  fun r _ => if r.val = 0 then r₀ else r₁

private theorem cmp_coeff_le_one_key : ∀ i : Fin (2 ^ 1), |cmpKey.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_0 : ∀ i : Fin (2 ^ 1), |cmpNoise₀.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_1 : ∀ i : Fin (2 ^ 1), |cmpNoise₁.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_2 : ∀ i : Fin (2 ^ 1), |cmpNoise₂.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_3 : ∀ i : Fin (2 ^ 1), |cmpNoise₃.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_noiseR : ∀ i : Fin (2 ^ 1), |cmpNoiseR.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmpRlk_isKSK :
    IsKSK 11 (castPoly (q := cmpQ) cmpKey) (castPoly cmpKey ^ 2) cmpRlk (fun _ => cmpNoiseR) :=
  isKSK_kskEncrypt _ _ _ _ _

private theorem cmpQ_le_gadget : cmpQ ≤ 2 ^ (3 * 11) := by decide

private theorem signPolyCoeff_five_0 : signPolyCoeff 5 0 = 2 := by decide
private theorem signPolyCoeff_five_1 : signPolyCoeff 5 1 = 4 := by decide

private theorem cmpQ_mod_five : cmpQ % 5 = 2 := by decide

private theorem inv_two_five : (2 : ZMod 5)⁻¹ = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact inv_eq_of_mul_eq_one_right rfl

private theorem zmod5_lt_check : (3 : ZMod 5) * (1 + 2 ^ (5 - 1)) = 1 := by decide

private theorem bfvPowNoise_three {d t q b ℓ B_ksk B_s B : ℕ} :
    bfvPowNoise d t q b ℓ B_ksk B_s B 3 =
      mulNoise d t q b ℓ B_ksk B_s (mulNoise d t q b ℓ B_ksk B_s B B) B := by
  rw [bfvPowNoise]
  norm_num [bfvPowNoise]

private theorem bfvPowNoise_four {d t q b ℓ B_ksk B_s B : ℕ} :
    bfvPowNoise d t q b ℓ B_ksk B_s B 4 =
      mulNoise d t q b ℓ B_ksk B_s (mulNoise d t q b ℓ B_ksk B_s B B)
        (mulNoise d t q b ℓ B_ksk B_s B B) := by
  rw [bfvPowNoise]
  norm_num [bfvPowNoise]

private theorem cmpMulNoise_le {B₁ B₂ C₁ C₂ : ℕ} (h1 : B₁ ≤ C₁) (h2 : B₂ ≤ C₂)
    (hC₁ : C₁ ≤ 10 ^ 6) (hC₂ : C₂ ≤ 10 ^ 6) :
    mulNoise (2 ^ 1) 5 cmpQ 11 3 1 1 B₁ B₂ ≤ 28 * (C₁ + C₂) + 13600 := by
  have hT0 : 0 ≤ tensorNoiseBound (2 ^ 1) 5 cmpQ 1 B₁ B₂ := by
    unfold tensorNoiseBound scaledProdNoiseBound
    positivity
  have hq : tensorNoiseBound (2 ^ 1) 5 cmpQ 1 B₁ B₂ ≤ ((28 * (C₁ + C₂) + 1318 : ℕ) : ℚ) := by
    have hb1 : (B₁ : ℚ) ≤ (C₁ : ℚ) := by exact_mod_cast h1
    have hb2 : (B₂ : ℚ) ≤ (C₂ : ℚ) := by exact_mod_cast h2
    have hc1 : (C₁ : ℚ) ≤ 10 ^ 6 := by exact_mod_cast hC₁
    have hc2 : (C₂ : ℚ) ≤ 10 ^ 6 := by exact_mod_cast hC₂
    have hprod : (B₁ : ℚ) * (B₂ : ℚ) ≤ 10 ^ 12 := by nlinarith
    simp only [tensorNoiseBound, scaledProdNoiseBound, cmpQ]
    cast_linarith
  have hfl : ⌊tensorNoiseBound (2 ^ 1) 5 cmpQ 1 B₁ B₂⌋₊ ≤ 28 * (C₁ + C₂) + 1318 := by
    exact_mod_cast (Nat.floor_le hT0).trans hq
  simp only [mulNoise]
  omega

private theorem cmpPow2_le : mulNoise (2 ^ 1) 5 cmpQ 11 3 1 1 4 4 ≤ 13824 :=
  cmpMulNoise_le le_rfl le_rfl (by omega) (by omega)

private theorem cmpPow3_le : bfvPowNoise (2 ^ 1) 5 cmpQ 11 3 1 1 4 3 ≤ 400784 := by
  rw [bfvPowNoise_three]
  exact (cmpMulNoise_le cmpPow2_le le_rfl (by omega) (by omega)).trans (by omega)

private theorem cmpPow4_le : bfvPowNoise (2 ^ 1) 5 cmpQ 11 3 1 1 4 4 ≤ 787744 := by
  rw [bfvPowNoise_four]
  exact (cmpMulNoise_le cmpPow2_le cmpPow2_le (by omega) (by omega)).trans (by omega)

private theorem cmpEqNoise_le : bfvEqNoise (2 ^ 1) 5 cmpQ 11 3 1 1 1 1 ≤ 787746 := by
  simp only [bfvEqNoise, cmpQ_mod_five]
  exact Nat.add_le_add_right cmpPow4_le 2

-- W1: SIMD `bfvEq` + `bfvSelect` at `m = 1, d = 2, t = 5, q = 2 ^ 33` (`q % 5 = 2 ≠ 0`),
-- `ζ = 2`, with distinct nonzero masks and noises across `ct_a, ct_b, ct_x, ct_y` and nonzero RLK
-- noise via `kskEncrypt`. Slot `(0, 0)` has `2 = 2` (selects `4`); slot `(1, 0)` has `3 ≠ 1`
-- (selects `2`).
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let enc (a : Negacyclic (ZMod cmpQ) (2 ^ 1)) (v : Negacyclic ℤ (2 ^ 1)) (r₀ r₁ : ZMod 5) :=
      encrypt 5 (castPoly cmpKey) a v ((batchEquiv (m := 1) (by decide) 2 hprim).symm
        (cmpSlots r₀ r₁))
    let ct_a := enc cmpMask₀ cmpNoise₀ 2 3
    let ct_b := enc cmpMask₁ cmpNoise₁ 2 1
    let ct_x := enc cmpMask₂ cmpNoise₂ 4 0
    let ct_y := enc cmpMask₃ cmpNoise₃ 1 2
    let ct_eq := bfvEq 5 11 3 cmpRlk ct_a ct_b
    let ct_sel := bfvSelect 5 11 3 cmpRlk ct_eq ct_x ct_y
    let dec (ct : Ciphertext (2 ^ 1) cmpQ) :=
      batchEquiv (m := 1) (by decide) 2 hprim (decrypt 5 (castPoly cmpKey) ct)
    dec ct_eq 0 ⟨0, by decide⟩ = 1 ∧ dec ct_eq 1 ⟨0, by decide⟩ = 0 ∧
      dec ct_sel 0 ⟨0, by decide⟩ = 4 ∧ dec ct_sel 1 ⟨0, by decide⟩ = 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim enc ct_a ct_b ct_x ct_y ct_eq ct_sel dec
  have hdec_eq : 2 * (5 * bfvEqNoise (2 ^ 1) 5 cmpQ 11 3 1 1 1 1 + cmpQ % 5 * (5 - 1)) < cmpQ := by
    have h := cmpEqNoise_le
    simp only [cmpQ] at h ⊢
    omega
  have hdec_sel : 2 * (5 * bfvSelectNoise (2 ^ 1) 5 cmpQ 11 3 1 1
      (bfvEqNoise (2 ^ 1) 5 cmpQ 11 3 1 1 1 1) 1 1 + cmpQ % 5 * (5 - 1)) < cmpQ := by
    have h4 : 1 + 1 + cmpQ % 5 ≤ 4 := by
      rw [cmpQ_mod_five]
    have h := cmpMulNoise_le cmpEqNoise_le h4 (by omega) (by omega)
    simp only [bfvSelectNoise, cmpQ] at h ⊢
    omega
  have heq := batchEquiv_decrypt_bfvEq (by decide) 2 hprim cmpQ_le_gadget cmpKey
    cmp_coeff_le_one_key cmpRlk _ cmpRlk_isKSK (fun _ => cmp_coeff_le_one_noiseR) ct_a ct_b
    _ _ _ _ (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_0 cmp_coeff_le_one_1 hdec_eq
  obtain ⟨v_eq, hph_eq, hv_eq⟩ := bfvEq_phase_and_noise_le cmpKey cmpRlk ct_a ct_b _ _ _ _
    (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_0 cmp_coeff_le_one_1
    fun _ => ⟨by decide, cmpQ_le_gadget, cmp_coeff_le_one_key, fun _ => cmpNoiseR, cmpRlk_isKSK,
      fun _ => cmp_coeff_le_one_noiseR⟩
  let m_eq := aeval ((batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 3) -
    (batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 1)) (eqPoly 5)
  let u_eq := batchEquiv (m := 1) (by decide) 2 hprim m_eq
  have hsymm : (batchEquiv (m := 1) (by decide) 2 hprim).symm u_eq = m_eq :=
    RingEquiv.symm_apply_apply _ _
  have hueq (r : Fin 2) : u_eq r ⟨0, by decide⟩ =
      if cmpSlots 2 3 r ⟨0, by decide⟩ = cmpSlots 2 1 r ⟨0, by decide⟩ then 1 else 0 := by
    simp only [u_eq, m_eq, batchEquiv_aeval, map_sub, Pi.sub_apply, RingEquiv.apply_symm_apply,
      eval_eqPoly_sub]
  have hph_eq' : PhaseRel 5 (castPoly cmpKey) ct_eq
      (plainLift ((batchEquiv (m := 1) (by decide) 2 hprim).symm u_eq)) v_eq := by
    rw [hsymm]
    exact hph_eq
  have hsel := batchEquiv_decrypt_bfvSelect (by decide) 2 hprim cmpQ_le_gadget cmpKey
    cmp_coeff_le_one_key cmpRlk _ cmpRlk_isKSK (fun _ => cmp_coeff_le_one_noiseR) ct_eq ct_x ct_y
    u_eq _ _ v_eq _ _ hph_eq' (phase_encrypt ..) (phase_encrypt ..) hv_eq
    cmp_coeff_le_one_2 cmp_coeff_le_one_3 hdec_sel
  have hne31 : (3 : ZMod 5) ≠ 1 := fun h => by
    have := congrArg ZMod.val h
    exact absurd this (by decide)
  have hu0 : u_eq 0 ⟨0, by decide⟩ = 1 := (hueq 0).trans (ite_eq_left rfl)
  have hu1 : u_eq 1 ⟨0, by decide⟩ = 0 := (hueq 1).trans (ite_eq_right hne31)
  refine ⟨(heq 0 ⟨0, by decide⟩).trans (ite_eq_left rfl),
    (heq 1 ⟨0, by decide⟩).trans (ite_eq_right hne31), ?_, ?_⟩
  · have h := hsel 0 ⟨0, by decide⟩ (Or.inl hu0)
    rw [hu0] at h
    exact h
  · have h := hsel 1 ⟨0, by decide⟩ (Or.inr hu1)
    rw [hu1] at h
    exact h

-- W2: SIMD `bfvSign` + `bfvLt` at `m = 1, d = 2, t = 5, q = 2 ^ 33`, `ζ = 2`, on half-range inputs
-- `a = (1, 2)` and `b = (2, 0)` with distinct nonzero masks and noises. Slot `(0, 0)` has `1 < 2`
-- (`sign = 1, lt = 1`); slot `(1, 0)` has `2 > 0` (`sign = -1, lt = 0`).
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let ct_a := encrypt 5 (castPoly cmpKey) cmpMask₀ cmpNoise₀
      ((batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 1 2))
    let ct_b := encrypt 5 (castPoly cmpKey) cmpMask₁ cmpNoise₁
      ((batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 0))
    let dec (ct : Ciphertext (2 ^ 1) cmpQ) :=
      batchEquiv (m := 1) (by decide) 2 hprim (decrypt 5 (castPoly cmpKey) ct)
    dec (bfvSign 5 11 3 cmpRlk (ct_b - ct_a)) 0 ⟨0, by decide⟩ = 1 ∧
      dec (bfvSign 5 11 3 cmpRlk (ct_b - ct_a)) 1 ⟨0, by decide⟩ = -1 ∧
      dec (bfvLt 5 11 3 cmpRlk ct_a ct_b) 0 ⟨0, by decide⟩ = 1 ∧
      dec (bfvLt 5 11 3 cmpRlk ct_a ct_b) 1 ⟨0, by decide⟩ = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim ct_a ct_b dec
  have hsgn_le : bfvSignNoise (2 ^ 1) 5 cmpQ 11 3 1 1 4 ≤ 1603156 := by
    have h3 := cmpPow3_le
    simp only [bfvSignNoise, bfvOddSumNoise, bfvScalarMulNoise, cmpQ_mod_five, Nat.reduceSub,
      Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, signPolyCoeff_five_0, signPolyCoeff_five_1,
      bfvPowNoise.eq_2, (by decide : (2 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 0),
      ↓reduceIte] at h3 ⊢
    have hv2 : (2 : ZMod 5).val = 2 := rfl
    have hv4 : (4 : ZMod 5).val = 4 := rfl
    rw [hv2, hv4]
    omega
  have hdec_s : 2 * (5 * bfvSignNoise (2 ^ 1) 5 cmpQ 11 3 1 1 (1 + 1 + cmpQ % 5) +
      cmpQ % 5 * (5 - 1)) < cmpQ := by
    have h := hsgn_le
    rw [cmpQ_mod_five]
    simp only [cmpQ, Nat.reduceAdd] at h ⊢
    omega
  have hdec_l : 2 * (5 * bfvLtNoise (2 ^ 1) 5 cmpQ 11 3 1 1 1 1 + cmpQ % 5 * (5 - 1)) < cmpQ := by
    have hs := hsgn_le
    have h4 := cmpPow4_le
    have hv3 : (3 : ZMod 5).val = 3 := rfl
    simp only [bfvLtNoise, bfvScalarMulNoise, cmpQ_mod_five, inv_two_five, hv3, Nat.reduceSub,
      Nat.reduceAdd]
    simp only [cmpQ] at hs h4 ⊢
    omega
  obtain ⟨vd, hph_d, hvd⟩ := phase_sub_noise_le (castPoly cmpKey) ct_b ct_a _ _ _ _
    (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_1 cmp_coeff_le_one_0
  have hmd : (batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 1 3) =
      (batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 0) -
      (batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 1 2) := by
    rw [← map_sub]
    congr 1
    funext r c
    fin_cases r <;> rfl
  have hsgn := batchEquiv_decrypt_bfvSign (by decide) 2 hprim cmpQ_le_gadget cmpKey
    cmp_coeff_le_one_key cmpRlk _ cmpRlk_isKSK (fun _ => cmp_coeff_le_one_noiseR)
    (ct_b - ct_a) (cmpSlots 1 3) vd (hmd.symm ▸ hph_d) hvd hdec_s
  have hlt := batchEquiv_decrypt_bfvLt (by decide) 2 hprim cmpQ_le_gadget cmpKey
    cmp_coeff_le_one_key cmpRlk _ cmpRlk_isKSK (fun _ => cmp_coeff_le_one_noiseR) ct_a ct_b _ _ _ _
    (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_0 cmp_coeff_le_one_1 hdec_l
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hsgn 0 ⟨0, by decide⟩).trans ?_
    simp only [cmpSlots]
    decide
  · refine (hsgn 1 ⟨0, by decide⟩).trans ?_
    simp only [cmpSlots]
    decide
  · refine (hlt 0 ⟨0, by decide⟩ (by decide) (by decide)).trans ?_
    simp only [cmpSlots]
    decide
  · refine (hlt 1 ⟨0, by decide⟩ (by decide) (by decide)).trans ?_
    simp only [cmpSlots]
    decide

-- W3: Boundary and range-necessity witness: `bfvPow` at `n = 0, 1` with dummy all-zero `rlk`,
-- exact evaluations and vanishing even coefficients of `signPoly 5`, and half-range necessity
-- (`(ltPoly 5).eval (0 - 3) = 1` despite `¬ (3 < 0)`).
private example (m : Negacyclic (ZMod 5) (2 ^ 1)) :
    let dummy : KeySwitchKey (2 ^ 1) cmpQ 3 := ⟨fun _ => 0⟩
    let ct := encrypt 5 (castPoly cmpKey) cmpMask₀ cmpNoise₀ m
    (∃ v, PhaseRel 5 (castPoly cmpKey) (bfvPow 5 11 3 dummy ct 0)
        (plainLift (1 : Negacyclic (ZMod 5) (2 ^ 1))) v) ∧
      (∃ v', PhaseRel 5 (castPoly cmpKey) (bfvPow 5 11 3 dummy ct 1) (plainLift m) v') ∧
      (signPoly 5).eval 1 = 1 ∧ (signPoly 5).eval 2 = 1 ∧
      (signPoly 5).eval 3 = -1 ∧ (signPoly 5).eval 4 = -1 ∧
      (signPoly 5).coeff 0 = 0 ∧ (signPoly 5).coeff 2 = 0 ∧ (signPoly 5).coeff 4 = 0 ∧
      (ltPoly 5).eval (0 - 3) = 1 ∧ ¬ ((3 : ZMod 5).val < (0 : ZMod 5).val) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd 5 := ⟨2, by decide⟩
  intro dummy ct
  have hpow := bfvPow_phase_and_noise_le (b := 11) (B_ksk := 1) (B_s := 1) cmpKey dummy ct m
    cmpNoise₀ (phase_encrypt ..) cmp_coeff_le_one_0
  refine ⟨?_, ?_, eval_signPoly_pos (by decide) (by decide),
    eval_signPoly_pos (by decide) (by decide),
    eval_signPoly_neg (by decide) (by decide), eval_signPoly_neg (by decide) (by decide),
    coeff_signPoly_even hodd 0, coeff_signPoly_even hodd 1, coeff_signPoly_even hodd 2, ?_,
    by decide⟩
  · obtain ⟨v, hph, -⟩ := hpow 0 (by omega)
    exact ⟨v, by simpa only [pow_zero] using hph⟩
  · obtain ⟨v', hph', -⟩ := hpow 1 (by omega)
    exact ⟨v', by simpa only [pow_one] using hph'⟩
  · have h2 : (0 : ZMod 5) - 3 = 2 := rfl
    have hv2 : (2 : ZMod 5).val = 2 := rfl
    have hge1 : 1 ≤ (2 : ZMod 5).val := by omega
    have hle2 : (2 : ZMod 5).val ≤ (5 - 1) / 2 := by omega
    have hs2 : (signPoly 5).eval 2 = 1 := eval_signPoly_pos hge1 hle2
    simp only [h2, ltPoly, eval_mul, eval_C, eval_add, eval_pow, eval_X, inv_two_five, hs2]
    exact zmod5_lt_check

end Cslib.Crypto.RLWE.BFV
