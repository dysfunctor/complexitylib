/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Foundations.Data.Polynomial.BSGS
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Homomorphic Baby-Step/Giant-Step Polynomial Evaluation for BGV

Instantiates the generic baby-step/giant-step (BSGS) evaluator
`Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith` and its relational invariant
`Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith_rel` for Brakerski--Gentry--Vaikuntanathan
(BGV) ciphertexts over `R_q = ℤ_q[X] / (X^d + 1)`.

1. **Exact integer-scalar scaling (`bgvScalarMul`, `bgvScalarMul_phase_and_noise_le`)**: multiplies
   a BGV ciphertext encrypting `m` with integer phase bound `B` by `c : ℤ`, yielding an encryption
   of `(c : ZMod t) • m` with integer phase bound `c.natAbs * B` (no `q % t` wrap-around term).
2. **Homomorphic BGV BSGS evaluation (`bgvPolyEvalBSGS`, `bgvPolyEvalBSGSNoise`,
   `bgvPolyEvalBSGS_phase_and_noise_le`, `bgvPolyEvalBSGS_decrypt_correct`)**: materializes
   intermediate additions and `mulRelin` outputs via `RLWE.materializeCiphertext`, uses trivial
   unit `⟨0, 1⟩` (phase bound `1`), and tracks the exact worst-case `ℕ` bound matching
   `BGV.mul_phase_and_noise_le`. Key-switching hypotheses are guarded by
   `2 < k ∨ (0 < k ∧ 0 < r) →`, `hph_in` by `1 < k * 2 ^ r →`, and `hdec` by `k ≠ 0 →` (at `k = 0`,
   decryption returns `0` unconditionally even at `q = 0`). No `[NeZero t]` is needed.
3. **SIMD slotwise corollary (`batchEquiv_decrypt_bgvPolyEvalBSGS`)**: lifts decryption correctness
   through `SlotBatching.batchEquiv` so each CRT slot evaluates `f` independently over `ZMod t`.

## Scope

All results are deterministic algebraic identities and worst-case base-`2 ^ b` gadget `ℓ_∞` noise
bounds. Runtime cost certificates, probabilistic/sub-Gaussian noise bounds, modulus switching,
RNS variants, and security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvScalarMul`: BGV plaintext integer-scalar multiplication.
* `Cslib.Crypto.RLWE.BGV.bgvPolyEvalBSGS`, `Cslib.Crypto.RLWE.BGV.bgvPolyEvalBSGSNoise`: computable
  homomorphic BGV BSGS evaluator and matching worst-case `ℕ` noise bound.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvScalarMul_phase_and_noise_le`: phase and noise bound `c.natAbs * B`
  for `bgvScalarMul`.
* `Cslib.Crypto.RLWE.BGV.bgvPolyEvalBSGS_phase_and_noise_le`: phase invariant and worst-case `ℕ`
  noise bound `≤ bgvPolyEvalBSGSNoise` with sharp boundary guards.
* `Cslib.Crypto.RLWE.BGV.bgvPolyEvalBSGS_decrypt_correct`: exact decryption to
  `f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m`.
* `Cslib.Crypto.RLWE.BGV.batchEquiv_decrypt_bgvPolyEvalBSGS`: slotwise polynomial evaluation over
  `SlotBatching.batchEquiv`.

## References

Background references only:

* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM J. Comput. 2(1), pp. 60--66, 1973.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.BSGS

/-! ### 1. BGV Integer-Scalar Multiplication -/

/-- BGV plaintext integer-scalar multiplication `(c : ZMod q) • ct`, materialized to avoid stacking
unmemoized `Negacyclic` closures. -/
@[expose] def bgvScalarMul {d q : ℕ} (c : ℤ) (ct : Ciphertext d q) : Ciphertext d q :=
  materializeCiphertext ((c : ZMod q) • ct)

/-- Integer-scalar scaling preserves BGV phase modulo `t` and scales the integer phase bound by
`c.natAbs` (with zero `q % t` wrap-around term). -/
theorem bgvScalarMul_phase_and_noise_le {d t q B : ℕ} (s : Negacyclic (ZMod q) d)
    (c : ℤ) (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hph : ct.phase s = castPoly v) (hm : castPoly (q := t) v = m)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    (bgvScalarMul c ct).phase s = castPoly (c • v) ∧
      castPoly (q := t) (c • v) = (c : ZMod t) • m ∧
      ∀ i : Fin d, |(c • v).coeffs i| ≤ (c.natAbs * B : ℕ) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [bgvScalarMul, materializeCiphertext_eq, Ciphertext.phase_smul, hph]
    simpa only [Int.coe_castRingHom] using (mapPoly_smul (Int.castRingHom (ZMod q)) c v).symm
  · rw [show castPoly (q := t) (c • v) = (c : ZMod t) • castPoly (q := t) v by
      simpa only [Int.coe_castRingHom] using mapPoly_smul (Int.castRingHom (ZMod t)) c v, hm]
  · simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      Int.abs_eq_natAbs c, Nat.cast_mul] using
      mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg _)

/-! ### 2. Homomorphic BGV BSGS Evaluation and Noise Tracking -/

/-- Computable homomorphic BGV BSGS evaluation of the integer polynomial with coefficient function
`cs : ℕ → ℤ` on ciphertext `ct` using baby-step width `k` and giant-step depth `r`. Reuses
`polyEvalBSGSWith` with materialized `+` and `mulRelin`, `bgvScalarMul`, `0`, and `⟨0, 1⟩`. -/
def bgvPolyEvalBSGS {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (k r : ℕ) (cs : ℕ → ℤ) (ct : Ciphertext d q) : Ciphertext d q :=
  polyEvalBSGSWith
    (fun x y => materializeCiphertext (x + y))
    (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
    bgvScalarMul 0 ⟨0, 1⟩ k r cs ct

/-- Evaluating `bgvPolyEvalBSGS` at baby-step width `k = 0` immediately returns `0`. -/
@[simp]
theorem bgvPolyEvalBSGS_zero {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (r : ℕ) (cs : ℕ → ℤ) (ct : Ciphertext d q) :
    bgvPolyEvalBSGS b ℓ rlk 0 r cs ct = 0 := by
  simp [bgvPolyEvalBSGS, polyEvalBSGSWith]

/-- Computable worst-case `ℕ` noise bound matching `bgvPolyEvalBSGS` node-for-node by
instantiating `polyEvalBSGSWith` with the `BGV.mul_phase_and_noise_le` bound and trivial unit
noise `1`. -/
@[expose] def bgvPolyEvalBSGSNoise (d t b ℓ B_ksk B_in k r : ℕ) (cs : ℕ → ℤ) : ℕ :=
  polyEvalBSGSWith (· + ·)
    (fun B₁ B₂ => d * B₁ * B₂ + t * ℓ * d * (2 ^ b - 1) * B_ksk)
    (fun c B => c.natAbs * B) 0 1 k r cs B_in

/-- Phase invariant and worst-case `ℕ` noise bound for homomorphic BGV BSGS evaluation (for all
`t : ℕ`, including `t = 0`): `hq_pos`, `hq_decomp`, `hrlk`, and `he` are guarded by
`2 < k ∨ (0 < k ∧ 0 < r) →`, while `hph_in` is guarded by `1 < k * 2 ^ r →`. -/
theorem bgvPolyEvalBSGS_phase_and_noise_le {d t q : ℕ}
    (b ℓ B_ksk B_in k r : ℕ) (cs : ℕ → ℤ)
    (hq_pos : 2 < k ∨ (0 < k ∧ 0 < r) → 0 < q)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      ct.phase s = castPoly v_in ∧ castPoly (q := t) v_in = m ∧
      ∀ i : Fin d, |v_in.coeffs i| ≤ B_in) :
    ∃ v : Negacyclic ℤ d,
      (bgvPolyEvalBSGS b ℓ rlk k r cs ct).phase s = castPoly v ∧
      castPoly (q := t) v = ∑ idx ∈ Finset.range (k * 2 ^ r), (cs idx : ZMod t) • m ^ idx ∧
      ∀ i : Fin d, |v.coeffs i| ≤ bgvPolyEvalBSGSNoise d t b ℓ B_ksk B_in k r cs := by
  let P (a : Negacyclic (ZMod t) d) (c : Ciphertext d q) (B : ℕ) :=
    ∃ v : Negacyclic ℤ d, c.phase s = castPoly v ∧ castPoly (q := t) v = a ∧
      ∀ i : Fin d, |v.coeffs i| ≤ B
  have hsmul : ∀ (c : ℤ) (a : Negacyclic (ZMod t) d), c • a = (c : ZMod t) • a := fun c a =>
    (Int.cast_smul_eq_zsmul (ZMod t) c a).symm
  rw [show (∑ idx ∈ Finset.range (k * 2 ^ r), (cs idx : ZMod t) • m ^ idx) =
      ∑ idx ∈ Finset.range (k * 2 ^ r), cs idx • m ^ idx from
    Finset.sum_congr rfl fun idx _ => (hsmul (cs idx) (m ^ idx)).symm]
  exact polyEvalBSGSWith_rel (P := P)
    (fun x y => materializeCiphertext (x + y))
    (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
    bgvScalarMul 0 ⟨0, 1⟩
    (· + ·) (fun B₁ B₂ => d * B₁ * B₂ + t * ℓ * d * (2 ^ b - 1) * B_ksk)
    (fun c B => c.natAbs * B) 0 1 k r cs m ct B_in
    ⟨0, by simp [Ciphertext.phase], by simp, fun _ => by simp⟩
    (fun _ => ⟨1, by simp [Ciphertext.phase], by simp, Negacyclic.abs_one_coeffs_le⟩)
    hph_in
    (fun _ _ _ _ _ _ _ ⟨v₁, hp₁, hm₁, hb₁⟩ ⟨v₂, hp₂, hm₂, hb₂⟩ => by
      rw [materializeCiphertext_eq]
      exact ⟨v₁ + v₂, add_phase_and_noise_le s _ _ v₁ v₂ _ _ hp₁ hp₂ hm₁ hm₂ hb₁ hb₂⟩)
    (fun _ c _ _ _ _ ⟨v, hp, hm, hb⟩ => by
      rw [hsmul]
      exact ⟨c • v, bgvScalarMul_phase_and_noise_le s c _ v _ hp hm hb⟩)
    (fun hm _ _ _ _ _ _ ⟨v₁, hp₁, hm₁, hb₁⟩ ⟨v₂, hp₂, hm₂, hb₂⟩ => by
      have : NeZero q := ⟨(hq_pos hm).ne'⟩
      rw [materializeCiphertext_eq]
      exact ⟨_, mul_phase_and_noise_le b ℓ B_ksk _ _ (hq_decomp hm) s rlk e_int
        (hrlk hm) (he hm) _ _ v₁ v₂ _ _ hp₁ hp₂ hm₁ hm₂ hb₁ hb₂⟩)

/-- Decryption correctness of homomorphic BGV BSGS evaluation for any `f : Polynomial ℤ` supported
below `k * 2 ^ r`: `hq_decomp`, `hrlk`, and `he` are guarded by `2 < k ∨ (0 < k ∧ 0 < r) →`,
`hph_in` by `1 < k * 2 ^ r →`, and `hdec` by `k ≠ 0 →` (at `k = 0`, `decrypt t s 0 = 0` holds
unconditionally, even at `q = 0`). -/
theorem bgvPolyEvalBSGS_decrypt_correct {d t q : ℕ}
    (b ℓ B_ksk B_in k r : ℕ) (f : Polynomial ℤ)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      ct.phase s = castPoly v_in ∧ castPoly (q := t) v_in = m ∧
      ∀ i : Fin d, |v_in.coeffs i| ≤ B_in)
    (hdec : k ≠ 0 → 2 * bgvPolyEvalBSGSNoise d t b ℓ B_ksk B_in k r f.coeff < q) :
    decrypt t s (bgvPolyEvalBSGS b ℓ rlk k r f.coeff ct) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  by_cases hk0 : k = 0
  · subst hk0
    have hf0 : f = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun i => by simpa using hsupp i (by simp))
    rw [bgvPolyEvalBSGS_zero, hf0, Polynomial.eval₂_zero, decrypt, Ciphertext.phase]
    ext i
    simp [coeffs_mapPoly, coeffs_centerLiftPoly]
  have hd := hdec hk0
  obtain ⟨v, hph, hmod, hv⟩ := bgvPolyEvalBSGS_phase_and_noise_le b ℓ B_ksk B_in k r f.coeff
    (fun _ => by omega) hq_decomp s rlk e_int hrlk he ct m hph_in
  exact decrypt_of_phase s _ v _ hph
    (hmod.trans (sum_range_zsmul_eq_eval₂ (S := ZMod t) f m hsupp)) fun i => by
    have hi := hv i
    omega

/-- SIMD slotwise polynomial evaluation corollary for `bgvPolyEvalBSGS` through
`SlotBatching.batchEquiv`: under the same hypotheses as `bgvPolyEvalBSGS_decrypt_correct`, each CRT
slot `(row, col)` decrypts to `f` evaluated at the corresponding input slot over `ZMod t`. -/
theorem batchEquiv_decrypt_bgvPolyEvalBSGS {n t q : ℕ} [Fact t.Prime] (hn : 1 ≤ n)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ n))
    (b ℓ B_ksk B_in k r : ℕ) (f : Polynomial ℤ)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ n)) (rlk : KeySwitchKey (2 ^ n) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ n))
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ n) q) (m : Negacyclic (ZMod t) (2 ^ n))
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ (2 ^ n),
      ct.phase s = castPoly v_in ∧ castPoly (q := t) v_in = m ∧
      ∀ i : Fin (2 ^ n), |v_in.coeffs i| ≤ B_in)
    (hdec : k ≠ 0 → 2 * bgvPolyEvalBSGSNoise (2 ^ n) t b ℓ B_ksk B_in k r f.coeff < q)
    (row : Fin 2) (col : Fin (2 ^ n / 2)) :
    SlotBatching.batchEquiv hn ζ hprim
      (decrypt t s (bgvPolyEvalBSGS b ℓ rlk k r f.coeff ct)) row col =
      f.eval₂ (Int.castRingHom (ZMod t)) (SlotBatching.batchEquiv hn ζ hprim m row col) := by
  rw [bgvPolyEvalBSGS_decrypt_correct b ℓ B_ksk B_in k r f hsupp hq_decomp s rlk e_int hrlk he
    ct m hph_in hdec]
  let ev : Negacyclic (ZMod t) (2 ^ n) →+* ZMod t :=
    (Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
      (SlotBatching.batchEquiv hn ζ hprim).toRingHom)
  change ev (f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) (2 ^ n))) m) =
    f.eval₂ (Int.castRingHom (ZMod t)) (ev m)
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

/-! ### 3. Concrete Non-Degenerate Witnesses -/

private def witCoeffs : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => -1
  | 3 => 1
  | 4 => 1
  | 5 => -1
  | 6 => 1
  | 7 => 1
  | _ => 0

private noncomputable def witPoly : Polynomial ℤ :=
  ∑ i ∈ Finset.range 8, Polynomial.monomial i (witCoeffs i)

private theorem coeff_witPoly (i : ℕ) : witPoly.coeff i = witCoeffs i := by
  simp only [witPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [witCoeffs]
  | n + 8 => simp [witCoeffs, show ¬ n + 8 < 8 by omega]

-- Witness 1 (Full degree-7 SIMD BSGS evaluation with nonzero noise `e = 1`): `n = 1` (`d = 2`),
-- CRT-splitting prime `t = 5` (`ζ = 2`), `q = 2 ^ 34`, `b = 1, ℓ = 34`, `k = 2, r = 2`,
-- `m = ![2, 1]`, `s ^ 2 ≠ s`, `t`-scaled RLK via `RLWE.kskEncrypt`, verifying both slots evaluate
-- to distinct nonzero outputs `4` and `1` mod `5`.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let s : Negacyclic (ZMod (2 ^ 34)) 2 := Negacyclic.ofCoeffs ![0, 1]
    let a : Negacyclic (ZMod (2 ^ 34)) 2 := Negacyclic.ofCoeffs ![3, 5]
    let rlk := kskEncrypt (d := 2) (q := 2 ^ 34) (ℓ := 34) 1 s (s ^ 2)
      (fun _ => Negacyclic.ofCoeffs ![1, 2]) (fun _ => (5 : ℤ) • (1 : Negacyclic ℤ 2))
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 1]
    let ct := encrypt 5 s a 1 m
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    s ^ 2 ≠ s ∧
    SlotBatching.batchEquiv (by decide : 1 ≤ 1) (2 : ZMod 5) hprim
      (decrypt 5 s (bgvPolyEvalBSGS 1 34 rlk 2 2 witPoly.coeff ct)) 0 ⟨0, by decide⟩ = 4 ∧
    SlotBatching.batchEquiv (by decide : 1 ≤ 1) (2 : ZMod 5) hprim
      (decrypt 5 s (bgvPolyEvalBSGS 1 34 rlk 2 2 witPoly.coeff ct)) 1 ⟨0, by decide⟩ = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsupp : ∀ i, 2 * 2 ^ 2 ≤ i → witPoly.coeff i = 0 := fun i hi => by
    rw [coeff_witPoly]
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega | _ + 8 => rfl
  have hdec : 2 * bgvPolyEvalBSGSNoise (2 ^ 1) 5 1 34 1 7 2 2 witPoly.coeff < 2 ^ 34 := by
    rw [show (witPoly.coeff : ℕ → ℤ) = witCoeffs from funext coeff_witPoly]
    have hval : bgvPolyEvalBSGSNoise (2 ^ 1) 5 1 34 1 7 2 2 witCoeffs = 5649827639 := by decide
    rw [hval]
    norm_num
  have hs_ne : (Negacyclic.ofCoeffs (![0, 1] : Fin 2 → ZMod (2 ^ 34))) ^ 2 ≠
      Negacyclic.ofCoeffs ![0, 1] := fun h =>
    absurd (by simpa only [sq, Negacyclic.coeffs_mul] using congrArg (·.coeffs 0) h) (by decide)
  have hslot : ∀ (s : Negacyclic (ZMod (2 ^ 34)) 2) (a : Negacyclic (ZMod (2 ^ 34)) 2)
      (hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1)) row col,
      SlotBatching.batchEquiv (by decide : 1 ≤ 1) (2 : ZMod 5) hprim
        (decrypt 5 s (bgvPolyEvalBSGS 1 34
          (kskEncrypt (d := 2) (q := 2 ^ 34) (ℓ := 34) 1 s (s ^ 2)
            (fun _ => Negacyclic.ofCoeffs ![1, 2]) (fun _ => (5 : ℤ) • (1 : Negacyclic ℤ 2)))
          2 2 witPoly.coeff (encrypt 5 s a 1 (Negacyclic.ofCoeffs ![2, 1])))) row col =
        witPoly.eval₂ (Int.castRingHom (ZMod 5))
          (SlotBatching.batchEquiv (by decide : 1 ≤ 1) (2 : ZMod 5) hprim
            (Negacyclic.ofCoeffs ![2, 1]) row col) := fun s a hprim row col =>
    batchEquiv_decrypt_bgvPolyEvalBSGS (n := 1) (t := 5) (q := 2 ^ 34)
      (by decide : 1 ≤ 1) (2 : ZMod 5) hprim 1 34 1 7 2 2 witPoly hsupp (fun _ => by norm_num)
      _ _ (fun _ => 1) (fun _ => isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ i => Negacyclic.abs_one_coeffs_le i) _ _
      (fun _ => ⟨_, phase_encrypt 5 _ _ 1 _,
        by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
        fun i => (abs_encrypt_phase_le (B_e := 1) _
          (fun j => Negacyclic.abs_one_coeffs_le j) i).trans (by norm_num)⟩)
      (fun _ => hdec) row col
  have hev : ∀ x : ZMod 5, witPoly.eval₂ (Int.castRingHom (ZMod 5)) x =
      ∑ i ∈ Finset.range 8, (witCoeffs i : ZMod 5) * x ^ i := fun x => by
    rw [← sum_range_zsmul_eq_eval₂ (S := ZMod 5) witPoly x hsupp]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_witPoly, smul_eq_mul]
  intro s a rlk m ct hprim
  refine ⟨hs_ne, ?_, ?_⟩
  · rw [hslot s a hprim 0 ⟨0, by decide⟩, hev, SlotBatching.batchEquiv_apply,
      negacyclicCRTEquiv_apply,
      show (∑ i : Fin (2 ^ 1), (Negacyclic.ofCoeffs (![2, 1] : Fin (2 ^ 1) → ZMod 5)).coeffs i *
        ((2 : ZMod 5) ^ (2 * (SlotBatching.slotIndex 1 0 ⟨0, by decide⟩).val + 1)) ^ i.val) = 4 by
        rw [SlotBatching.slotIndex_val]
        decide]
    decide
  · rw [hslot s a hprim 1 ⟨0, by decide⟩, hev, SlotBatching.batchEquiv_apply,
      negacyclicCRTEquiv_apply,
      show (∑ i : Fin (2 ^ 1), (Negacyclic.ofCoeffs (![2, 1] : Fin (2 ^ 1) → ZMod 5)).coeffs i *
        ((2 : ZMod 5) ^ (2 * (SlotBatching.slotIndex 1 1 ⟨0, by decide⟩).val + 1)) ^ i.val) = 0 by
        rw [SlotBatching.slotIndex_val]
        decide]
    decide

-- Witness 2 (`k = 2, r = 0` linear evaluation with nonzero noise `e = 1` and arbitrary dummy
-- `rlk`): exercises the `2 < k ∨ (0 < k ∧ 0 < r)` guard.
private example :
    ∀ (rlk : KeySwitchKey 2 43 0),
      let s : Negacyclic (ZMod 43) 2 := Negacyclic.ofCoeffs ![0, 1]
      let a : Negacyclic (ZMod 43) 2 := Negacyclic.ofCoeffs ![1, 2]
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 1]
      let ct := encrypt 5 s a 1 m
      let f : Polynomial ℤ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
      decrypt 5 s (bgvPolyEvalBSGS 0 0 rlk 2 0 f.coeff ct) =
        f.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) m := by
  intro rlk
  set f : Polynomial ℤ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
  have hfc : (fun i => f.coeff i) = fun i => match i with | 0 => 1 | 1 => 2 | _ => 0 :=
    funext fun i => by
      match i with
      | 0 => simp [f]
      | 1 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
      | n + 2 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X, show n + 2 ≠ 1 by omega]
  have hdec : 2 * bgvPolyEvalBSGSNoise 2 5 0 0 0 7 2 0 f.coeff < 43 := by
    change 2 * bgvPolyEvalBSGSNoise 2 5 0 0 0 7 2 0 (fun i => f.coeff i) < 43
    rw [hfc]
    decide
  exact bgvPolyEvalBSGS_decrypt_correct 0 0 0 7 2 0 f
    (fun i hi => by
      change (fun j => f.coeff j) i = 0
      rw [hfc]
      match i with | 0 | 1 => omega | _ + 2 => rfl)
    (fun h => by simp at h) _ rlk Fin.elim0 (fun h => by simp at h) (fun h => by simp at h)
    _ _ (fun _ => ⟨_, phase_encrypt 5 _ _ 1 _,
      by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
      fun i => (abs_encrypt_phase_le _ Negacyclic.abs_one_coeffs_le i).trans (by norm_num)⟩)
    (fun _ => hdec)

-- Witness 3 (`k = 0` including `q = 0`, and `k = 1, r = 0` with arbitrary `ct` and `rlk`):
-- exercises the `1 < k * 2 ^ r` guard, `k ≠ 0 →` on `hdec`, and `bgvPolyEvalBSGS_zero`.
private example :
    ∀ (rlk₀ : KeySwitchKey 2 0 0) (ct₀ : Ciphertext 2 0)
      (rlk : KeySwitchKey 2 17 0) (ct : Ciphertext 2 17),
      let s₀ : Negacyclic (ZMod 0) 2 := 0
      let s : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![0, 1]
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 1]
      decrypt 5 s₀ (bgvPolyEvalBSGS 0 0 rlk₀ 0 2 (0 : Polynomial ℤ).coeff ct₀) = 0 ∧
      bgvPolyEvalBSGS 0 0 rlk 0 2 (Polynomial.C (3 : ℤ)).coeff ct = 0 ∧
      decrypt 5 s (bgvPolyEvalBSGS 0 0 rlk 1 0 (Polynomial.C (3 : ℤ)).coeff ct) =
        (Polynomial.C (3 : ℤ)).eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) m := by
  intro rlk₀ ct₀ rlk ct
  have hfc : (fun i => (Polynomial.C (3 : ℤ)).coeff i) = fun i => if i = 0 then 3 else 0 :=
    funext fun i => by rw [Polynomial.coeff_C]
  have hdec : 2 * bgvPolyEvalBSGSNoise 2 5 0 0 0 0 1 0 (Polynomial.C (3 : ℤ)).coeff < 17 := by
    change 2 * bgvPolyEvalBSGSNoise 2 5 0 0 0 0 1 0 (fun i => (Polynomial.C (3 : ℤ)).coeff i) < 17
    rw [hfc]
    decide
  refine ⟨by
      simpa only [Polynomial.eval₂_zero] using
        bgvPolyEvalBSGS_decrypt_correct (t := 5) 0 0 0 0 0 2 (0 : Polynomial ℤ)
          (fun _ _ => rfl) (fun h => by simp at h) _ rlk₀ Fin.elim0
          (fun h => by simp at h) (fun h => by simp at h) ct₀ 0
          (fun h => by simp at h) (fun h => absurd rfl h),
    bgvPolyEvalBSGS_zero 0 0 rlk 2 _ ct,
    bgvPolyEvalBSGS_decrypt_correct 0 0 0 0 1 0 (Polynomial.C (3 : ℤ))
      (fun i hi => by simp [show i ≠ 0 by omega])
      (fun h => by simp at h) _ rlk Fin.elim0 (fun h => by simp at h) (fun h => by simp at h)
      ct _ (fun h => by simp at h) (fun _ => hdec)⟩

end Cslib.Crypto.RLWE.BGV
