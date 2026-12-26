/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Foundations.Data.Polynomial.BSGS
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Defs

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith

/-!
# Homomorphic Baby-Step/Giant-Step Polynomial Evaluation for BFV

Formalizes homomorphic baby-step/giant-step (BSGS) polynomial evaluation over scale-invariant BFV
ciphertexts by instantiating `CslibFrontier/Foundations/Data/Polynomial/BSGS.lean`. The classical
BSGS polynomial decomposition follows [PatersonStockmeyer1973] (§3.2), using balanced binary
giant-step recombination as the variant implemented here; [Brakerski2012] and [FanVercauteren2012]
provide BFV background:

1. **Exact integer-scalar scaling (`bfvScalarMul`, `bfvScalarMul_phase_and_noise_le`)**: multiplies
   a BFV ciphertext encrypting `m` with noise `≤ B` by any integer scalar `c : ℤ`, yielding an
   encryption of `(c : ZMod t) • m` with noise at most `c.natAbs * (B + q % t)` and zero
   relinearization or secret-bound growth.
2. **Homomorphic BSGS evaluation (`bfvPolyEvalBSGS`, `bfvPolyEvalBSGSNoise`,
   `bfvPolyEvalBSGS_phase_and_noise_le`, `bfvPolyEvalBSGS_decrypt_correct`)**: instantiates the
   scheme-agnostic BSGS engine `Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith` and its
   relational invariant `Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith_rel` from
   `CslibFrontier/Foundations/Data/Polynomial/BSGS.lean` for homomorphic BFV evaluation
   (materializing `BFV.mul` and `+` outputs via `RLWE.materializeCiphertext`) and the computable
   worst-case `ℕ` noise bound `bfvPolyEvalBSGSNoise` via `BFV.mulNoise` and `BFV.mul_phaseRel_le`.
   When `k = 0`, evaluation returns `0` immediately without building baby or giant tables; when
   `r = 0` and `k ≠ 0`, it builds only `k - 1` baby-step powers (`x ^ 0, …, x ^ (k - 1)`) and
   evaluates a single chunk without building giant powers or a tree. Consequently, `k = 0`,
   `(k = 1, r = 0)`, and `(k = 2, r = 0)` execute zero calls to `BFV.mul` (and require no
   relinearization key, secret bound, decomposition bound, or positivity hypothesis), while `hph_in`
   is guarded by `1 < k * 2 ^ r →` (at `k = 2, r = 0`, `cs 1 • ct` still reads `ct`; at `k = 0` or
   `k = 1, r = 0`, `ct` is never read). `bfvScalarMul_phase_and_noise_le` and
   `bfvPolyEvalBSGS_phase_and_noise_le` hold for all `t : ℕ` (including `t = 0`).

## Scope

* All results are deterministic evaluation identities and worst-case base-`2 ^ b` gadget `ℓ_∞`
  error-accounting bounds over `Ciphertext d q` and `Negacyclic (ZMod q) d`, built directly on
  `BFV.mul`, `BFV.PhaseRel`, `BFV.decrypt_correct_of_nat_bound`, and the shared `BFV.mulNoise` and
  `BFV.mul_phaseRel_le` from `CslibFrontier/Crypto/Computational/RLWE/BFV.lean`.
* This evaluator does **not** compile into `BFV.circuitSignature`
  (`CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean`): that
  signature has no integer-scalar multiplication gate, whereas plaintext scalar scaling
  `bfvScalarMul` achieves noise `c.natAbs * (B + q % t)` without `BFV.mul`, relinearization, or
  secret-bound growth.
* This module does **not** certify non-scalar multiplication counts or subexpression sharing in
  `Cslib.Circuits` or in an arithmetic-query model. `bfvPolyEvalBSGS` wraps `BFV.mul` and `+` with
  `RLWE.materializeCiphertext` to avoid stacking unmemoized `Negacyclic` coefficient closures
  during direct evaluation, without proving asymptotic runtime certificates.
* `Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith` is `@[expose]` so ordinary `module` callers
  can reduce `bfvPolyEvalBSGSNoise` directly. `bfvScalarMul`, `bfvPolyEvalBSGS`, and
  `bfvPolyEvalBSGSNoise` are purely computable (`0` `noncomputable` definitions in the homomorphic
  path).
* Runtime cost bounds, probabilistic/sub-Gaussian noise analysis, RNS variants, bootstrapping, and
  security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvScalarMul`: BFV plaintext integer-scalar multiplication.
* `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGS`, `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGSNoise`: computable
  homomorphic BFV BSGS evaluator and matching worst-case `ℕ` noise bound.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvScalarMul_phase_and_noise_le`: phase and noise bound
  `c.natAbs * (B + q % t)` for `bfvScalarMul`.
* `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGS_phase_and_noise_le`: phase invariant and noise bound
  `≤ bfvPolyEvalBSGSNoise` for `bfvPolyEvalBSGS`.
* `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGS_decrypt_correct`: exact decryption to
  `f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m`.

## References

[PatersonStockmeyer1973] (§3.2) introduces the classical baby-step/giant-step polynomial
decomposition; this module uses balanced binary giant-step recombination as a variant.
[Brakerski2012] and [FanVercauteren2012] are background references for BFV.

* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM Journal on Computing, vol. 2, no. 1,
  pp. 60--66, 1973.
* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology -- CRYPTO 2012, LNCS 7417, pp. 868--886,
  Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.BSGS

/-! ### 1. BFV Integer-Scalar Plaintext Multiplication -/

/-- BFV plaintext integer-scalar multiplication `(c : ZMod q) • ct`. -/
@[expose] def bfvScalarMul {d q : ℕ} (c : ℤ) (ct : Ciphertext d q) : Ciphertext d q :=
  (c : ZMod q) • ct

/-- Integer-scalar scaling preserves `PhaseRel` modulo `t`: multiplying an encryption of `m` with
noise `≤ B` by `c : ℤ` yields an encryption of `(c : ZMod t) • m` with noise at most
`c.natAbs * (B + q % t)` (zero relinearization and zero secret-bound growth). -/
theorem bfvScalarMul_phase_and_noise_le {d t q B : ℕ}
    (s : Negacyclic (ZMod q) d) (c : ℤ) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t s ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∃ v' : Negacyclic ℤ d,
      PhaseRel t s (bfvScalarMul c ct) (plainLift ((c : ZMod t) • m)) v' ∧
      ∀ i : Fin d, |v'.coeffs i| ≤ (c.natAbs * (B + q % t) : ℕ) := by
  rcases Nat.eq_zero_or_pos t with rfl | htPos
  · refine ⟨c • v, ?_, fun i => ?_⟩
    · simpa [bfvScalarMul, PhaseRel, delta] using phaseRel_smul c hph
    · simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
        abs_mul, Int.abs_eq_natAbs c]
      nlinarith [hv i, Int.natCast_nonneg (q % 0), Int.natCast_nonneg c.natAbs]
  have : NeZero t := ⟨htPos.ne'⟩
  have ht : (0 : ℤ) < t := Int.natCast_pos.mpr htPos
  obtain ⟨w, hw⟩ := exists_quot_of_castPoly_eq t (c • plainLift m) (plainLift ((c : ZMod t) • m))
    (by
      ext i
      simp only [coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Int.cast_mul, coeffs_plainLift, Int.cast_natCast, ZMod.natCast_zmod_val])
  have hwb (i : Fin d) : |w.coeffs i| ≤ (c.natAbs : ℤ) := by
    have htw := quot_coeff_eq hw i
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul] at htw
    have hm_lo := plainLift_nonneg m i
    have hm_hi := plainLift_le m i
    have hr_lo := plainLift_nonneg ((c : ZMod t) • m) i
    have hr_hi := plainLift_le ((c : ZMod t) • m) i
    have hcm_le : |c * (plainLift m).coeffs i| ≤ (c.natAbs : ℤ) * ((t : ℤ) - 1) := by
      rw [abs_mul, Int.abs_eq_natAbs c, abs_of_nonneg hm_lo]
      exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    have hcm_b := abs_le.mp hcm_le
    have htm1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    have hw_hi : w.coeffs i < (c.natAbs : ℤ) + 1 :=
      lt_of_mul_lt_mul_left (by nlinarith) ht.le
    have hw_lo : -((c.natAbs : ℤ) + 1) < w.coeffs i :=
      lt_of_mul_lt_mul_left (by nlinarith) ht.le
    exact abs_le.mpr ⟨by omega, by omega⟩
  let v' : Negacyclic ℤ d := c • v - ((q % t : ℕ) : ℤ) • w
  refine ⟨v', ?_, fun i => ?_⟩
  · rw [bfvScalarMul, PhaseRel]
    have hsmul := phaseRel_smul c hph
    rw [PhaseRel, hw, smul_add, map_add, map_add, castPoly_delta_mul_t] at hsmul
    rw [hsmul]
    simp only [v', map_add, map_sub]
    abel
  · simp only [v', Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_mul, Nat.cast_add]
    have h1 := abs_sub (c * v.coeffs i) (((q % t : ℕ) : ℤ) * w.coeffs i)
    rw [abs_mul, abs_mul, Int.abs_eq_natAbs c, abs_of_nonneg (Int.natCast_nonneg _)] at h1
    nlinarith [hv i, hwb i, Int.natCast_nonneg (q % t), Int.natCast_nonneg c.natAbs]

/-! ### 3. Homomorphic BFV BSGS Evaluation -/

/-- Computable homomorphic BFV BSGS evaluation of the integer polynomial with coefficient function
`cs : ℕ → ℤ` on ciphertext `ct` using baby-step width `k` and giant-step depth `r`, wrapping
`BFV.mul` and `+` with `RLWE.materializeCiphertext`. -/
def bfvPolyEvalBSGS {d q : ℕ} (t b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (k r : ℕ) (cs : ℕ → ℤ) (ct : Ciphertext d q) : Ciphertext d q :=
  polyEvalBSGSWith
    (fun x y => materializeCiphertext (x + y))
    (fun x y => materializeCiphertext (mul t b ℓ rlk x y))
    bfvScalarMul (trivialCt t (0 : Negacyclic ℤ d))
    (trivialCt t (plainLift (1 : Negacyclic (ZMod t) d)))
    k r cs ct

/-- Evaluating `bfvPolyEvalBSGS` at baby-step width `k = 0` immediately returns `trivialCt t 0`. -/
@[simp]
theorem bfvPolyEvalBSGS_zero {d q : ℕ} (t b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (r : ℕ) (cs : ℕ → ℤ) (ct : Ciphertext d q) :
    bfvPolyEvalBSGS t b ℓ rlk 0 r cs ct = trivialCt t 0 := by
  simp [bfvPolyEvalBSGS, polyEvalBSGSWith]

/-- Computable worst-case `ℕ` noise bound matching `bfvPolyEvalBSGS` node-for-node by
instantiating `polyEvalBSGSWith` with `BFV.mulNoise`. -/
@[expose] def bfvPolyEvalBSGSNoise (d t q b ℓ B_ksk B_s B_in k r : ℕ) (cs : ℕ → ℤ) : ℕ :=
  polyEvalBSGSWith
    (fun B₁ B₂ => B₁ + B₂ + q % t)
    (mulNoise d t q b ℓ B_ksk B_s)
    (fun c B => c.natAbs * (B + q % t))
    0 0 k r cs B_in

private theorem phaseRel_add_le {d t q B₁ B₂ : ℕ} (s : Negacyclic (ZMod q) d)
    {ct₁ ct₂ : Ciphertext d q} {m₁ m₂ : Negacyclic (ZMod t) d}
    (h₁ : ∃ v₁, PhaseRel t s ct₁ (plainLift m₁) v₁ ∧ ∀ i, |v₁.coeffs i| ≤ B₁)
    (h₂ : ∃ v₂, PhaseRel t s ct₂ (plainLift m₂) v₂ ∧ ∀ i, |v₂.coeffs i| ≤ B₂) :
    ∃ v, PhaseRel t s (ct₁ + ct₂) (plainLift (m₁ + m₂)) v ∧
      ∀ i, |v.coeffs i| ≤ (B₁ + B₂ + q % t : ℕ) := by
  obtain ⟨v₁, hph₁, hv₁⟩ := h₁
  obtain ⟨v₂, hph₂, hv₂⟩ := h₂
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨v₁ + v₂, ?_, fun i => ?_⟩
    · simpa [PhaseRel, Ciphertext.phase_add, delta, map_add] using congrArg₂ (· + ·) hph₁ hph₂
    · simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
      linarith [abs_add_le (v₁.coeffs i) (v₂.coeffs i), hv₁ i, hv₂ i, Int.natCast_nonneg (q % 0)]
  have : NeZero t := ⟨ht.ne'⟩
  exact ⟨_, phase_add_noise_le s ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂⟩

/-- Phase invariant and worst-case `ℕ` noise bound for homomorphic BFV BSGS evaluation (for all
`t : ℕ`, including `t = 0`): `hq_pos`, `hq_decomp`, `hs`, `hrlk`, and `he` are guarded by
`2 < k ∨ (0 < k ∧ 0 < r) →`, while `hph_in` is guarded by `1 < k * 2 ^ r →`. -/
theorem bfvPolyEvalBSGS_phase_and_noise_le {d t q : ℕ}
    (b ℓ B_ksk B_s B_in k r : ℕ) (cs : ℕ → ℤ)
    (hq_pos : 2 < k ∨ (0 < k ∧ 0 < r) → 0 < q)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      PhaseRel t (castPoly s) ct (plainLift m) v_in ∧ ∀ i : Fin d, |v_in.coeffs i| ≤ B_in) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvPolyEvalBSGS t b ℓ rlk k r cs ct)
        (plainLift (∑ idx ∈ Finset.range (k * 2 ^ r), (cs idx : ZMod t) • m ^ idx)) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s B_in k r cs := by
  let P (a : Negacyclic (ZMod t) d) (c : Ciphertext d q) (B : ℕ) :=
    ∃ v, PhaseRel t (castPoly s) c (plainLift a) v ∧ ∀ i : Fin d, |v.coeffs i| ≤ B
  have hz : ∀ (c : ℤ) (a : Negacyclic (ZMod t) d), c • a = (c : ZMod t) • a := fun c a =>
    (Int.cast_smul_eq_zsmul (ZMod t) c a).symm
  rw [← (Finset.sum_congr rfl fun idx _ => hz (cs idx) (m ^ idx) :
    (∑ idx ∈ Finset.range (k * 2 ^ r), cs idx • m ^ idx) = _)]
  exact polyEvalBSGSWith_rel (P := P)
    (fun x y => materializeCiphertext (x + y))
    (fun x y => materializeCiphertext (mul t b ℓ rlk x y))
    bfvScalarMul (trivialCt t 0) (trivialCt t (plainLift 1))
    (fun B₁ B₂ => B₁ + B₂ + q % t) (mulNoise d t q b ℓ B_ksk B_s)
    (fun c B => c.natAbs * (B + q % t)) 0 0 k r cs m ct B_in
    ⟨0, by simpa only [plainLift_zero] using phaseRel_trivialCt 0, fun _ => by simp⟩
    (fun _ => ⟨0, phaseRel_trivialCt (plainLift 1), fun _ => by simp⟩)
    hph_in
    (fun _ _ _ _ _ _ _ h₁ h₂ => (materializeCiphertext_eq _).symm ▸ phaseRel_add_le _ h₁ h₂)
    (fun _ c _ _ _ _ ⟨v, hp, hv⟩ => by
      rw [hz]
      exact bfvScalarMul_phase_and_noise_le _ c _ _ v hp hv)
    (fun hm _ _ _ _ _ _ h₁ h₂ => by
      have : NeZero q := ⟨(hq_pos hm).ne'⟩
      rw [materializeCiphertext_eq]
      exact mul_phaseRel_le b ℓ B_ksk B_s _ _ (hq_decomp hm) s (hs hm) rlk e_rlk (hrlk hm)
        (he hm) h₁ h₂)

/-- Decryption correctness of homomorphic BFV BSGS evaluation for any `f : Polynomial ℤ` supported
below `k * 2 ^ r`: `hq_decomp`, `hs`, `hrlk`, and `he` are guarded by
`2 < k ∨ (0 < k ∧ 0 < r) →`, while `hph_in` is guarded by `1 < k * 2 ^ r →`. -/
theorem bfvPolyEvalBSGS_decrypt_correct {d t q : ℕ} [NeZero t]
    (b ℓ B_ksk B_s B_in k r : ℕ) (f : Polynomial ℤ)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      PhaseRel t (castPoly s) ct (plainLift m) v_in ∧ ∀ i : Fin d, |v_in.coeffs i| ≤ B_in)
    (hdec : 2 * (t * bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s B_in k r f.coeff +
      (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvPolyEvalBSGS t b ℓ rlk k r f.coeff ct) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  have hq_pos : 0 < q := by omega
  obtain ⟨v, hph, hv⟩ := bfvPolyEvalBSGS_phase_and_noise_le b ℓ B_ksk B_s B_in k r f.coeff
    (fun _ => hq_pos) hq_decomp s hs rlk e_rlk hrlk he ct m hph_in
  rw [← sum_range_zsmul_eq_eval₂ (S := ZMod t) f m hsupp]
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ v hph hv hdec

/-! ### 4. Concrete Non-Degenerate Witnesses -/

private def witBSGSCoeffs : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => -1
  | 3 => 1
  | 4 => 1
  | 5 => -1
  | 6 => 1
  | 7 => 1
  | _ => 0

private noncomputable def witBSGSPoly : Polynomial ℤ :=
  ∑ i ∈ Finset.range 8, Polynomial.monomial i (witBSGSCoeffs i)

private theorem coeff_witBSGSPoly (i : ℕ) : witBSGSPoly.coeff i = witBSGSCoeffs i := by
  simp only [witBSGSPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [witBSGSCoeffs]
  | n + 8 => simp [witBSGSCoeffs, show ¬ n + 8 < 8 by omega]

private theorem witBSGS_mulN_le {B₁ B₂ : ℕ} (h₁ : B₁ ≤ 6000) (h₂ : B₂ ≤ 6000) :
    mulNoise 2 3 3145729 1 22 1 1 B₁ B₂ ≤ 16 * (B₁ + B₂) + 144 := by
  have htnb : tensorNoiseBound 2 3 3145729 1 B₁ B₂ ≤ (16 * (B₁ + B₂) + 100 : ℕ) := by
    simp only [tensorNoiseBound, scaledProdNoiseBound]
    cast_nlinarith [h₁, h₂]
  have hfl := Nat.floor_le_of_le htnb
  dsimp only [mulNoise]
  omega

private theorem witBSGS_s_bd (i : Fin 2) :
    |(Negacyclic.ofCoeffs (![0, 1] : Fin 2 → ℤ)).coeffs i| ≤ (1 : ℕ) := by
  fin_cases i <;> decide

-- W1: Non-degenerate degree-7 homomorphic evaluation (`k = 2, r = 2`, depth 3) at `d = 2, t = 3,
-- q = 3145729` (`q % t = 1`), `b = 1, ℓ = 22`, secret `s = ![0, 1]` (`s ^ 2 = -1 ≠ s`), mask
-- `a = ![2048, 4096]` (all tensor `c₂` terms nonzero), input noise `v = 1`, and RLK built via
-- `RLWE.kskEncrypt` / `RLWE.isKSK_kskEncrypt` with mask `![1, 2]` and error `1`, decrypting to `X`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
    let a : Negacyclic (ZMod 3145729) 2 := Negacyclic.ofCoeffs ![2048, 4096]
    let rlk := kskEncrypt (d := 2) (q := 3145729) (ℓ := 22) 1 (castPoly s) ((castPoly s) ^ 2)
      (fun _ => Negacyclic.ofCoeffs ![1, 2]) (fun _ => 1)
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ct := encrypt 3 (castPoly s) a 1 m
    let out := witBSGSPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) m
    s ^ 2 ≠ s ∧
    decrypt 3 (castPoly s) (bfvPolyEvalBSGS 3 1 22 rlk 2 2 witBSGSPoly.coeff ct) = out ∧
    out = Negacyclic.ofCoeffs ![0, 1] ∧
    out ≠ 0 := by
  have hb2 : mulNoise 2 3 3145729 1 22 1 1 1 1 ≤ 176 :=
    (witBSGS_mulN_le (by decide) (by decide)).trans (by decide)
  have hg1 : mulNoise 2 3 3145729 1 22 1 1 (mulNoise 2 3 3145729 1 22 1 1 1 1)
      (mulNoise 2 3 3145729 1 22 1 1 1 1) ≤ 5776 :=
    (witBSGS_mulN_le (hb2.trans (by decide)) (hb2.trans (by decide))).trans (by omega)
  have hsupp : ∀ i, 2 * 2 ^ 2 ≤ i → witBSGSPoly.coeff i = 0 := fun i hi => by
    rw [coeff_witBSGSPoly]
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega | _ + 8 => rfl
  have hdec : 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 1 22 1 1 1 2 2 witBSGSPoly.coeff +
      (3145729 % 3) * (3 - 1)) < 3145729 := by
    change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 1 22 1 1 1 2 2 (fun i => witBSGSPoly.coeff i) +
      (3145729 % 3) * (3 - 1)) < 3145729
    have hval : ∀ (mn : ℕ → ℕ → ℕ),
        polyEvalBSGSWith (fun B₁ B₂ => B₁ + B₂ + 1) mn (fun c B => c.natAbs * (B + 1))
          0 0 2 2 witBSGSCoeffs 1 =
        let b2 := mn 1 1
        let g1 := mn b2 b2
        (7 + mn b2 5 + 1) + mn g1 (5 + mn b2 5 + 1) + 1 := fun _ => rfl
    rw [funext coeff_witBSGSPoly, bfvPolyEvalBSGSNoise, show 3145729 % 3 = 1 by decide, hval]
    have hlo : mulNoise 2 3 3145729 1 22 1 1 (mulNoise 2 3 3145729 1 22 1 1 1 1) 5 ≤ 3040 :=
      (witBSGS_mulN_le (hb2.trans (by decide)) (B₂ := 5) (by decide)).trans (by omega)
    have htop := witBSGS_mulN_le (hg1.trans (by decide))
      (B₂ := 5 + mulNoise 2 3 3145729 1 22 1 1 (mulNoise 2 3 3145729 1 22 1 1 1 1) 5 + 1) (by omega)
    norm_num
    omega
  have hs_ne : (Negacyclic.ofCoeffs (![0, 1] : Fin 2 → ℤ)) ^ 2 ≠ Negacyclic.ofCoeffs ![0, 1] :=
    fun h => absurd (by simpa only [sq, Negacyclic.coeffs_mul] using congrArg (·.coeffs 0) h)
      (by decide)
  have hout : witBSGSPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2))
      (Negacyclic.ofCoeffs ![1, 2]) = Negacyclic.ofCoeffs ![0, 1] := by
    rw [← sum_range_zsmul_eq_eval₂ (S := ZMod 3) witBSGSPoly _ hsupp]
    ext i
    simp only [coeff_witBSGSPoly, witBSGSCoeffs, pow_zero, pow_succ]
    fin_cases i <;> decide
  refine ⟨hs_ne, bfvPolyEvalBSGS_decrypt_correct 1 22 1 1 1 2 2 witBSGSPoly hsupp
    (fun _ => by decide) (Negacyclic.ofCoeffs ![0, 1]) (fun _ => witBSGS_s_bd) _ (fun _ => 1)
    (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => Negacyclic.abs_one_coeffs_le)
    _ _ (fun _ => ⟨1, phase_encrypt 3 _ _ 1 _, Negacyclic.abs_one_coeffs_le⟩) hdec, hout,
    fun h0 => absurd (congrArg (·.coeffs 1) (hout.symm.trans h0)) (by decide)⟩

-- W2: Zero-relinearization-key and unguarded-input boundary at `k = 1, r = 0`: evaluates nonzero
-- constant polynomial `2` even with an arbitrary dummy `rlk` and unverified `hq_decomp`, `hs`,
-- `hrlk`, `he`, and `hph_in`.
private example :
    ∀ (rlk : KeySwitchKey 2 3145729 0),
      let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
      let a : Negacyclic (ZMod 3145729) 2 := Negacyclic.ofCoeffs ![2048, 4096]
      let ct := encrypt 3 (castPoly s) a 1 (Negacyclic.ofCoeffs ![2, 1])
      let out := (Polynomial.C (2 : ℤ)).eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2))
        (Negacyclic.ofCoeffs ![2, 1])
      decrypt 3 (castPoly s) (bfvPolyEvalBSGS 3 0 0 rlk 1 0 (Polynomial.C (2 : ℤ)).coeff ct) =
        out ∧
      out = Negacyclic.ofCoeffs ![2, 0] ∧
      out ≠ 0 := by
  intro rlk
  have hdec : 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 0 0 0 0 0 1 0
      (Polynomial.C (2 : ℤ)).coeff + (3145729 % 3) * (3 - 1)) < 3145729 := by
    have hcoeff : (fun i => (Polynomial.C (2 : ℤ)).coeff i) = fun i => if i = 0 then 2 else 0 :=
      funext fun i => by rw [Polynomial.coeff_C]
    change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 0 0 0 0 0 1 0
      (fun i => (Polynomial.C (2 : ℤ)).coeff i) + (3145729 % 3) * (3 - 1)) < 3145729
    rw [hcoeff]
    decide
  have hout : (Polynomial.C (2 : ℤ)).eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2))
      (Negacyclic.ofCoeffs ![2, 1]) = Negacyclic.ofCoeffs ![2, 0] := by
    ext i
    rw [Polynomial.eval₂_C]
    fin_cases i <;> decide
  refine ⟨bfvPolyEvalBSGS_decrypt_correct 0 0 0 0 0 1 0 (Polynomial.C (2 : ℤ))
    (fun i hi => by
      have hi0 : i ≠ 0 := by omega
      simp only [Polynomial.coeff_C, hi0, ↓reduceIte])
    (fun h => by simp at h) (Negacyclic.ofCoeffs ![0, 1]) (fun h => by simp at h)
    rlk Fin.elim0 (fun h => by simp at h) (fun h => by simp at h) _ _
    (fun h => by simp at h) hdec, hout, ?_⟩
  rw [hout]
  intro h0
  have h0' := congrArg (fun p => p.coeffs 0) h0
  exact absurd h0' (by decide)

-- W3: Pure baby-step mode (`r = 0, k = 3`) evaluating `1 + X + 2 * X ^ 2` at `m = ![1, 1]` with
-- `s = ![0, 1]`, `a = ![2048, 4096]`, RLK mask `![1, 2]`, and error `1`, decrypting to `![2, 2]`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
    let a : Negacyclic (ZMod 3145729) 2 := Negacyclic.ofCoeffs ![2048, 4096]
    let rlk := kskEncrypt (d := 2) (q := 3145729) (ℓ := 22) 1 (castPoly s) ((castPoly s) ^ 2)
      (fun _ => Negacyclic.ofCoeffs ![1, 2]) (fun _ => 1)
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let ct := encrypt 3 (castPoly s) a 1 m
    let f : Polynomial ℤ := Polynomial.C 1 + Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2
    let out := f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) m
    decrypt 3 (castPoly s) (bfvPolyEvalBSGS 3 1 22 rlk 3 0 f.coeff ct) = out ∧
    out = Negacyclic.ofCoeffs ![2, 2] ∧
    out ≠ 0 := by
  set f : Polynomial ℤ := Polynomial.C 1 + Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2
  have hfc : (fun i => f.coeff i) = fun i => match i with | 0 => 1 | 1 => 1 | 2 => 2 | _ => 0 :=
    funext fun i => by
      match i with
      | 0 => simp [f]
      | 1 => simp [f, Polynomial.coeff_one]
      | 2 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      | n + 3 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
          show n + 3 ≠ 1 by omega, show n + 3 ≠ 2 by omega]
  have hdec : 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 1 22 1 1 1 3 0 f.coeff +
      (3145729 % 3) * (3 - 1)) < 3145729 := by
    change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 1 22 1 1 1 3 0 (fun i => f.coeff i) +
      (3145729 % 3) * (3 - 1)) < 3145729
    have hval : ∀ (mn : ℕ → ℕ → ℕ),
        polyEvalBSGSWith (fun B₁ B₂ => B₁ + B₂ + 1) mn (fun c B => c.natAbs * (B + 1))
          0 0 3 0 (fun i => match i with | 0 => (1 : ℤ) | 1 => 1 | 2 => 2 | _ => 0) 1 =
        0 + 1 * (0 + 1) + 1 + 1 * (1 + 1) + 1 + 2 * (mn 1 1 + 1) + 1 := fun _ => rfl
    rw [hfc, bfvPolyEvalBSGSNoise, show 3145729 % 3 = 1 by decide, hval]
    have hb2 := witBSGS_mulN_le (B₁ := 1) (B₂ := 1) (by decide) (by decide)
    norm_num
    omega
  have hout : f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) (Negacyclic.ofCoeffs ![1, 1]) =
      Negacyclic.ofCoeffs ![2, 2] := by
    ext i
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_X_pow]
    simp only [eq_intCast, Negacyclic.coeffs_add, Negacyclic.coeffs_mul, Pi.add_apply, sq]
    fin_cases i <;> decide
  refine ⟨bfvPolyEvalBSGS_decrypt_correct 1 22 1 1 1 3 0 f
    (fun i hi => by
      change (fun j => f.coeff j) i = 0
      rw [hfc]
      match i with | 0 | 1 | 2 => omega | _ + 3 => rfl)
    (fun _ => by decide) (Negacyclic.ofCoeffs ![0, 1]) (fun _ => witBSGS_s_bd) _ (fun _ => 1)
    (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => Negacyclic.abs_one_coeffs_le)
    _ _ (fun _ => ⟨1, phase_encrypt 3 _ _ 1 _, Negacyclic.abs_one_coeffs_le⟩) hdec, hout,
    fun h0 => absurd (congrArg (·.coeffs 0) (hout.symm.trans h0)) (by decide)⟩

-- W4: Linear baby-step boundary (`k = 2, r = 0, b = 0, ℓ = 0`) plus zero-width shortcut (`k = 0,
-- r = 2` returning `trivialCt 3 0` by `rfl`): evaluates `1 + 2 * X` at `m = ![2, 1]` with arbitrary
-- dummy `rlk` and unverified `hq_decomp`, `hs`, `hrlk`, and `he`.
private example :
    ∀ (rlk : KeySwitchKey 2 3145729 0),
      let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
      let a : Negacyclic (ZMod 3145729) 2 := Negacyclic.ofCoeffs ![2048, 4096]
      let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
      let ct := encrypt 3 (castPoly s) a 1 m
      let f : Polynomial ℤ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
      let out := f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) m
      decrypt 3 (castPoly s) (bfvPolyEvalBSGS 3 0 0 rlk 2 0 f.coeff ct) = out ∧
      bfvPolyEvalBSGS 3 0 0 rlk 0 2 f.coeff ct = trivialCt 3 0 ∧
      out = Negacyclic.ofCoeffs ![2, 2] ∧
      out ≠ 0 := by
  intro rlk
  set f : Polynomial ℤ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
  have hfc : (fun i => f.coeff i) = fun i => match i with | 0 => 1 | 1 => 2 | _ => 0 :=
    funext fun i => by
      match i with
      | 0 => simp [f]
      | 1 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
      | n + 2 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X, show n + 2 ≠ 1 by omega]
  have hdec : 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 0 0 0 0 1 2 0 f.coeff +
      (3145729 % 3) * (3 - 1)) < 3145729 := by
    change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 0 0 0 0 1 2 0 (fun i => f.coeff i) +
      (3145729 % 3) * (3 - 1)) < 3145729
    rw [hfc]
    decide
  have hout : f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) (Negacyclic.ofCoeffs ![2, 1]) =
      Negacyclic.ofCoeffs ![2, 2] := by
    ext i
    rw [show f = Polynomial.C (1 : ℤ) + Polynomial.C (2 : ℤ) * Polynomial.X from rfl,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      Polynomial.eval₂_X, map_one, map_ofNat,
      show (2 : Negacyclic (ZMod 3) 2) = 1 + 1 from one_add_one_eq_two.symm]
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_mul, Negacyclic.coeffs_one, Pi.add_apply]
    fin_cases i <;> decide
  refine ⟨bfvPolyEvalBSGS_decrypt_correct 0 0 0 0 1 2 0 f
    (fun i hi => by
      change (fun j => f.coeff j) i = 0
      rw [hfc]
      match i with | 0 | 1 => omega | _ + 2 => rfl)
    (fun h => by simp at h) (Negacyclic.ofCoeffs ![0, 1]) (fun h => by simp at h)
    rlk Fin.elim0 (fun h => by simp at h) (fun h => by simp at h)
    _ _ (fun _ => ⟨1, phase_encrypt 3 _ _ 1 _, Negacyclic.abs_one_coeffs_le⟩) hdec, rfl, hout,
    fun h0 => absurd (congrArg (·.coeffs 0) (hout.symm.trans h0)) (by decide)⟩

end Cslib.Crypto.RLWE.BFV
