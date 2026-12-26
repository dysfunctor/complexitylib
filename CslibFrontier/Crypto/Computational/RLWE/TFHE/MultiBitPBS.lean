/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Bit TFHE Blind Rotation and Programmable Bootstrapping

Formalizes multi-bit TFHE blind rotation and programmable bootstrapping over
`Negacyclic (ZMod q) d` directly on top of `LWECiphertext (k * β) q`, `binarySecret`, `IsRGSW`,
`rgswExternalProduct`, `testPoly`, `sampleExtract`, `lweKeySwitch`, and `lweModSwitch` from
`CslibFrontier.Crypto.Computational.RLWE.TFHE` and
`CslibFrontier.Crypto.Computational.RLWE.RGSW` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Bit-group partitioning and indicator key-bundle** (`IsMultiBitBootKey`, `keyBundle`,
   `isRGSW_keyBundle`): partitions an `LWECiphertext (k * β) q` secret `s_in` and mask `a` into
   `k` groups of `β` bits via `Cslib.BitString.block` (reused from
   `CslibFrontier.Foundations.Data.BitString.Block`). As a one-hot indicator variant of multi-bit
   bootstrapping, for each group `g`, a bootstrapping key stores `2 ^ β` RGSW encryptions of the
   indicator polynomials `if BitString.block s_in g = v then 1 else 0`. Summing
   `X^{a_g ⬝ᵥ binarySecret (2 * d) v} * bk g v` over `v : Fin β → Bool` (materializing every mask
   and body ciphertext via `RLWE.materializeCiphertext`) yields a valid RGSW encryption of
   `X^{a_g ⬝ᵥ binarySecret (2 * d) (BitString.block s_in g)}` with additive integer error at most
   `2 ^ β * B_rgsw`.
2. **Multi-bit blind rotation** (`multiBitBlindRotateAcc`, `multiBitBlindRotate`,
   `phase_multiBitBlindRotateAcc`, `phase_multiBitBlindRotate`,
   `phase_multiBitBlindRotate_testPoly_coeff0`): rotates the initial accumulator by `X^{-b}` and
   performs `k` outer fold steps of materialized `rgswExternalProduct` (reusing
   `TFHE.phase_blindRotateAccWith`), achieving additive noise at most
   `B_init + k * (2 * ℓ * d * (2 ^ b_g - 1) * (2 ^ β * B_rgsw))`.
3. **End-to-end multi-bit PBS** (`multiBitPBS`, `phase_multiBitPBS`, `multiBitPBS_correct`,
   `multiBitPBS_correct_of_scaled`, `multiBitPBS_decode_correct`): composes `lweModSwitch (2 * d)`,
   `multiBitBlindRotate`, `sampleExtract`, and `lweKeySwitch` into a refreshed
   `LWECiphertext (k * β) q` of `f m` with input-independent worst-case noise
   `pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks`, and proves exact
   `ZMod.modulusSwitch p` decoding under the output noise budget.

## Scope

* All bounds are deterministic algebraic phase identities and worst-case base-`2^b` gadget `ℓ_∞`
  noise bounds; the `2 ^ β` one-hot indicator key-bundle is an indicator-basis variant, and `k`
  counts outer fold steps (not a runtime certificate). No computational security reductions
  (RLWE / circular security), Gaussian noise variance analysis, FFT/NTT arithmetic, or parallel
  threading are formalized.
* `phase_multiBitBlindRotateAcc` and `phase_multiBitBlindRotate` require neither `[NeZero d]` nor
  `[NeZero q]`: modulus positivity (`0 < q`) and gadget coverage (`q ≤ 2 ^ (ℓ * b_g)`) are both
  guarded by `k ≠ 0 → d ≠ 0 →`. `phase_multiBitPBS`, `multiBitPBS_correct`, and
  `multiBitPBS_correct_of_scaled` keep `hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g)` (under `[NeZero d]`),
  while `lweModSwitch` and `lweKeySwitch` are total without `[NeZero q]` (which is required by
  `phase_lweModSwitch_error_le` and `phase_lweKeySwitch`, plus
  `phase_multiBitBlindRotate_testPoly_coeff0` for `k ≠ 0`). `multiBitPBS_decode_correct` derives
  `[NeZero q]` internally from the strict output budget inequality.
* `keyBundle`, `multiBitBlindRotateAcc`, `multiBitBlindRotate`, and `multiBitPBS` are kept
  unexposed (matching `rgswEncrypt`, `blindRotate`, and `pbs`) with public defining/projection
  lemmas `keyBundle_maskPart`, `keyBundle_bodyPart`, `multiBitBlindRotateAcc_eq`,
  `multiBitBlindRotate_eq`, and `multiBitPBS_eq`. `IsMultiBitBootKey` is marked `@[expose]` so
  ordinary `module` clients can state and unfold key validity directly; PBS noise bounds reuse
  `TFHE.pbsNoiseBound` directly. Secret/mask grouping reuses `Cslib.BitString.block` directly
  without introducing wrapper aliases, and group inner products are written directly as
  `a_g ⬝ᵥ binarySecret (2 * d) v`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.IsMultiBitBootKey`, `Cslib.Crypto.RLWE.TFHE.keyBundle`: indicator
  multi-bit bootstrapping-key predicate (`2 ^ β` RGSW ciphertexts per group) and materialized
  monomial-weighted RGSW key-bundle.
* `Cslib.Crypto.RLWE.TFHE.multiBitBlindRotateAcc`, `Cslib.Crypto.RLWE.TFHE.multiBitBlindRotate`:
  `k`-step materialized multi-bit blind rotation.
* `Cslib.Crypto.RLWE.TFHE.multiBitPBS`: end-to-end multi-bit programmable bootstrapping on
  `LWECiphertext (k * β) q` (bounded by `TFHE.pbsNoiseBound`).

## Main results

* `Cslib.Crypto.RLWE.TFHE.isRGSW_keyBundle`: `keyBundle (bk g) a_g` is a valid RGSW encryption of
  `negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) (BitString.block s_in g)).val` with noise
  `≤ 2 ^ β * B_rgsw`.
* `Cslib.Crypto.RLWE.TFHE.phase_multiBitBlindRotateAcc`,
  `Cslib.Crypto.RLWE.TFHE.phase_multiBitBlindRotate`,
  `Cslib.Crypto.RLWE.TFHE.phase_multiBitBlindRotate_testPoly_coeff0`: `k`-step multi-bit blind
  rotation phase identities and additive noise bounds.
* `Cslib.Crypto.RLWE.TFHE.phase_multiBitPBS`, `Cslib.Crypto.RLWE.TFHE.multiBitPBS_correct`,
  `Cslib.Crypto.RLWE.TFHE.multiBitPBS_correct_of_scaled`,
  `Cslib.Crypto.RLWE.TFHE.multiBitPBS_decode_correct`: raw phase link, input-independent
  noise correctness, scaled-input specialization, and exact `ZMod.modulusSwitch p` decoding.

## References

Background references only; these two entries cover TFHE bootstrapping and GSW/RGSW external
products rather than the `2 ^ β` one-hot indicator-key variant formalized here.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators _root_.Matrix

/-! ### 1. Bit-Group Partitioning and Indicator Key-Bundle -/

/-- Validity predicate for a multi-bit TFHE bootstrapping key: for each group `g : Fin k` and each
`β`-bit pattern `v : Fin β → Bool`, `bk g v` is a base-`2^b_g` RGSW encryption of the indicator
`if BitString.block s_in g = v then 1 else 0` under RLWE secret `S` with errors
`(e₀ g v, e₁ g v)`. -/
@[expose] def IsMultiBitBootKey {d q ℓ k β : ℕ} (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k * β) → Bool)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ (g : Fin k) (v : Fin β → Bool),
    IsRGSW b_g S (if BitString.block s_in g = v then 1 else 0) (bk g v) (e₀ g v) (e₁ g v)

/-- Monomial-weighted key-bundle for a single group: sums
`negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * bk_g v` over all `v : Fin β → Bool`,
materializing every resulting RLWE ciphertext via `RLWE.materializeCiphertext`. -/
def keyBundle {d q ℓ β : ℕ} (bk_g : (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (a_g : Fin β → ZMod (2 * d)) : RGSWCiphertext d q ℓ where
  maskPart j := materializeCiphertext
    ⟨∑ v : Fin β → Bool,
      negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * ((bk_g v).maskPart j).mask,
     ∑ v : Fin β → Bool,
      negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * ((bk_g v).maskPart j).body⟩
  bodyPart j := materializeCiphertext
    ⟨∑ v : Fin β → Bool,
      negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * ((bk_g v).bodyPart j).mask,
     ∑ v : Fin β → Bool,
      negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * ((bk_g v).bodyPart j).body⟩

/-- Mask-part projection of `keyBundle`. -/
theorem keyBundle_maskPart {d q ℓ β : ℕ} (bk_g : (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (a_g : Fin β → ZMod (2 * d)) (j : Fin ℓ) :
    (keyBundle bk_g a_g).maskPart j = materializeCiphertext
      ⟨∑ v : Fin β → Bool,
        negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * ((bk_g v).maskPart j).mask,
       ∑ v : Fin β → Bool,
        negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * ((bk_g v).maskPart j).body⟩ := by
  rfl

/-- Body-part projection of `keyBundle`. -/
theorem keyBundle_bodyPart {d q ℓ β : ℕ} (bk_g : (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (a_g : Fin β → ZMod (2 * d)) (j : Fin ℓ) :
    (keyBundle bk_g a_g).bodyPart j = materializeCiphertext
      ⟨∑ v : Fin β → Bool,
        negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * ((bk_g v).bodyPart j).mask,
       ∑ v : Fin β → Bool,
        negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * ((bk_g v).bodyPart j).body⟩ := by
  rfl

private def bundleNoise {d β : ℕ} (a_g : Fin β → ZMod (2 * d))
    (e : (Fin β → Bool) → Negacyclic ℤ d) : Negacyclic ℤ d :=
  ∑ v : Fin β → Bool, negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * e v

private theorem abs_bundleNoise_le {d β : ℕ} (B_rgsw : ℕ) (a_g : Fin β → ZMod (2 * d))
    (e : (Fin β → Bool) → Negacyclic ℤ d) (he : ∀ v i, |(e v).coeffs i| ≤ B_rgsw) (i : Fin d) :
    |(bundleNoise a_g e).coeffs i| ≤ (2 ^ β * B_rgsw : ℕ) := by
  rw [bundleNoise, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun v _ => abs_negacyclicMonomial_mul_le _ (he v) i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem phase_bundlePart {d q β : ℕ} (S payload : Negacyclic (ZMod q) d)
    (a_g : Fin β → ZMod (2 * d)) (s_g : Fin β → Bool) (c : ZMod q)
    (cts : (Fin β → Bool) → Ciphertext d q) (e : (Fin β → Bool) → Negacyclic ℤ d)
    (hph : ∀ v, (cts v).phase S =
      c • (if s_g = v then payload else 0) + castPoly (e v)) :
    (materializeCiphertext
      ⟨∑ v : Fin β → Bool, negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * (cts v).mask,
       ∑ v : Fin β → Bool,
        negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * (cts v).body⟩).phase S =
      c • (negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) s_g).val * payload) +
        castPoly (bundleNoise a_g e) := by
  rw [materializeCiphertext_eq, Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hterm v : negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * (cts v).body -
      negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * (cts v).mask * S =
      (if s_g = v then c • (negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * payload)
        else 0) +
        castPoly (negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * e v) := by
    rw [mul_assoc, ← mul_sub, ← Ciphertext.phase, hph v, mul_add, map_mul,
      mapPoly_negacyclicMonomial]
    congr 1
    split_ifs <;> simp
  simp only [hterm, Finset.sum_add_distrib, ← map_sum, bundleNoise]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Key-bundle correctness (`isRGSW_keyBundle`): summing the `2 ^ β` indicator RGSW keys weighted by
`X^{a_g ⬝ᵥ binarySecret (2 * d) v}` yields a valid RGSW encryption of
`X^{a_g ⬝ᵥ binarySecret (2 * d) s_g}` with integer error coefficients bounded in magnitude by
`2 ^ β * B_rgsw`. -/
theorem isRGSW_keyBundle {d q ℓ β : ℕ} (b_g B_rgsw : ℕ)
    (S : Negacyclic (ZMod q) d) (s_g : Fin β → Bool)
    (bk_g : (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d)
    (hbk : ∀ v, IsRGSW b_g S (if s_g = v then 1 else 0) (bk_g v) (e₀ v) (e₁ v))
    (he₀ : ∀ v j i, |(e₀ v j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ v j i, |(e₁ v j).coeffs i| ≤ B_rgsw)
    (a_g : Fin β → ZMod (2 * d)) :
    ∃ e₀' e₁' : Fin ℓ → Negacyclic ℤ d,
      IsRGSW b_g S (negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) s_g).val) (keyBundle bk_g a_g)
        e₀' e₁' ∧
      (∀ j i, |(e₀' j).coeffs i| ≤ (2 ^ β * B_rgsw : ℕ)) ∧
      (∀ j i, |(e₁' j).coeffs i| ≤ (2 ^ β * B_rgsw : ℕ)) := by
  refine ⟨fun j => bundleNoise a_g (fun v => e₀ v j),
    fun j => bundleNoise a_g (fun v => e₁ v j), ⟨fun j => ?_, fun j => ?_⟩,
    fun j => abs_bundleNoise_le B_rgsw a_g _ (fun v => he₀ v j),
    fun j => abs_bundleNoise_le B_rgsw a_g _ (fun v => he₁ v j)⟩
  · have h := phase_bundlePart S (-S) a_g s_g (2 ^ (j.val * b_g) : ZMod q)
      (fun v => (bk_g v).maskPart j) (fun v => e₀ v j) fun v => by
        simpa only [apply_ite (fun x => -x * S), neg_zero, zero_mul, neg_one_mul] using (hbk v).1 j
    simpa only [keyBundle, mul_neg, neg_mul] using h
  · have h := phase_bundlePart S 1 a_g s_g (2 ^ (j.val * b_g) : ZMod q)
      (fun v => (bk_g v).bodyPart j) (fun v => e₁ v j) fun v => (hbk v).2 j
    simpa only [keyBundle, mul_one] using h

/-! ### 2. Multi-Bit Blind Rotation -/

/-- `k`-step multi-bit blind rotation from an encrypted accumulator: rotates `acc₀` by `X^{-b}` and
folds `k` materialized RGSW external products against `keyBundle (bk g) (BitString.block a g)`. -/
def multiBitBlindRotateAcc {d q ℓ k β : ℕ} (b_g : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (a : Fin (k * β) → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) : Ciphertext d q :=
  Fin.foldl k
    (fun acc g =>
      materializeCiphertext
        (rgswExternalProduct b_g ℓ (keyBundle (bk g) (BitString.block a g)) acc))
    (materializeCiphertext (acc₀.mulConst (negacyclicMonomial (2 * d - b.val))))

/-- Defining equation of `multiBitBlindRotateAcc`. -/
theorem multiBitBlindRotateAcc_eq {d q ℓ k β : ℕ} (b_g : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (a : Fin (k * β) → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) :
    multiBitBlindRotateAcc b_g bk a b acc₀ =
      Fin.foldl k
        (fun acc g =>
          materializeCiphertext
            (rgswExternalProduct b_g ℓ (keyBundle (bk g) (BitString.block a g)) acc))
        (materializeCiphertext (acc₀.mulConst (negacyclicMonomial (2 * d - b.val)))) := by
  rfl

/-- `k`-step multi-bit blind rotation of a trivial test polynomial `⟨0, tv⟩`. -/
def multiBitBlindRotate {d q ℓ k β : ℕ} (b_g : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (a : Fin (k * β) → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : Ciphertext d q :=
  multiBitBlindRotateAcc b_g bk a b ⟨0, tv⟩

/-- Defining equation of `multiBitBlindRotate`. -/
theorem multiBitBlindRotate_eq {d q ℓ k β : ℕ} (b_g : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (a : Fin (k * β) → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) :
    multiBitBlindRotate b_g bk a b tv = multiBitBlindRotateAcc b_g bk a b ⟨0, tv⟩ := by
  rfl

/-- `k`-step encrypted-accumulator multi-bit blind rotation (`phase_multiBitBlindRotateAcc`):
requires neither `[NeZero d]` nor `[NeZero q]` (both `hq_pos` and `hq_g` are guarded by
`k ≠ 0 → d ≠ 0 →`). Reuses `TFHE.phase_blindRotateAccWith` to produce an encryption of
`X^{-(b - a ⬝ᵥ binarySecret (2 * d) s_in)} * tv` with additive noise at most
`B_init + k * (2 * ℓ * d * (2 ^ b_g - 1) * (2 ^ β * B_rgsw))`. -/
theorem phase_multiBitBlindRotateAcc {d q ℓ k β : ℕ} (b_g B_rgsw B_init : ℕ)
    (hq_pos : k ≠ 0 → d ≠ 0 → 0 < q) (hq_g : k ≠ 0 → d ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k * β) → Bool)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsMultiBitBootKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ g v j i, |(e₀ g v j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ g v j i, |(e₁ g v j).coeffs i| ≤ B_rgsw)
    (a : Fin (k * β) → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) (tv : Negacyclic (ZMod q) d) (e₀_init : Negacyclic ℤ d)
    (hacc₀ : acc₀.phase S = tv + castPoly e₀_init)
    (he₀_init : ∀ i : Fin d, |e₀_init.coeffs i| ≤ B_init) :
    ∃ e_br : Negacyclic ℤ d,
      (multiBitBlindRotateAcc b_g bk a b acc₀).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
          castPoly e_br ∧
      ∀ i : Fin d,
        |e_br.coeffs i| ≤ (B_init : ℤ) + (k * (2 * ℓ * d * (2 ^ b_g - 1) * (2 ^ β * B_rgsw)) : ℕ) :=
  by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, Negacyclic.ext (funext fun i => i.elim0), fun i => i.elim0⟩
  let a' : Fin k → ZMod (2 * d) :=
    fun g => BitString.block a g ⬝ᵥ binarySecret (2 * d) (BitString.block s_in g)
  -- The `+ (ct₁ - ct₀.mulConst …)` term is proof-only; it vanishes identically on the fold.
  let step : Fin k → Ciphertext d q → Ciphertext d q → Ciphertext d q := fun g ct₀ ct₁ =>
    materializeCiphertext (rgswExternalProduct b_g ℓ (keyBundle (bk g) (BitString.block a g)) ct₀)
      + (ct₁ - ct₀.mulConst (negacyclicMonomial (a' g).val))
  have hfold : multiBitBlindRotateAcc b_g bk a b acc₀ = blindRotateAccWith step a' b acc₀ := by
    rw [multiBitBlindRotateAcc_eq, blindRotateAccWith_eq]
    simp only [materializeCiphertext_eq, step]
    congr 1
    funext acc g
    exact Ciphertext.ext (by simp) (by simp)
  have hstep : ∀ g (ct₀ ct₁ : Ciphertext d q),
      ∃ e_step : Negacyclic ℤ d,
        (step g ct₀ ct₁).phase S = (if true then ct₁ else ct₀).phase S + castPoly e_step ∧
        ∀ i : Fin d, |e_step.coeffs i| ≤ (2 * ℓ * d * (2 ^ b_g - 1) * (2 ^ β * B_rgsw) : ℕ) := by
    intro g ct₀ ct₁
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact g.elim0
    have : NeZero q := ⟨(hq_pos hk0 hd.ne').ne'⟩
    obtain ⟨eb₀, eb₁, hbundle, heb₀, heb₁⟩ := isRGSW_keyBundle b_g B_rgsw S (BitString.block s_in g)
      (bk g) (e₀ g) (e₁ g) (hbk g) (he₀ g) (he₁ g) (BitString.block a g)
    refine ⟨rgswExtNoise b_g ℓ ct₀ eb₀ eb₁, ?_,
      abs_rgswExtNoise_le b_g ℓ (2 ^ β * B_rgsw) ct₀ eb₀ eb₁ heb₀ heb₁⟩
    simp only [step, materializeCiphertext_eq, ↓reduceIte, Ciphertext.phase_add,
      Ciphertext.phase_sub, Ciphertext.phase_mulConst,
      phase_rgswExternalProduct b_g ℓ (hq_g hk0 hd.ne') S _ _ eb₀ eb₁ hbundle ct₀]
    abel
  have hbr := phase_blindRotateAccWith (2 * ℓ * d * (2 ^ b_g - 1) * (2 ^ β * B_rgsw)) B_init S
    (fun _ : Fin k => true) step hstep a' b acc₀ tv e₀_init hacc₀ he₀_init
  have hdot : a' ⬝ᵥ binarySecret (2 * d) (fun _ : Fin k => true) =
      a ⬝ᵥ binarySecret (2 * d) s_in := by
    simp only [a', BitString.block_apply, dotProduct, binarySecret, Bool.toNat_true, Nat.cast_one,
      mul_one]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl
  simpa only [hfold, hdot, Nat.cast_mul] using hbr

/-- `k`-step multi-bit blind rotation (`phase_multiBitBlindRotate`): delegates to
`phase_multiBitBlindRotateAcc` on the trivial accumulator `⟨0, tv⟩`. -/
theorem phase_multiBitBlindRotate {d q ℓ k β : ℕ} (b_g B_rgsw : ℕ)
    (hq_pos : k ≠ 0 → d ≠ 0 → 0 < q) (hq_g : k ≠ 0 → d ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k * β) → Bool)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsMultiBitBootKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ g v j i, |(e₀ g v j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ g v j i, |(e₁ g v j).coeffs i| ≤ B_rgsw)
    (a : Fin (k * β) → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    ∃ e_br : Negacyclic ℤ d,
      (multiBitBlindRotate b_g bk a b tv).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
          castPoly e_br ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ (k * (2 * ℓ * d * (2 ^ b_g - 1) * (2 ^ β * B_rgsw)) : ℕ) :=
  by
  simpa only [multiBitBlindRotate, Nat.cast_zero, zero_add] using
    phase_multiBitBlindRotateAcc b_g B_rgsw 0 hq_pos hq_g S s_in bk e₀ e₁ hbk he₀ he₁ a b
      ⟨0, tv⟩ tv 0 (by simp [Ciphertext.phase]) (fun _ => by simp)

/-- Multi-bit blind rotation of `testPoly f` places `f (b - a ⬝ᵥ binarySecret (2 * d) s_in)` at
coefficient `0` with additive noise at most
`k * (2 * ℓ * d * (2 ^ b_g - 1) * (2 ^ β * B_rgsw))`. -/
theorem phase_multiBitBlindRotate_testPoly_coeff0 {d q ℓ k β : ℕ} [NeZero d] (b_g B_rgsw : ℕ)
    (hq_pos : k ≠ 0 → 0 < q) (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k * β) → Bool)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsMultiBitBootKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ g v j i, |(e₀ g v j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ g v j i, |(e₁ g v j).coeffs i| ≤ B_rgsw)
    (a : Fin (k * β) → ZMod (2 * d)) (b : ZMod (2 * d))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) :
    ∃ e_br : Negacyclic ℤ d,
      ((multiBitBlindRotate b_g bk a b (testPoly f)).phase S).coeffs 0 =
        f (b - a ⬝ᵥ binarySecret (2 * d) s_in) + (castPoly e_br).coeffs 0 ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ (k * (2 * ℓ * d * (2 ^ b_g - 1) * (2 ^ β * B_rgsw)) : ℕ) :=
  by
  obtain ⟨e_br, hph, hbd⟩ := phase_multiBitBlindRotate b_g B_rgsw
    (fun hk _ => hq_pos hk) (fun hk _ => hq_g hk) S s_in bk e₀ e₁ hbk he₀ he₁ a b (testPoly f)
  refine ⟨e_br, ?_, hbd⟩
  rw [hph, Negacyclic.coeffs_add, Pi.add_apply, coeffs_zero_negacyclicMonomial_mul_testPoly f hf]

/-! ### 3. End-to-End Multi-Bit Programmable Bootstrapping -/

/-- Multi-bit TFHE programmable bootstrapping (`multiBitPBS`): mod-switches `ct_in` from `q` to
`2 * d`, runs `k`-step `multiBitBlindRotate` on `testPoly f`, sample-extracts coefficient `0`,
key-switches from `S.coeffs` back to `s_in`, and materializes the output mask. -/
def multiBitPBS {d q ℓ ℓ_ks k β : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (ksk : LWEKeySwitchKey d (k * β) q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct_in : LWECiphertext (k * β) q) :
    LWECiphertext (k * β) q :=
  let ct_ms := lweModSwitch (2 * d) ct_in
  let acc := multiBitBlindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  materializeLWECt (lweKeySwitch b_ks ksk (sampleExtract acc))

/-- Defining equation of `multiBitPBS`. -/
theorem multiBitPBS_eq {d q ℓ ℓ_ks k β : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (ksk : LWEKeySwitchKey d (k * β) q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct_in : LWECiphertext (k * β) q) :
    multiBitPBS b_g b_ks bk ksk f ct_in =
      materializeLWECt (lweKeySwitch b_ks ksk (sampleExtract
        (multiBitBlindRotate b_g bk (lweModSwitch (2 * d) ct_in).mask
          (lweModSwitch (2 * d) ct_in).body (testPoly f)))) := by
  rfl

/-- Raw multi-bit PBS phase and noise theorem (`phase_multiBitPBS`): `hq_g` is guarded by
`k ≠ 0 →`. Links the mod-switched phase `μ_ms` to the refreshed ciphertext encrypting `f μ_ms` with
noise at most `pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks`. -/
theorem phase_multiBitPBS {d q ℓ ℓ_ks k β : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k * β) → Bool)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsMultiBitBootKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ g v j i, |(e₀ g v j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ g v j i, |(e₁ g v j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d (k * β) q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext (k * β) q) (μ_q : ℤ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q)) :
    ∃ (μ_ms e_out : ℤ),
      (lweModSwitch (2 * d) ct_in).phase (binarySecret (2 * d) s_in) = (μ_ms : ZMod (2 * d)) ∧
      |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤ (1 + (BitString.weight s_in : ℚ)) / 2 ∧
      (multiBitPBS b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in) =
        f (μ_ms : ZMod (2 * d)) + (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (NeZero.pos q) s_in ct_in μ_q hct
  let ct_ms := lweModSwitch (2 * d) ct_in
  let acc := multiBitBlindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_multiBitBlindRotate_testPoly_coeff0 b_g B_rgsw
    (fun _ => NeZero.pos q) hq_g S s_in bk e₀ e₁ hbk he₀ he₁ ct_ms.mask ct_ms.body f hf
  have hks_ph := phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) S.coeffs ksk e_ksk hksk
    (sampleExtract acc)
  have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk he_ksk
  refine ⟨μ_ms, e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, hms_ph,
    by
      push_cast at hms_bd ⊢
      exact hms_bd,
    ?_, ?_⟩
  · dsimp only [multiBitPBS]
    rw [materializeLWECt_eq, hks_ph, phase_sampleExtract, hbr_ph, ← LWECiphertext.phase, hms_ph,
      coeffs_mapPoly, Int.coe_castRingHom, Int.cast_sub, add_sub_assoc]
  · rw [pbsNoiseBound, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (hbr_bd 0) hks_bd)

/-- End-to-end multi-bit PBS correctness (`multiBitPBS_correct`): `hq_g` is guarded by
`k ≠ 0 →`. Outputs a fresh LWE ciphertext of `f m` with noise at most
`pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks`. -/
theorem multiBitPBS_correct {d q ℓ ℓ_ks k β : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k * β) → Bool)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsMultiBitBootKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ g v j i, |(e₀ g v j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ g v j i, |(e₁ g v j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d (k * β) q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext (k * β) q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (multiBitPBS b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in) =
        f m + (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks : ℕ) := by
  let : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  obtain ⟨μ_ms, e_out, _, hms_bd, hph, hbd⟩ :=
    phase_multiBitPBS b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk
      hksk he_ksk f hf ct_in μ_q hct
  obtain ⟨δ, hδ, hμ⟩ := exists_offset_mod_eq (M := 2 * d) μ_ms m ((2 * d : ℚ) / q * μ_q) tol
    ((1 + (BitString.weight s_in : ℚ)) / 2) hms_bd ⟨0, by simpa using htol⟩
  rw [hμ, hflat δ hδ] at hph
  exact ⟨e_out, hph, hbd⟩

/-- Specialization of `multiBitPBS_correct` for a `⌊q / (2 * d)⌋`-scaled input ciphertext. -/
theorem multiBitPBS_correct_of_scaled {d q ℓ ℓ_ks k β : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k * β) → Bool)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsMultiBitBootKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ g v j i, |(e₀ g v j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ g v j i, |(e₁ g v j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d (k * β) q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext (k * β) q) (m : ZMod (2 * d)) (e_in : ℤ)
    (hct : ct_in.phase (binarySecret q s_in) =
      (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ((2 * d : ℚ) / q * |(e_in : ℚ)| +
          (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q) +
        (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (multiBitPBS b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in) =
        f m + (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks : ℕ) :=
  multiBitPBS_correct b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk
    hksk he_ksk f hf ct_in m ((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in) _ hct
    (by
      have h := abs_scaled_div_sub_le (q := q) (p := 2 * d) m.val e_in
      push_cast at h ⊢
      exact h)
    hflat

/-- End-to-end multi-bit PBS decoding correctness (`multiBitPBS_decode_correct`): derives
`[NeZero q]` from `hbudget` and recovers `outMsg : ZMod p` via `ZMod.modulusSwitch p`. -/
theorem multiBitPBS_decode_correct {d q ℓ ℓ_ks k β p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k * β) → Bool)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsMultiBitBootKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ g v j i, |(e₀ g v j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ g v j i, |(e₁ g v j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d (k * β) q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext (k * β) q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p ((multiBitPBS b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in)) =
      outMsg := by
  let : NeZero q := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hbudget)⟩
  obtain ⟨e_out, hph, hbd⟩ := multiBitPBS_correct b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk
    e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf ct_in m μ_q tol hct htol hflat
  rw [hph, hfm, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hbudget

/-! ### 4. Witnesses -/

private def unitErr {d : ℕ} (c : ℤ) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun _ => c

private theorem abs_unitErr_le {d : ℕ} {c : ℤ} {B : ℕ} (h : |c| ≤ B) (i : Fin d) :
    |(unitErr (d := d) c).coeffs i| ≤ B := h

private def mkMultiBitBK {d q ℓ k β : ℕ} (b_g : ℕ) (S : Negacyclic (ZMod q) d)
    (s_in : Fin (k * β) → Bool) (a : Negacyclic (ZMod q) d) (e₀ e₁ : Negacyclic ℤ d) :
    Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ :=
  fun g v => rgswEncrypt b_g S (if BitString.block s_in g = v then 1 else 0)
    (fun _ => a) (fun _ => a) (fun _ => e₀) (fun _ => e₁)

private theorem isMultiBitBK_mk {d q ℓ k β : ℕ} (b_g : ℕ) (S : Negacyclic (ZMod q) d)
    (s_in : Fin (k * β) → Bool) (a : Negacyclic (ZMod q) d) (e₀ e₁ : Negacyclic ℤ d) :
    IsMultiBitBootKey b_g S s_in (mkMultiBitBK (ℓ := ℓ) b_g S s_in a e₀ e₁)
      (fun _ _ _ => e₀) (fun _ _ _ => e₁) :=
  fun _ _ => isRGSW_rgswEncrypt _ _ _ _ _ _ _

-- Witness 1 (`β = 2, k = 2`, `n = 4` secret bits in 2 groups of 2): end-to-end
-- `multiBitPBS_decode_correct` with nontrivial `s_in` (weight 3), nontrivial negacyclic LUT `f`
-- (`p = 4`), `q = 2 ^ 20 + 1` (`q % 4 = 1 ≠ 0`), and nonzero `e₀, e₁, e_ksk, e_in`.
private example :
    let d := 8
    let q := 2 ^ 20 + 1
    let p := 4
    let S : Negacyclic (ZMod q) d := Negacyclic.ofCoeffs fun i => (i.val + 1 : ZMod q)
    let aR : Negacyclic (ZMod q) d := Negacyclic.ofCoeffs fun i => (2 * i.val + 3 : ZMod q)
    let s_in : Fin (2 * 2) → Bool := ![true, false, true, true]
    let bk := mkMultiBitBK (ℓ := 8) 4 S s_in aR (unitErr 1) (unitErr (-1))
    let s_q := binarySecret q s_in
    let ksk : LWEKeySwitchKey d (2 * 2) q 8 :=
      ⟨fun j r => let msk : Fin (2 * 2) → ZMod q := fun i => (i.val + 5 : ZMod q)
        ⟨msk, msk ⬝ᵥ s_q + (2 ^ (r.val * 4) : ZMod q) * S.coeffs j + (1 : ZMod q)⟩⟩
    let f : ZMod (2 * d) → ZMod q :=
      fun x => if x.val < d then ((q / p : ℕ) : ZMod q) else -((q / p : ℕ) : ZMod q)
    let mskIn : Fin (2 * 2) → ZMod q := fun i => (65536 : ZMod q) * ![5, 2, 3, 2] i
    let μ_q : ℤ := 4 * (q / (2 * d) : ℕ) + 1
    let ct_in : LWECiphertext (2 * 2) q := ⟨mskIn, mskIn ⬝ᵥ s_q + (μ_q : ZMod q)⟩
    let ct_ms := lweModSwitch (2 * d) ct_in
    q % p ≠ 0 ∧
      BitString.block ct_ms.mask 0 ⬝ᵥ binarySecret (2 * d) (BitString.block s_in 0) = 5 ∧
      BitString.block ct_ms.mask 1 ⬝ᵥ binarySecret (2 * d) (BitString.block s_in 1) = 5 ∧
      ct_ms.body = 14 ∧
      ZMod.modulusSwitch p ((multiBitPBS 4 4 bk ksk f ct_in).phase s_q) = (1 : ZMod p) := by
  intro d q p S aR s_in bk s_q ksk f mskIn μ_q ct_in ct_ms
  have hksk : IsLWEKeySwitchKey 4 s_q S.coeffs ksk (fun _ _ => (1 : ℤ)) := fun _ _ => by
    simp only [ksk, LWECiphertext.phase, Int.cast_one]
    ring
  have hf : IsNegacyclicLUT d q f := fun x => by
    have hx : x.val < 16 := ZMod.val_lt x
    simp only [f, d, ZMod.val_add, show ((8 : ℕ) : ZMod 16).val = 8 from rfl]
    split_ifs
    · omega
    · exact (neg_neg ((q / p : ℕ) : ZMod q)).symm
    · rfl
    · omega
  have hwt : BitString.weight s_in = 3 := by decide
  have h4 : (4 : ZMod 16).val = 4 := rfl
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 / 4 : ℚ) + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f ((4 : ZMod 16) + (δ : ZMod 16)) = f 4 := fun δ hδ => by
    rw [hwt] at hδ
    have ⟨hl, hu⟩ := abs_le.mp hδ
    have hδb : -3 < δ ∧ δ < 3 := by
      exact_mod_cast And.intro (by linarith : (-3 : ℚ) < δ) (by linarith : (δ : ℚ) < 3)
    have hval : ((4 : ZMod 16) + (δ : ZMod 16)).val = (4 + δ).toNat := by
      rw [show (4 : ZMod 16) + (δ : ZMod 16) = ((4 + δ).toNat : ZMod 16) by
          rw [← Int.cast_natCast (R := ZMod 16), Int.toNat_of_nonneg (by omega), Int.cast_add,
            Int.cast_ofNat], ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [f, d, hval, h4]
    rw [ite_eq_left (by omega), ite_eq_left (by decide)]
  have hms : ∀ (x r : ℤ), (2 * 16 * x + 1048577) / (2 * 1048577) = r →
      ZMod.modulusSwitch (2 * d) (x : ZMod q) = (r : ZMod (2 * d)) := fun x r hr => by
    rw [ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide),
      show (2 * ((2 * d : ℕ) : ℤ)) = 2 * 16 from rfl, show (q : ℤ) = 1048577 from rfl, hr]
  have hms_mul : ∀ v : ℕ, v ≤ 5 →
      ZMod.modulusSwitch (2 * d) ((65536 : ZMod q) * (v : ZMod q)) = (v : ZMod (2 * d)) :=
    fun v hv => by
      simpa [Int.cast_mul] using hms (65536 * v) v (by omega)
  have hbody : ct_ms.body = 14 := by
    rw [show ct_ms.body = ZMod.modulusSwitch (2 * d) ((917505 : ℤ) : ZMod q) by
      simp only [ct_ms, lweModSwitch_body, ct_in, mskIn, s_q, s_in, μ_q, dotProduct, binarySecret,
        Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [d, q]]
    exact hms 917505 14 (by norm_num)
  have hg0 : BitString.block ct_ms.mask 0 ⬝ᵥ binarySecret (2 * d) (BitString.block s_in 0) = 5 := by
    simpa [BitString.block, dotProduct, binarySecret, ct_ms, lweModSwitch_mask, ct_in,
      mskIn, s_in, Fin.sum_univ_two, show finProdFinEquiv (0, 0) = (0 : Fin (2 * 2)) from rfl,
      show finProdFinEquiv (0, 1) = (1 : Fin (2 * 2)) from rfl] using hms_mul 5 (by omega)
  have hg1 : BitString.block ct_ms.mask 1 ⬝ᵥ binarySecret (2 * d) (BitString.block s_in 1) = 5 := by
    have h2 := congrArg₂ (· + ·) (hms_mul 3 (by omega)) (hms_mul 2 (by omega))
    simpa [BitString.block, dotProduct, binarySecret, ct_ms, lweModSwitch_mask, ct_in,
      mskIn, s_in, Fin.sum_univ_two, show finProdFinEquiv (1, 0) = (2 : Fin (2 * 2)) from rfl,
      show finProdFinEquiv (1, 1) = (3 : Fin (2 * 2)) from rfl] using h2.trans (by norm_num)
  refine ⟨by norm_num [q, p], hg0, hg1, hbody, multiBitPBS_decode_correct 4 4 1 1
    (fun _ => by decide) (by decide) S s_in bk _ _ (isMultiBitBK_mk 4 S s_in aR _ _)
    (fun _ _ _ => abs_unitErr_le (by decide)) (fun _ _ _ => abs_unitErr_le (by decide))
    ksk _ hksk (fun _ _ => by decide) f hf ct_in 4 μ_q (1 / 4) 1
    (by simp [ct_in, s_q, LWECiphertext.phase])
    (by rw [show (4 : ZMod (2 * d)).val = 4 from rfl]
        norm_num [d, q, μ_q])
    hflat (by simp only [f, d, h4, ite_eq_left (by decide : 4 < 8),
      show (1 : ZMod p).val = 1 from rfl, Nat.cast_one, one_mul, Int.cast_natCast])
    (by norm_num [pbsNoiseBound, d, q, p])⟩

-- Witness 2 (`β = 3, k = 1`, `n = 3` bits rotated in ONE external product): verifies
-- `isRGSW_keyBundle` (noise `≤ 8`) and `phase_multiBitBlindRotate` (noise `≤ 3840`).
private example :
    let d := 4
    let q := 2 ^ 16
    let S : Negacyclic (ZMod q) d := Negacyclic.ofCoeffs fun i => (i.val + 1 : ZMod q)
    let aR : Negacyclic (ZMod q) d := Negacyclic.ofCoeffs fun i => (i.val + 2 : ZMod q)
    let s_in : Fin (1 * 3) → Bool := ![true, false, true]
    let bk := mkMultiBitBK (ℓ := 4) 4 S s_in aR (unitErr 1) (unitErr (-1))
    let a : Fin (1 * 3) → ZMod (2 * d) := ![1, 2, 3]
    let b : ZMod (2 * d) := 5
    let tv : Negacyclic (ZMod q) d := (16384 : ZMod q) • negacyclicMonomial 1
    (∃ e₀' e₁', IsRGSW 4 S
        (negacyclicMonomial
          (BitString.block a 0 ⬝ᵥ binarySecret (2 * d) (BitString.block s_in 0)).val)
        (keyBundle (bk 0) (BitString.block a 0)) e₀' e₁' ∧
      (∀ j i, |(e₀' j).coeffs i| ≤ (8 : ℕ)) ∧ (∀ j i, |(e₁' j).coeffs i| ≤ (8 : ℕ))) ∧
    (∃ e_br : Negacyclic ℤ d,
      (multiBitBlindRotate 4 bk a b tv).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
          castPoly e_br ∧
      ∀ i, |e_br.coeffs i| ≤ (3840 : ℤ)) := by
  intro d q S aR s_in bk a b tv
  have h1 := isRGSW_keyBundle 4 1 S (BitString.block s_in 0) (bk 0) (fun _ _ => unitErr 1)
    (fun _ _ => unitErr (-1)) (isMultiBitBK_mk 4 S s_in aR _ _ 0)
    (fun _ _ => abs_unitErr_le (by decide)) (fun _ _ => abs_unitErr_le (by decide))
    (BitString.block a 0)
  have h2 := phase_multiBitBlindRotate 4 1 (fun _ _ => by decide) (fun _ _ => by decide) S s_in bk
    (fun _ _ _ => unitErr 1) (fun _ _ _ => unitErr (-1)) (isMultiBitBK_mk 4 S s_in aR _ _)
    (fun _ _ _ => abs_unitErr_le (by decide)) (fun _ _ _ => abs_unitErr_le (by decide)) a b tv
  rw [show 2 ^ 3 * 1 = 8 from rfl] at h1
  rw [show ((1 * (2 * 4 * d * (2 ^ 4 - 1) * (2 ^ 3 * 1)) : ℕ) : ℤ) = 3840 by
    norm_num [d]] at h2
  exact ⟨h1, h2⟩

-- Witness 3 (Boundary `k = 0` at `q = 0` with universal `bk, e₀, e₁`, plus `β = 0, k = 1` at
-- `q = 256, ℓ = 4` with non-vacuous noise bound `48 < 128 = q / 2` and signal amplitude `64`):
private example {d ℓ β b_g : ℕ} (S tv : Negacyclic (ZMod 0) d)
    (s₀ : Fin (0 * β) → Bool) (bk₀ : Fin 0 → (Fin β → Bool) → RGSWCiphertext d 0 ℓ)
    (e₀ e₁ : Fin 0 → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d)
    (a₀ : Fin (0 * β) → ZMod (2 * d)) (b₀ : ZMod (2 * d)) :
    (∃ e_br : Negacyclic ℤ d,
      (multiBitBlindRotate b_g bk₀ a₀ b₀ tv).phase S =
        negacyclicMonomial (2 * d - (b₀ - a₀ ⬝ᵥ binarySecret (2 * d) s₀).val) * tv +
          castPoly e_br ∧
      ∀ i, |e_br.coeffs i| ≤ 0) ∧
    (∃ e_br : Negacyclic ℤ 2,
      (multiBitBlindRotate 2
        (mkMultiBitBK (ℓ := 4) (k := 1) (β := 0) 2 (0 : Negacyclic (ZMod 256) 2) Fin.elim0 0
          (unitErr 1) (unitErr (-1)))
        Fin.elim0 (1 : ZMod 4) ((64 : ZMod 256) • (1 : Negacyclic (ZMod 256) 2))).phase 0 =
        negacyclicMonomial (2 * 2 - (1 - Fin.elim0 ⬝ᵥ binarySecret 4 Fin.elim0).val) *
            ((64 : ZMod 256) • 1) +
          castPoly e_br ∧
      ∀ i, |e_br.coeffs i| ≤ (48 : ℤ)) := by
  have h0 := phase_multiBitBlindRotate b_g 0 (fun h _ => absurd rfl h) (fun h _ => absurd rfl h)
    S s₀ bk₀ e₀ e₁ (fun g => g.elim0) (fun g => g.elim0) (fun g => g.elim0) a₀ b₀ tv
  have hb := phase_multiBitBlindRotate (d := 2) (q := 256) (ℓ := 4) (k := 1) (β := 0) 2 1
    (fun _ _ => by decide) (fun _ _ => by decide) 0 Fin.elim0
    (mkMultiBitBK (ℓ := 4) (k := 1) (β := 0) 2 0 Fin.elim0 0 (unitErr 1) (unitErr (-1)))
    (fun _ _ _ => unitErr 1) (fun _ _ _ => unitErr (-1))
    (isMultiBitBK_mk 2 0 Fin.elim0 0 _ _)
    (fun _ _ _ => abs_unitErr_le (by decide)) (fun _ _ _ => abs_unitErr_le (by decide))
    Fin.elim0 1 ((64 : ZMod 256) • 1)
  exact ⟨by simpa only [zero_mul, Nat.cast_zero] using h0,
    by simpa only [show ((1 * (2 * 4 * 2 * (2 ^ 2 - 1) * (2 ^ 0 * 1)) : ℕ) : ℤ) = 48 from rfl]
      using hb⟩

end Cslib.Crypto.RLWE.TFHE
