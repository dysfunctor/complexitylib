/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHE
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates
public import CslibFrontier.Init

import CslibFrontier.Computability.Circuit.Program
import Mathlib.Tactic.Ring

/-!
# Multi-Key TFHE Sample Extraction, Key Switching, and Arbitrary-Depth Boolean Circuits

Completes the chainable multi-key TFHE bootstrapping loop on top of
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHE` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates` (background: [ChenChillottiSong2019],
[ChillottiGamaGeorgievaIzabachene2016], [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[GentrySahaiWaters2013]):

1. **Multi-key scalar LWE ciphertexts and 1-round smudged decryption (`MKLWECiphertext`,
   `materializeMKLWECt`, `mkLWEPartial`, `mkLWECombine`, `mkLWEDecodeBool`):** stores `k`
   dimension-`n` masks and a body over `ZMod q`, reusing `MultiKey.mkLWEPhase` for decryption phase,
   `Vector.ofFn` for single-pass materialization across multi-gate evaluation, and
   `TFHE.decodeBool_of_encryptsBool` for 1-round smudged Boolean decoding.
2. **Multi-key sample extraction (`mkSampleExtract`, `phase_mkSampleExtract`):** converts an
   `MKCiphertext k d q` to `MKLWECiphertext k d q` by applying `TFHE.sampleExtract` per party.
3. **Per-party multi-key LWE key switching (`mkLWEKeySwitch`, `mkLWEKSNoiseBound`,
   `phase_mkLWEKeySwitch`):** applies each party's independent `TFHE.LWEKeySwitchKey` in a single
   `Vector.ofFn` pass, returning to the original `k`-party dimension-`n` binary secrets with
   additive noise at most `k * d * ℓ_ks * (2 ^ b_ks - 1) * B_ks` (and `0` at `k = 0 ∨ d = 0`).
4. **Chainable multi-key PBS, gates, and arbitrary-depth Boolean circuits (`mkFullPBS`,
   `mkFullPBSNoiseBound`, `ValidMKEvalKeys`, `MKEncryptsBool`, `mkBootBinGate`,
   `mkBootInterpretation`, `encryptsBool_mkProgram_trace`, `mkDecodeBool_circuit_eval`):** composes
   `mkPBS`, `mkSampleExtract`, `mkLWEKeySwitch`, and `materializeMKLWECt` with `TFHE.signLUT` so
   every binary gate (`and`, `or`, `xor`) refreshes noise to the depth-independent constant
   `mkFullPBSNoiseBound`, while `.const` and `.not` perform zero bootstrapping.

## Scope

The gate and circuit theorems (`encryptsBool_mkBootBinGate`, `encryptsBool_mkBootInterpretation`,
`encryptsBool_mkProgram_trace`, `mkDecodeBool_circuit_eval`) are deterministic worst-case `ℓ_∞`
bounds assuming `8 ∣ q` (guarded on `op = .and ∨ op = .or` in `encryptsBool_mkBootInterpretation`)
and a noise margin matching `TFHE.BootBinGate.marginOK` at total weight
`∑ i, BitString.weight (s_in i)`. The lower-level theorems (`mkLWECombine_eq`,
`mkLWEDecodeBool_of_encryptsBool`, `phase_mkSampleExtract`, `phase_mkLWEKeySwitch`,
`mkFullPBS_correct`) do not assume `8 ∣ q`; at `k = 0 ∨ d = 0`, `phase_mkLWEKeySwitch` requires
neither `0 < q` nor `q ≤ 2 ^ (ℓ_ks * b_ks)` and incurs `0` noise.
Probabilistic/sub-Gaussian noise bounds, RNS/NTT execution, CRS generation, and computational or
circular security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKLWECiphertext`, `Cslib.Crypto.RLWE.MultiKey.MKLWECiphertext.phase`,
  `Cslib.Crypto.RLWE.MultiKey.materializeMKLWECt`: `k`-party scalar LWE ciphertext, phase, and
  `Vector.ofFn`-backed materializer.
* `Cslib.Crypto.RLWE.MultiKey.mkLWEPartial`, `Cslib.Crypto.RLWE.MultiKey.mkLWECombine`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWEDecodeBool`: 1-round smudged multi-key LWE partial decryption
  and Boolean decoder.
* `Cslib.Crypto.RLWE.MultiKey.mkSampleExtract`: per-party RLWE-to-LWE sample extraction.
* `Cslib.Crypto.RLWE.MultiKey.mkLWEKeySwitch`, `Cslib.Crypto.RLWE.MultiKey.mkLWEKSNoiseBound`:
  single-pass per-party LWE key switching and its additive noise bound.
* `Cslib.Crypto.RLWE.MultiKey.mkFullPBS`, `Cslib.Crypto.RLWE.MultiKey.mkFullPBSNoiseBound`,
  `Cslib.Crypto.RLWE.MultiKey.ValidMKEvalKeys`, `Cslib.Crypto.RLWE.MultiKey.MKEncryptsBool`:
  chainable multi-key PBS, its constant output noise bound, bundled evaluation-key validity, and
  Boolean phase invariant.
* `Cslib.Crypto.RLWE.MultiKey.mkBootBinGateAffine`, `Cslib.Crypto.RLWE.MultiKey.mkBootBinGate`,
  `Cslib.Crypto.RLWE.MultiKey.mkBootInterpretation`: bootstrapped binary gates (`and`, `or`, `xor`)
  and homomorphic `Cslib.Circuits.Interpretation` of `Cslib.Circuits.Boolean.signature`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkLWECombine_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWEDecodeBool_of_encryptsBool`: 1-round smudged partial-decryption
  identity and Boolean decoding soundness.
* `Cslib.Crypto.RLWE.MultiKey.phase_mkSampleExtract`: exact phase preservation for
  `mkSampleExtract`.
* `Cslib.Crypto.RLWE.MultiKey.phase_mkLWEKeySwitch`: phase preservation and `mkLWEKSNoiseBound`
  bound for `mkLWEKeySwitch` (`0` noise at `k = 0`).
* `Cslib.Crypto.RLWE.MultiKey.mkFullPBS_correct`: end-to-end phase and noise-refresh theorem for
  `mkFullPBS`.
* `Cslib.Crypto.RLWE.MultiKey.encryptsBool_mkBootBinGate`,
  `Cslib.Crypto.RLWE.MultiKey.encryptsBool_mkBootInterpretation`: gate correctness and noise
  refresh for `and`, `or`, `xor`, `.const`, and `.not`.
* `Cslib.Crypto.RLWE.MultiKey.encryptsBool_mkProgram_trace`,
  `Cslib.Crypto.RLWE.MultiKey.mkDecodeBool_circuit_eval`: depth-independent wire invariant and
  end-to-end 1-round smudged decryption correctness for arbitrary-depth De Morgan circuits.

## References

Background references only.

* [H. Chen, I. Chillotti, and Y. Song, *Multi-Key Homomorphic Encryption from
  TFHE*][ChenChillottiSong2019], Advances in Cryptology -- ASIACRYPT 2019, Part II, LNCS 11922,
  pp. 446--472, Springer, 2019.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, LNCS 10031, pp. 3--33, Springer, 2016.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology -- EUROCRYPT
  2012, LNCS 7237, pp. 483--501, Springer, 2012.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, LNCS 8042, pp. 75--92, Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Circuits Cslib.Crypto.RLWE

/-! ### 1. Multi-Key Scalar LWE Ciphertexts and 1-Round Smudged Decoding -/

/-- A `k`-party multi-key scalar LWE ciphertext of per-party dimension `n` over `ZMod q`. -/
@[ext]
structure MKLWECiphertext (k n q : ℕ) where
  /-- Party `i`'s dimension-`n` mask vector over `ZMod q`. -/
  masks : Fin k → Fin n → ZMod q
  /-- Shared scalar body over `ZMod q`. -/
  body : ZMod q

/-- Decryption phase `ct.body - ∑ i, ct.masks i ⬝ᵥ s i` of a `k`-party scalar LWE ciphertext. -/
@[expose] def MKLWECiphertext.phase {k n q : ℕ} (s : Fin k → Fin n → ZMod q)
    (ct : MKLWECiphertext k n q) : ZMod q :=
  mkLWEPhase s ct.masks ct.body

/-- Materialize all `k * n` mask entries of an `MKLWECiphertext` once via `Vector.ofFn`. -/
@[expose] def materializeMKLWECt {k n q : ℕ} (ct : MKLWECiphertext k n q) :
    MKLWECiphertext k n q :=
  let ms := Vector.ofFn fun i : Fin k => Vector.ofFn fun j : Fin n => ct.masks i j
  { masks := fun i j => (ms[i.val])[j.val], body := ct.body }

@[simp] theorem materializeMKLWECt_eq {k n q : ℕ} (ct : MKLWECiphertext k n q) :
    materializeMKLWECt ct = ct := by
  cases ct
  ext i j
  · simp only [materializeMKLWECt, Vector.getElem_ofFn]
  · simp only [materializeMKLWECt]

/-- Boolean phase invariant for a `k`-party scalar LWE ciphertext under binary secrets `s_in`. -/
@[expose] def MKEncryptsBool (q : ℕ) {k n : ℕ} (s_in : Fin k → Fin n → Bool) (B : ℕ)
    (ct : MKLWECiphertext k n q) (b : Bool) : Prop :=
  ∃ e : ℤ, ct.phase (fun i => TFHE.binarySecret q (s_in i)) =
    ((TFHE.boolPhase q b + e : ℤ) : ZMod q) ∧ |e| ≤ (B : ℤ)

/-- Party `i`'s 1-round smudged partial decryption share `ct.masks i ⬝ᵥ s_i + e_sm` for a scalar
multi-key LWE ciphertext. -/
@[expose] def mkLWEPartial {k n q : ℕ} (i : Fin k) (ct : MKLWECiphertext k n q)
    (s_i : Fin n → ZMod q) (e_sm : ℤ) : ZMod q :=
  ct.masks i ⬝ᵥ s_i + (e_sm : ZMod q)

/-- Combine `k` scalar LWE partial decryption shares via `ct.body - ∑ i, partials i`. -/
@[expose] def mkLWECombine {k n q : ℕ} (ct : MKLWECiphertext k n q)
    (partials : Fin k → ZMod q) : ZMod q :=
  ct.body - ∑ i : Fin k, partials i

/-- Exact phase-plus-smudging combination identity for `mkLWEPartial` and `mkLWECombine`. -/
theorem mkLWECombine_eq {k n q : ℕ} (s : Fin k → Fin n → ZMod q)
    (ct : MKLWECiphertext k n q) (e_sm : Fin k → ℤ) :
    mkLWECombine ct (fun i => mkLWEPartial i ct (s i) (e_sm i)) =
      ct.phase s - ∑ i : Fin k, (e_sm i : ZMod q) := by
  simp only [mkLWECombine, mkLWEPartial, MKLWECiphertext.phase, mkLWEPhase, Finset.sum_add_distrib]
  ring

/-- Sign-bit Boolean decoder on combined multi-key LWE partial decryption shares. -/
@[expose] def mkLWEDecodeBool {k n : ℕ} (q : ℕ) (ct : MKLWECiphertext k n q)
    (partials : Fin k → ZMod q) : Bool :=
  (mkLWECombine ct partials).val < q / 2

/-- Decoding soundness for 1-round smudged multi-key LWE partial decryption whenever
`B + k * B_sm < q / 8`. -/
theorem mkLWEDecodeBool_of_encryptsBool {k n q B B_sm : ℕ} {s_in : Fin k → Fin n → Bool}
    {ct : MKLWECiphertext k n q} {b : Bool} (e_sm : Fin k → ℤ)
    (hsm : ∀ i, |e_sm i| ≤ (B_sm : ℤ)) (hB : B + k * B_sm < q / 8)
    (hct : MKEncryptsBool q s_in B ct b) :
    mkLWEDecodeBool q ct
      (fun i => mkLWEPartial i ct (TFHE.binarySecret q (s_in i)) (e_sm i)) = b := by
  obtain ⟨e, hph, he⟩ := hct
  have hsum_le : |∑ i : Fin k, e_sm i| ≤ (k * B_sm : ℕ) := by
    calc |∑ i : Fin k, e_sm i|
        ≤ ∑ i : Fin k, |e_sm i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (B_sm : ℤ) := Finset.sum_le_sum fun i _ => hsm i
      _ = (k * B_sm : ℕ) := by simp
  have hdec : TFHE.decodeBool q Fin.elim0 ⟨0, mkLWECombine ct
      (fun i => mkLWEPartial i ct (TFHE.binarySecret q (s_in i)) (e_sm i))⟩ = b :=
    TFHE.decodeBool_of_encryptsBool (B := B + k * B_sm) hB ⟨e - ∑ i, e_sm i, by
      simp only [TFHE.LWECiphertext.phase, dotProduct, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, mkLWECombine_eq, hph, Int.cast_add, Int.cast_sub, Int.cast_sum]
      ring, by
      have hab := abs_sub e (∑ i : Fin k, e_sm i)
      push_cast at hsum_le ⊢
      linarith⟩
  simpa only [mkLWEDecodeBool, TFHE.decodeBool, TFHE.LWECiphertext.phase, dotProduct,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using hdec

/-! ### 2. Multi-Key Sample Extraction and Per-Party LWE Key Switching -/

/-- Multi-key RLWE-to-LWE sample extraction: applies `TFHE.sampleExtract` to each party's mask
polynomial and keeps `ct.body.coeffs 0`. -/
@[expose] def mkSampleExtract {k d q : ℕ} [NeZero d] (ct : MKCiphertext k d q) :
    MKLWECiphertext k d q where
  masks i := (TFHE.sampleExtract ⟨ct.masks i, 0⟩).mask
  body := ct.body.coeffs 0

/-- Exact phase preservation for `mkSampleExtract`. -/
theorem phase_mkSampleExtract {k d q : ℕ} [NeZero d]
    (s : Fin k → Negacyclic (ZMod q) d) (ct : MKCiphertext k d q) :
    (mkSampleExtract ct).phase (fun i => (s i).coeffs) = (ct.phase s).coeffs 0 := by
  have hterm i : (TFHE.sampleExtract ⟨ct.masks i, 0⟩).mask ⬝ᵥ (s i).coeffs =
      (ct.masks i * s i).coeffs 0 := by
    have h := TFHE.phase_sampleExtract (s i) ⟨ct.masks i, 0⟩
    simp only [TFHE.LWECiphertext.phase, TFHE.sampleExtract_body, Negacyclic.coeffs_zero,
      Pi.zero_apply, zero_sub, Ciphertext.phase] at h
    exact neg_inj.mp h
  simp only [MKLWECiphertext.phase, mkLWEPhase, mkSampleExtract, hterm, MKCiphertext.phase,
    Negacyclic.coeffs_sub, Negacyclic.coeffs_sum, Pi.sub_apply, Finset.sum_apply]

/-- Single-pass per-party multi-key LWE key switching from dimension `d` to dimension `n`,
applying each party's independent `TFHE.LWEKeySwitchKey` via `Vector.ofFn`. -/
@[expose] def mkLWEKeySwitch {k d n q ℓ_ks : ℕ} (b_ks : ℕ)
    (ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks) (ct : MKLWECiphertext k d q) :
    MKLWECiphertext k n q :=
  let sw := Vector.ofFn fun i : Fin k => TFHE.lweKeySwitch b_ks (ksk i) ⟨ct.masks i, 0⟩
  { masks := fun i => sw[i.val].mask
    body := ct.body + ∑ i : Fin k, sw[i.val].body }

/-- Additive worst-case `ℓ_∞` noise bound for `k`-party `mkLWEKeySwitch`. -/
@[expose] def mkLWEKSNoiseBound (k d b_ks ℓ_ks B_ks : ℕ) : ℕ :=
  k * d * ℓ_ks * (2 ^ b_ks - 1) * B_ks

/-- Phase preservation and `mkLWEKSNoiseBound` bound for `mkLWEKeySwitch`. At `k = 0 ∨ d = 0`,
requires neither `0 < q` nor `q ≤ 2 ^ (ℓ_ks * b_ks)` and incurs `0` noise. -/
theorem phase_mkLWEKeySwitch {k d n q ℓ_ks b_ks B_ks : ℕ}
    (hq_pos : k ≠ 0 ∧ d ≠ 0 → 0 < q) (hq_ks : k ≠ 0 ∧ d ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (s_out : Fin k → Fin n → ZMod q) (S_in : Fin k → Fin d → ZMod q)
    (ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin k → Fin d → Fin ℓ_ks → ℤ)
    (hksk : ∀ i, TFHE.IsLWEKeySwitchKey b_ks (s_out i) (S_in i) (ksk i) (e_ksk i))
    (heksk : ∀ i j r, |e_ksk i j r| ≤ (B_ks : ℤ))
    (ct : MKLWECiphertext k d q) :
    ∃ e_ks : ℤ,
      (mkLWEKeySwitch b_ks ksk ct).phase s_out = ct.phase S_in - (e_ks : ZMod q) ∧
      |e_ks| ≤ (mkLWEKSNoiseBound k d b_ks ℓ_ks B_ks : ℕ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨0, by simp [mkLWEKeySwitch, MKLWECiphertext.phase, mkLWEPhase],
      by simp [mkLWEKSNoiseBound]⟩
  rcases eq_or_ne d 0 with rfl | hd0
  · exact ⟨0, by simp [mkLWEKeySwitch, MKLWECiphertext.phase, mkLWEPhase,
      TFHE.lweKeySwitch_mask, TFHE.lweKeySwitch_body], by simp [mkLWEKSNoiseBound]⟩
  have hkd : k ≠ 0 ∧ d ≠ 0 := ⟨hk0, hd0⟩
  have : NeZero q := ⟨(hq_pos hkd).ne'⟩
  let e_i (i : Fin k) : ℤ := TFHE.lweKSNoise b_ks (ct.masks i) (e_ksk i)
  refine ⟨∑ i : Fin k, e_i i, ?_, ?_⟩
  · have hterm i : (TFHE.lweKeySwitch b_ks (ksk i) ⟨ct.masks i, 0⟩).body -
        (TFHE.lweKeySwitch b_ks (ksk i) ⟨ct.masks i, 0⟩).mask ⬝ᵥ s_out i =
        -(ct.masks i ⬝ᵥ S_in i) - (e_i i : ZMod q) := by
      simpa only [TFHE.LWECiphertext.phase, zero_sub, e_i] using
        TFHE.phase_lweKeySwitch b_ks (hq_ks hkd) (s_out i) (S_in i) (ksk i) (e_ksk i)
          (hksk i) ⟨ct.masks i, 0⟩
    simp only [MKLWECiphertext.phase, mkLWEPhase, mkLWEKeySwitch, Vector.getElem_ofFn,
      add_sub_assoc, ← Finset.sum_sub_distrib, hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Int.cast_sum]
    ring
  · calc |∑ i : Fin k, e_i i|
        ≤ ∑ i : Fin k, |e_i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_ks : ℕ) : ℤ) :=
          Finset.sum_le_sum fun i _ =>
            TFHE.abs_lweKSNoise_le b_ks B_ks (ct.masks i) (e_ksk i) (heksk i)
      _ = (mkLWEKSNoiseBound k d b_ks ℓ_ks B_ks : ℕ) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mkLWEKSNoiseBound]
          push_cast
          ring

/-! ### 3. Chainable Multi-Key PBS, Bootstrapped Gates, and Boolean Circuits -/

/-- Constant worst-case `ℓ_∞` output noise bound of `mkFullPBS`. -/
@[expose] def mkFullPBSNoiseBound (k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks : ℕ) : ℕ :=
  k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f + mkLWEKSNoiseBound k d b_ks ℓ_ks B_ks

/-- Bundled validity witnesses for `k`-party multi-key TFHE evaluation keys `(pk, bk, ksk)`.
At `k = 0`, gadget completeness conditions are dropped vacuously. -/
structure ValidMKEvalKeys {k d q ℓ n ℓ_ks : ℕ} (b b_ks B_s B_r B_b B_d B_f B_ks : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s : Fin k → Negacyclic ℤ d) (s_in : Fin k → Fin n → Bool)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ)
    (ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks) : Prop where
  /-- Bootstrapping gadget completeness (required only when `k ≠ 0`). -/
  hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b)
  /-- Key-switching gadget completeness (required only when `k ≠ 0`). -/
  hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks)
  /-- Bounded RLWE secret keys. -/
  hs : ∀ i p, |(s i).coeffs p| ≤ B_s
  /-- Valid per-party public keys with bounded errors. -/
  hpk : ∃ eb : Fin k → Fin ℓ → Negacyclic ℤ d,
    (∀ i, IsKSK b (castPoly (s i)) 0 ⟨fun t => ⟨a t, pk i t⟩⟩ (eb i)) ∧
    ∀ i t p, |(eb i t).coeffs p| ≤ B_b
  /-- Valid per-party uni-encrypted binary LWE secrets with bounded randomness and errors. -/
  hbk : ∃ (r : Fin k → Fin n → Negacyclic ℤ d) (ed ef : Fin k → Fin n → Fin ℓ → Negacyclic ℤ d),
    (∀ i j, IsMKUniEnc b a a' (castPoly (s i)) (castPoly (r i j))
      (if s_in i j then 1 else 0) (bk i j) (ed i j) (ef i j)) ∧
    (∀ i j p, |(r i j).coeffs p| ≤ B_r) ∧
    (∀ i j t p, |(ed i j t).coeffs p| ≤ B_d) ∧
    (∀ i j t p, |(ef i j t).coeffs p| ≤ B_f)
  /-- Valid per-party LWE key-switching keys from `(s i).coeffs` back to `binarySecret q (s_in i)`.
  -/
  hksk : ∃ e_ksk : Fin k → Fin d → Fin ℓ_ks → ℤ,
    (∀ i, TFHE.IsLWEKeySwitchKey b_ks (TFHE.binarySecret q (s_in i))
      (castPoly (q := q) (s i)).coeffs (ksk i) (e_ksk i)) ∧
    ∀ i j r, |e_ksk i j r| ≤ (B_ks : ℤ)

/-- Full chainable multi-key TFHE programmable bootstrapping: composes `mkPBS`,
`mkSampleExtract`, `mkLWEKeySwitch`, and `materializeMKLWECt`. -/
@[expose] def mkFullPBS {k d q ℓ n ℓ_ks : ℕ} [NeZero d] (b b_ks : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ)
    (ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : MKLWECiphertext k n q) : MKLWECiphertext k n q :=
  materializeMKLWECt (mkLWEKeySwitch b_ks ksk
    (mkSampleExtract (mkPBS b a a' pk bk f ct.masks ct.body)))

private theorem mkFullPBS_finish_of_br {k d q ℓ n ℓ_ks b b_ks B_s B_r B_b B_d B_f B_ks : ℕ}
    [NeZero d] [NeZero q]
    {a a' : Fin ℓ → Negacyclic (ZMod q) d}
    {s : Fin k → Negacyclic ℤ d} {s_in : Fin k → Fin n → Bool}
    {pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d}
    {bk : Fin k → Fin n → MKUniEnc d q ℓ}
    {ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks}
    (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (e_ksk : Fin k → Fin d → Fin ℓ_ks → ℤ)
    (hksk : ∀ i, TFHE.IsLWEKeySwitchKey b_ks (TFHE.binarySecret q (s_in i))
      (castPoly (q := q) (s i)).coeffs (ksk i) (e_ksk i))
    (heksk : ∀ i j r, |e_ksk i j r| ≤ (B_ks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (ct : MKLWECiphertext k n q) (target : ZMod q)
    (hbr : ∃ e_br : Negacyclic ℤ d,
      ((mkPBS b a a' pk bk f ct.masks ct.body).phase (fun j => castPoly (s j))).coeffs 0 =
        target + (e_br.coeffs 0 : ZMod q) ∧
      ∀ p, |e_br.coeffs p| ≤ (k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f : ℕ)) :
    ∃ e_out : ℤ,
      (mkFullPBS b b_ks a a' pk bk ksk f ct).phase (fun i => TFHE.binarySecret q (s_in i)) =
        target + (e_out : ZMod q) ∧
      |e_out| ≤ (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks : ℕ) := by
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := hbr
  obtain ⟨e_ks, hks_ph, hks_bd⟩ := phase_mkLWEKeySwitch (fun _ => NeZero.pos q) (fun h => hq_ks h.1)
    (fun i => TFHE.binarySecret q (s_in i)) (fun i => (castPoly (q := q) (s i)).coeffs)
    ksk e_ksk hksk heksk (mkSampleExtract (mkPBS b a a' pk bk f ct.masks ct.body))
  refine ⟨e_br.coeffs 0 - e_ks, ?_, ?_⟩
  · rw [mkFullPBS, materializeMKLWECt_eq, hks_ph, phase_mkSampleExtract, hbr_ph, Int.cast_sub]
    ring
  · simpa only [mkFullPBSNoiseBound, Nat.cast_add] using
      (abs_sub (e_br.coeffs 0) e_ks).trans (add_le_add (hbr_bd 0) hks_bd)

private theorem mkFullPBS_phase_eq {k d q ℓ n ℓ_ks b b_ks B_s B_r B_b B_d B_f B_ks : ℕ}
    [NeZero d] [NeZero q]
    {a a' : Fin ℓ → Negacyclic (ZMod q) d}
    {s : Fin k → Negacyclic ℤ d} {s_in : Fin k → Fin n → Bool}
    {pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d}
    {bk : Fin k → Fin n → MKUniEnc d q ℓ}
    {ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks}
    (hkeys : ValidMKEvalKeys b b_ks B_s B_r B_b B_d B_f B_ks a a' s s_in pk bk ksk)
    (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f)
    (ct : MKLWECiphertext k n q) :
    ∃ e_out : ℤ,
      (mkFullPBS b b_ks a a' pk bk ksk f ct).phase (fun i => TFHE.binarySecret q (s_in i)) =
        f (mkLWEPhase (fun i => TFHE.binarySecret (2 * d) (s_in i))
          (fun i j => ZMod.modulusSwitch (2 * d) (ct.masks i j))
          (ZMod.modulusSwitch (2 * d) ct.body)) + (e_out : ZMod q) ∧
      |e_out| ≤ (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks : ℕ) := by
  obtain ⟨eb, hpk, heb⟩ := hkeys.hpk
  obtain ⟨r, ed, ef, hbk, hr, hed, hef⟩ := hkeys.hbk
  obtain ⟨e_ksk, hksk, heksk⟩ := hkeys.hksk
  refine mkFullPBS_finish_of_br hkeys.hq_ks e_ksk hksk heksk f ct _ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨0, ?_, by simp⟩
    simp [mkPBS, mkBlindRotate, MKCiphertext.phase, mkLWEPhase,
      TFHE.coeffs_zero_negacyclicMonomial_mul_testPoly f hf]
  · exact phase_mkBlindRotate_testPoly_coeff0 (hkeys.hq_g hk0) a a' pk s eb hpk hkeys.hs heb
      s_in r bk ed ef hbk hr hed hef _ _ f hf

private theorem mkToFlat_phase {k n q : ℕ} (s_in : Fin k → Fin n → Bool)
    (ct : MKLWECiphertext k n q) :
    (⟨fun t => ct.masks (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2, ct.body⟩ :
        TFHE.LWECiphertext (k * n) q).phase
      (TFHE.binarySecret q fun t => s_in (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) =
      ct.phase (fun i => TFHE.binarySecret q (s_in i)) := by
  simp only [TFHE.LWECiphertext.phase, MKLWECiphertext.phase, mkLWEPhase, dotProduct,
    TFHE.binarySecret]
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

/-- End-to-end correctness of `mkFullPBS`: outputs a dimension-`n` `MKLWECiphertext` under the
original binary secrets `s_in` with phase `f m + e_out` and `|e_out| ≤ mkFullPBSNoiseBound`. -/
theorem mkFullPBS_correct {k d q ℓ n ℓ_ks b b_ks B_s B_r B_b B_d B_f B_ks : ℕ}
    [NeZero d] [NeZero q]
    {a a' : Fin ℓ → Negacyclic (ZMod q) d}
    {s : Fin k → Negacyclic ℤ d} {s_in : Fin k → Fin n → Bool}
    {pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d}
    {bk : Fin k → Fin n → MKUniEnc d q ℓ}
    {ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks}
    (hkeys : ValidMKEvalKeys b b_ks B_s B_r B_b B_d B_f B_ks a a' s s_in pk bk ksk)
    (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f)
    (ct : MKLWECiphertext k n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct.phase (fun i => TFHE.binarySecret q (s_in i)) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + k_wrap * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (mkFullPBS b b_ks a a' pk bk ksk f ct).phase (fun i => TFHE.binarySecret q (s_in i)) =
        f m + (e_out : ZMod q) ∧
      |e_out| ≤ (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks : ℕ) := by
  obtain ⟨eb, hpk, heb⟩ := hkeys.hpk
  obtain ⟨r, ed, ef, hbk, hr, hed, hef⟩ := hkeys.hbk
  obtain ⟨e_ksk, hksk, heksk⟩ := hkeys.hksk
  refine mkFullPBS_finish_of_br hkeys.hq_ks e_ksk hksk heksk f ct (f m) ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨μ_ms, hms_ph, hms_bd⟩ := TFHE.phase_lweModSwitch_error_le (q' := 2 * d)
      (NeZero.pos q) (Fin.elim0 : Fin 0 → Bool) ⟨Fin.elim0, ct.body⟩ μ_q
      (by simpa [TFHE.LWECiphertext.phase, MKLWECiphertext.phase, mkLWEPhase] using hct)
    have : NeZero (2 * d) := ⟨(Nat.mul_pos two_pos (NeZero.pos d)).ne'⟩
    obtain ⟨δ, hδ, hμ_eq⟩ := TFHE.exists_offset_mod_eq (M := 2 * d) μ_ms m ((2 * d : ℚ) / q * μ_q)
      tol ((1 + ((0 : ℕ) : ℚ)) / 2)
      (by simpa [BitString.weight_eq_sum_toNat] using hms_bd)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htol)
    have hb_ms : ZMod.modulusSwitch (2 * d) ct.body = m + (δ : ZMod (2 * d)) := by
      simpa [TFHE.LWECiphertext.phase, TFHE.lweModSwitch_body] using hms_ph.trans hμ_eq
    refine ⟨0, ?_, by simp⟩
    simp only [mkPBS, mkBlindRotate, Fin.foldl_zero, MKCiphertext.phase, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, TFHE.coeffs_zero_negacyclicMonomial_mul_testPoly f hf,
      Negacyclic.coeffs_zero, Pi.zero_apply, Int.cast_zero, add_zero, hb_ms]
    exact hflat δ (by simpa using hδ)
  · exact mkPBS_correct (hkeys.hq_g hk0) a a' pk s eb hpk hkeys.hs heb s_in r bk ed ef
      hbk hr hed hef f hf ct.masks ct.body m μ_q tol hct htol hflat

/-- Affine shifted-sum multi-key LWE ciphertext fed to `mkFullPBS` for a `TFHE.BootBinGate`. -/
@[expose] def mkBootBinGateAffine {k n q : ℕ} (ct₁ ct₂ : MKLWECiphertext k n q) :
    TFHE.BootBinGate → MKLWECiphertext k n q
  | .and =>
      { masks := fun i => ct₁.masks i + ct₂.masks i
        body := ct₁.body + ct₂.body - ((q / 8 : ℕ) : ZMod q) }
  | .or =>
      { masks := fun i => ct₁.masks i + ct₂.masks i
        body := ct₁.body + ct₂.body + ((q / 8 : ℕ) : ZMod q) }
  | .xor =>
      { masks := fun i => 2 • (ct₁.masks i + ct₂.masks i)
        body := 2 • (ct₁.body + ct₂.body) + ((2 * (q / 8) : ℕ) : ZMod q) }

/-- Bootstrapped multi-key binary gate (`and`, `or`, `xor`) via a single `mkFullPBS` call. -/
@[expose] def mkBootBinGate {k d q ℓ n ℓ_ks : ℕ} [NeZero d] (b b_ks : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ)
    (ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks)
    (op : TFHE.BootBinGate) (ct₁ ct₂ : MKLWECiphertext k n q) : MKLWECiphertext k n q :=
  mkFullPBS b b_ks a a' pk bk ksk (TFHE.signLUT d q) (mkBootBinGateAffine ct₁ ct₂ op)

/-- Correctness and noise refresh for multi-key `mkBootBinGate` (`and`, `or`, `xor`) under `8 ∣ q`
and `op.marginOK d q B (∑ i, BitString.weight (s_in i))`. -/
theorem encryptsBool_mkBootBinGate {k d q ℓ n ℓ_ks B : ℕ} [NeZero d]
    {b b_ks B_s B_r B_b B_d B_f B_ks : ℕ}
    {a a' : Fin ℓ → Negacyclic (ZMod q) d}
    {s : Fin k → Negacyclic ℤ d} {s_in : Fin k → Fin n → Bool}
    {pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d}
    {bk : Fin k → Fin n → MKUniEnc d q ℓ}
    {ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks}
    (hq8 : 8 ∣ q)
    (hkeys : ValidMKEvalKeys b b_ks B_s B_r B_b B_d B_f B_ks a a' s s_in pk bk ksk)
    (op : TFHE.BootBinGate) (hmargin : op.marginOK d q B (∑ i, BitString.weight (s_in i)))
    {ct₁ ct₂ : MKLWECiphertext k n q} {b₁ b₂ : Bool}
    (h₁ : MKEncryptsBool q s_in B ct₁ b₁) (h₂ : MKEncryptsBool q s_in B ct₂ b₂) :
    MKEncryptsBool q s_in (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks)
      (mkBootBinGate b b_ks a a' pk bk ksk op ct₁ ct₂) (op.eval b₁ b₂) := by
  have hq : 0 < q := by
    cases op <;> unfold TFHE.BootBinGate.marginOK at hmargin <;>
      exact Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hmargin)
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨e₁, hp₁, he₁⟩ := h₁
  obtain ⟨e₂, hp₂, he₂⟩ := h₂
  let s_flat : Fin (k * n) → Bool :=
    fun t => s_in (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let f₁ : TFHE.LWECiphertext (k * n) q :=
    ⟨fun t => ct₁.masks (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2, ct₁.body⟩
  let f₂ : TFHE.LWECiphertext (k * n) q :=
    ⟨fun t => ct₂.masks (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2, ct₂.body⟩
  have hwt : BitString.weight s_flat = ∑ i, BitString.weight (s_in i) := by
    simp only [BitString.weight_eq_sum_toNat, s_flat]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  let ct_aff := mkBootBinGateAffine ct₁ ct₂ op
  have hf_aff : op.affineInput f₁ f₂ =
      ⟨fun t => ct_aff.masks (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2,
       ct_aff.body⟩ := by
    cases op <;> ext <;>
      simp [ct_aff, TFHE.BootBinGate.affineInput, mkBootBinGateAffine, TFHE.shiftLWECt,
        f₁, f₂, sub_eq_add_neg]
  have hsign := op.signLUT_modSwitch_eq hq8 (hwt.symm ▸ hmargin)
    ((mkToFlat_phase s_in ct₁).trans hp₁) ((mkToFlat_phase s_in ct₂).trans hp₂) he₁ he₂
  have hms_eq : mkLWEPhase (fun i => TFHE.binarySecret (2 * d) (s_in i))
      (fun i j => ZMod.modulusSwitch (2 * d) (ct_aff.masks i j))
      (ZMod.modulusSwitch (2 * d) ct_aff.body) =
      (TFHE.lweModSwitch (2 * d) (op.affineInput f₁ f₂)).phase (TFHE.binarySecret (2 * d) s_flat) :=
    by
    rw [hf_aff]
    have hmask : (TFHE.lweModSwitch (2 * d)
        ⟨fun t => ct_aff.masks (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2,
         ct_aff.body⟩).mask =
        fun t => ZMod.modulusSwitch (2 * d)
          (ct_aff.masks (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) :=
      funext fun t => TFHE.lweModSwitch_mask (2 * d) _ t
    rw [TFHE.LWECiphertext.phase, hmask, TFHE.lweModSwitch_body]
    exact (mkToFlat_phase s_in
      ⟨fun i j => ZMod.modulusSwitch (2 * d) (ct_aff.masks i j),
       ZMod.modulusSwitch (2 * d) ct_aff.body⟩).symm
  obtain ⟨e_out, hout_ph, hout_bd⟩ := mkFullPBS_phase_eq hkeys (TFHE.signLUT d q)
    TFHE.isNegacyclicLUT_signLUT ct_aff
  exact ⟨e_out, by rw [mkBootBinGate, hout_ph, hms_eq, hsign, Int.cast_add], hout_bd⟩

/-- Homomorphic interpretation of `Cslib.Circuits.Boolean.signature` on `MKLWECiphertext k n q`.
Constants are noiseless trivial ciphertexts and `.not` negates all masks and the body (zero
bootstrapping); `.and` and `.or` delegate to `mkBootBinGate`. -/
@[expose] def mkBootInterpretation {k d q ℓ n ℓ_ks : ℕ} [NeZero d] (b b_ks : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ)
    (ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks) :
    Interpretation Boolean.signature (MKLWECiphertext k n q)
  | .const bit, _ => ⟨0, (TFHE.boolPhase q bit : ZMod q)⟩
  | .not, x => ⟨-(x 0).masks, -(x 0).body⟩
  | .and, x => mkBootBinGate b b_ks a a' pk bk ksk .and (x 0) (x 1)
  | .or, x => mkBootBinGate b b_ks a a' pk bk ksk .or (x 0) (x 1)

/-- Gate correctness and noise refresh for every operation in `Cslib.Circuits.Boolean.Op`.
Divisibility `8 ∣ q`, evaluation-key validity, and the margin check are required only for the
bootstrapped gates `.and` and `.or`; `.const` and `.not` hold for arbitrary `q` and keys. -/
theorem encryptsBool_mkBootInterpretation {k d q ℓ n ℓ_ks B : ℕ} [NeZero d]
    {b b_ks B_s B_r B_b B_d B_f B_ks : ℕ}
    {a a' : Fin ℓ → Negacyclic (ZMod q) d}
    {s : Fin k → Negacyclic ℤ d} {s_in : Fin k → Fin n → Bool}
    {pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d}
    {bk : Fin k → Fin n → MKUniEnc d q ℓ}
    {ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks}
    (op : Boolean.Op)
    (hq8 : op = .and ∨ op = .or → 8 ∣ q)
    (hkeys : op = .and ∨ op = .or →
      ValidMKEvalKeys b b_ks B_s B_r B_b B_d B_f B_ks a a' s s_in pk bk ksk)
    (hmargin : op = .and ∨ op = .or →
      TFHE.BootBinGate.and.marginOK d q B (∑ i, BitString.weight (s_in i)))
    (args : Fin (Boolean.signature.Arity op) → MKLWECiphertext k n q)
    (bits : Fin (Boolean.signature.Arity op) → Bool)
    (hargs : ∀ i, MKEncryptsBool q s_in B (args i) (bits i)) :
    MKEncryptsBool q s_in
      (TFHE.gateOutputNoise B
        (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks) op)
      (mkBootInterpretation b b_ks a a' pk bk ksk op args)
      (Boolean.interpretation op bits) := by
  cases op with
  | const bit =>
    exact ⟨0, by simp [mkBootInterpretation, Boolean.interpretation, MKLWECiphertext.phase,
      mkLWEPhase], by simp⟩
  | not =>
    obtain ⟨e, hph, he⟩ := hargs 0
    refine ⟨-e, ?_, by simpa only [TFHE.gateOutputNoise, abs_neg] using he⟩
    simp only [mkBootInterpretation, Boolean.interpretation, MKLWECiphertext.phase, mkLWEPhase,
      Pi.neg_apply, neg_dotProduct, Finset.sum_neg_distrib]
    rw [show -(args 0).body - -∑ i, (args 0).masks i ⬝ᵥ TFHE.binarySecret q (s_in i) =
      -((args 0).phase (fun i => TFHE.binarySecret q (s_in i))) by
        simp only [MKLWECiphertext.phase, mkLWEPhase]
        ring, hph]
    cases bits 0 <;> simp only [TFHE.boolPhase, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, Int.cast_add, Int.cast_neg] <;> ring
  | and =>
    exact encryptsBool_mkBootBinGate (hq8 (.inl rfl)) (hkeys (.inl rfl)) .and
      (hmargin (.inl rfl)) (hargs 0) (hargs 1)
  | or =>
    exact encryptsBool_mkBootBinGate (hq8 (.inr rfl)) (hkeys (.inr rfl)) .or
      (hmargin (.inr rfl)) (hargs 0) (hargs 1)

private theorem mkEncryptsBool_mono {q k n B₁ B₂ : ℕ} {s_in : Fin k → Fin n → Bool}
    {ct : MKLWECiphertext k n q} {b : Bool} (hle : B₁ ≤ B₂) (h : MKEncryptsBool q s_in B₁ ct b) :
    MKEncryptsBool q s_in B₂ ct b :=
  let ⟨e, hph, he⟩ := h
  ⟨e, hph, he.trans (Nat.cast_le.mpr hle)⟩

/-- Depth-independent wire invariant for arbitrary straight-line multi-key Boolean programs. -/
theorem encryptsBool_mkProgram_trace {k d q ℓ n ℓ_ks n_in g B_init : ℕ} [NeZero d]
    {b b_ks B_s B_r B_b B_d B_f B_ks : ℕ}
    {a a' : Fin ℓ → Negacyclic (ZMod q) d}
    {s : Fin k → Negacyclic ℤ d} {s_in : Fin k → Fin n → Bool}
    {pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d}
    {bk : Fin k → Fin n → MKUniEnc d q ℓ}
    {ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks}
    (hq8 : 8 ∣ q)
    (hkeys : ValidMKEvalKeys b b_ks B_s B_r B_b B_d B_f B_ks a a' s s_in pk bk ksk)
    (hmargin : TFHE.BootBinGate.and.marginOK d q
      (max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks))
      (∑ i, BitString.weight (s_in i)))
    (p : Program Boolean.signature n_in g)
    (cts : Fin n_in → MKLWECiphertext k n q) (bits : Fin n_in → Bool)
    (hcts : ∀ i, MKEncryptsBool q s_in B_init (cts i) (bits i))
    (w : Wire n_in g) :
    MKEncryptsBool q s_in
      (max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks))
      (p.trace (mkBootInterpretation b b_ks a a' pk bk ksk) cts w)
      (p.trace Boolean.interpretation bits w) := by
  set B_eff := max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks)
  refine p.trace_rel (MKEncryptsBool q s_in B_eff)
    (fun i => mkEncryptsBool_mono (le_max_left _ _) (hcts i))
    (fun idx args bs h => mkEncryptsBool_mono
      (by cases (p.lines idx).op <;> simp [TFHE.gateOutputNoise, B_eff])
      (encryptsBool_mkBootInterpretation (p.lines idx).op (fun _ => hq8) (fun _ => hkeys)
        (fun _ => hmargin) args bs h)) w

/-- End-to-end 1-round smudged decoding correctness for arbitrary-depth multi-key De Morgan
Boolean circuits. -/
theorem mkDecodeBool_circuit_eval {k d q ℓ n ℓ_ks n_in n_out B_init B_sm : ℕ} [NeZero d]
    {b b_ks B_s B_r B_b B_d B_f B_ks : ℕ}
    {a a' : Fin ℓ → Negacyclic (ZMod q) d}
    {s : Fin k → Negacyclic ℤ d} {s_in : Fin k → Fin n → Bool}
    {pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d}
    {bk : Fin k → Fin n → MKUniEnc d q ℓ}
    {ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks}
    (hq8 : 8 ∣ q)
    (hkeys : ValidMKEvalKeys b b_ks B_s B_r B_b B_d B_f B_ks a a' s s_in pk bk ksk)
    (hmargin : TFHE.BootBinGate.and.marginOK d q
      (max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks))
      (∑ i, BitString.weight (s_in i)))
    (e_sm : Fin k → ℤ) (hsm : ∀ i, |e_sm i| ≤ (B_sm : ℤ))
    (hdec_budget : max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks) +
      k * B_sm < q / 8)
    (c : Circuit Boolean.signature n_in n_out)
    (cts : Fin n_in → MKLWECiphertext k n q) (bits : Fin n_in → Bool)
    (hcts : ∀ i, MKEncryptsBool q s_in B_init (cts i) (bits i))
    (j : Fin n_out) :
    let ct_out := c.eval (mkBootInterpretation b b_ks a a' pk bk ksk) cts j
    mkLWEDecodeBool q ct_out
      (fun i => mkLWEPartial i ct_out (TFHE.binarySecret q (s_in i)) (e_sm i)) =
      c.eval Boolean.interpretation bits j :=
  mkLWEDecodeBool_of_encryptsBool e_sm hsm hdec_budget
    (encryptsBool_mkProgram_trace hq8 hkeys hmargin c.program cts bits hcts (c.outputs j))

/-! ### 4. Non-Degenerate, Gate, and Boundary Witnesses -/

private abbrev witQ : ℕ := 1048576

private def witS : Fin 2 → Negacyclic ℤ 8 :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 1, 0, 1, -1, 0],
    Negacyclic.ofCoeffs ![0, 1, 1, -1, 1, 0, 0, -1]]

private def witSIn : Fin 2 → Fin 1 → Bool := ![![true], ![false]]

private def witR : Fin 2 → Fin 1 → Negacyclic ℤ 8 :=
  fun _ _ => Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, 1, -1]

private def witE : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, 0, -1, 0, 1, 0, 0, -1]

private def witA : Fin 20 → Negacyclic (ZMod witQ) 8 :=
  fun t => Negacyclic.ofCoeffs ![(t.val + 1 : ℕ), 0, 2, 0, 1, 0, 0, 3]

private def witA' : Fin 20 → Negacyclic (ZMod witQ) 8 :=
  fun t => Negacyclic.ofCoeffs ![3, (t.val + 1 : ℕ), 0, 1, 0, 2, 0, 0]

private def witPK : Fin 2 → Fin 20 → Negacyclic (ZMod witQ) 8 :=
  fun i t => witA t * castPoly (witS i) + castPoly witE

private def witBK : Fin 2 → Fin 1 → MKUniEnc 8 witQ 20 := fun i j =>
  { dVec := fun t => witA t * castPoly (witR i j) +
      (2 ^ (t.val * 1) : ZMod witQ) • (if witSIn i j then 1 else 0) + castPoly witE
    fVec := fun t => witA' t * castPoly (witS i) +
      (2 ^ (t.val * 1) : ZMod witQ) • castPoly (witR i j) + castPoly witE }

private def witAKs (i : Fin 2) (j : Fin 8) (t : Fin 20) : Fin 1 → ZMod witQ :=
  fun _ => ((i.val + 1) * (j.val + 1) * (t.val + 1) : ℕ)

private def witKSK : Fin 2 → TFHE.LWEKeySwitchKey 8 1 witQ 20 := fun i =>
  ⟨fun j t =>
    ⟨witAKs i j t,
      witAKs i j t ⬝ᵥ TFHE.binarySecret witQ (witSIn i) +
        (2 ^ (t.val * 1) : ZMod witQ) * (castPoly (q := witQ) (witS i)).coeffs j + 1⟩⟩

private theorem witHKeys :
    ValidMKEvalKeys 1 1 1 1 1 1 1 1 witA witA' witS witSIn witPK witBK witKSK :=
  { hq_g := fun _ => by decide
    hq_ks := fun _ => by decide
    hs := fun i p => by fin_cases i <;> fin_cases p <;> simp only [witS] <;> decide
    hpk := ⟨fun _ _ => witE,
      fun _ _ => by
        simp only [witPK, Ciphertext.phase, smul_zero, zero_add]
        ring,
      fun _ _ p => by fin_cases p <;> simp only [witE, Negacyclic.coeffs_ofCoeffs] <;> decide⟩
    hbk := ⟨witR, fun _ _ _ => witE, fun _ _ _ => witE,
      fun _ _ => ⟨fun _ => by
          simp only [witBK, Ciphertext.phase]
          ring,
        fun _ => by
          simp only [witBK, Ciphertext.phase]
          ring⟩,
      fun _ _ p => by fin_cases p <;> simp only [witR, Negacyclic.coeffs_ofCoeffs] <;> decide,
      fun _ _ _ p => by fin_cases p <;> simp only [witE, Negacyclic.coeffs_ofCoeffs] <;> decide,
      fun _ _ _ p => by fin_cases p <;> simp only [witE, Negacyclic.coeffs_ofCoeffs] <;> decide⟩
    hksk := ⟨fun _ _ _ => 1,
      fun _ _ _ => by
        simp only [witKSK, TFHE.LWECiphertext.phase, Int.cast_one]
        ring,
      fun _ _ _ => by simp⟩ }

private theorem witWt : ∑ i : Fin 2, BitString.weight (witSIn i) = 1 := by
  simp [Fin.sum_univ_two, witSIn, BitString.weight_eq_sum_toNat]

private def witCt₁ : MKLWECiphertext 2 1 witQ := ⟨![fun _ => 17, fun _ => 23], 131090⟩
private def witCt₂ : MKLWECiphertext 2 1 witQ := ⟨![fun _ => 29, fun _ => 31], 131100⟩
private def witCt₃ : MKLWECiphertext 2 1 witQ := ⟨![fun _ => 41, fun _ => 43], 131113⟩

private theorem witH1 : MKEncryptsBool witQ witSIn 1 witCt₁ true := ⟨1, by decide, by decide⟩
private theorem witH2 : MKEncryptsBool witQ witSIn 1 witCt₂ true := ⟨-1, by decide, by decide⟩
private theorem witH3 : MKEncryptsBool witQ witSIn 1 witCt₃ true := ⟨0, by decide, by decide⟩

-- Witness 1 (Chained 2-party depth-2 Boolean circuit): `k = 2, n = 1, d = 8, q = 2 ^ 20`,
-- `b = b_ks = 1, ℓ = ℓ_ks = 20`, distinct nonzero ternary RLWE secrets `witS 0 ≠ witS 1`, distinct
-- binary LWE secrets `witSIn 0 ≠ witSIn 1`, nonzero LWE masks in `witKSK` and `witCt₁..₃`, and
-- nonzero PK/BK/KSK/smudging errors (`B_* = 1`), evaluating `NAND(AND(true, true), true) = false`.
private example :
    let p0 : Program Boolean.signature 3 0 := .empty
    let p1 := p0.gate ⟨.and, ![.input 0, .input 1]⟩
    let p2 := p1.gate ⟨.and, ![.gate 0, .input 2]⟩
    let c : Circuit Boolean.signature 3 1 := ⟨p2.gate ⟨.not, ![.gate 1]⟩, ![.gate 2]⟩
    let cts : Fin 3 → MKLWECiphertext 2 1 witQ := ![witCt₁, witCt₂, witCt₃]
    let e_sm : Fin 2 → ℤ := ![1, -1]
    let out := c.eval (mkBootInterpretation 1 1 witA witA' witPK witBK witKSK) cts 0
    witS 0 ≠ witS 1 ∧ witSIn 0 ≠ witSIn 1 ∧
      witAKs 0 0 0 0 ≠ 0 ∧ witAKs 1 0 0 0 ≠ 0 ∧
      witCt₁.masks 0 0 ≠ 0 ∧ witCt₁.masks 1 0 ≠ 0 ∧
      mkLWEDecodeBool witQ out
        (fun i => mkLWEPartial i out (TFHE.binarySecret witQ (witSIn i)) (e_sm i)) = false := by
  intro p0 p1 p2 c cts e_sm out
  have hmargin : TFHE.BootBinGate.and.marginOK 8 witQ
      (max 1 (mkFullPBSNoiseBound 2 1 8 1 20 1 1 1 1 1 1 20 1))
      (∑ i : Fin 2, BitString.weight (witSIn i)) := by
    rw [witWt]
    simp only [TFHE.BootBinGate.marginOK, mkFullPBSNoiseBound, mkExtProdNoiseBound,
      mkLWEKSNoiseBound]
    norm_num [witQ]
  have hcts : ∀ i, MKEncryptsBool witQ witSIn 1 (cts i) true := fun i => by
    fin_cases i
    · exact witH1
    · exact witH2
    · exact witH3
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    mkDecodeBool_circuit_eval (B_sm := 1) (by decide) witHKeys hmargin e_sm
      (fun i => by fin_cases i <;> decide)
      (by
        simp only [mkFullPBSNoiseBound, mkExtProdNoiseBound, mkLWEKSNoiseBound]
        norm_num [witQ])
      c cts (fun _ => true) hcts 0⟩

-- Witness 2 (All `BootBinGate` operations and zero-noise `.not`): `and`, `or`, `xor` on
-- `(true, true)` with nonzero masks plus `.not` preserving noise bound `1` directly.
private example :
    let B_pbs := mkFullPBSNoiseBound 2 1 8 1 20 1 1 1 1 1 1 20 1
    MKEncryptsBool witQ witSIn B_pbs
        (mkBootBinGate 1 1 witA witA' witPK witBK witKSK .and witCt₁ witCt₂) true ∧
      MKEncryptsBool witQ witSIn B_pbs
        (mkBootBinGate 1 1 witA witA' witPK witBK witKSK .or witCt₁ witCt₂) true ∧
      MKEncryptsBool witQ witSIn B_pbs
        (mkBootBinGate 1 1 witA witA' witPK witBK witKSK .xor witCt₁ witCt₂) false ∧
      MKEncryptsBool witQ witSIn 1
        (mkBootInterpretation 1 1 witA witA' witPK witBK witKSK .not ![witCt₁]) false := by
  intro B_pbs
  have hm_and :
      TFHE.BootBinGate.and.marginOK 8 witQ 1 (∑ i : Fin 2, BitString.weight (witSIn i)) := by
    rw [witWt]
    simp only [TFHE.BootBinGate.marginOK]
    norm_num [witQ]
  have hm_or :
      TFHE.BootBinGate.or.marginOK 8 witQ 1 (∑ i : Fin 2, BitString.weight (witSIn i)) := by
    rw [witWt]
    simp only [TFHE.BootBinGate.marginOK]
    norm_num [witQ]
  have hm_xor :
      TFHE.BootBinGate.xor.marginOK 8 witQ 1 (∑ i : Fin 2, BitString.weight (witSIn i)) := by
    rw [witWt]
    simp only [TFHE.BootBinGate.marginOK]
    norm_num [witQ]
  exact ⟨encryptsBool_mkBootBinGate (by decide) witHKeys .and hm_and witH1 witH2,
    encryptsBool_mkBootBinGate (by decide) witHKeys .or hm_or witH1 witH2,
    encryptsBool_mkBootBinGate (by decide) witHKeys .xor hm_xor witH1 witH2,
    encryptsBool_mkBootInterpretation (B_s := 1) (B_r := 1) (B_b := 1) (B_d := 1) (B_f := 1)
      (B_ks := 1) (s := witS) .not (by simp) (by simp) (by simp)
      ![witCt₁] ![true] (Fin.forall_fin_one.mpr witH1)⟩

-- Witness 3 (`k = 0` and `d = 0` boundaries): zero key-switching noise and zero
-- `mkFullPBSNoiseBound` at `k = 0` (and zero key-switching noise at `d = 0`) for arbitrary `q`,
-- `ℓ_ks`, `b_ks`, `B_ks`, with no positivity or gadget completeness assumptions.
private example {k d n q ℓ_ks b_ks B_ks : ℕ}
    (ksk0 : Fin 0 → TFHE.LWEKeySwitchKey d n q ℓ_ks) (ct0 : MKLWECiphertext 0 d q)
    (s_out : Fin k → Fin n → ZMod q) (kskd : Fin k → TFHE.LWEKeySwitchKey 0 n q ℓ_ks)
    (ctd : MKLWECiphertext k 0 q) :
    mkLWEKSNoiseBound 0 d b_ks ℓ_ks B_ks = 0 ∧
      mkFullPBSNoiseBound 0 n d 1 1 1 1 1 1 1 b_ks ℓ_ks B_ks = 0 ∧
      (∃ e_ks : ℤ,
        (mkLWEKeySwitch b_ks ksk0 ct0).phase Fin.elim0 = ct0.phase Fin.elim0 - (e_ks : ZMod q) ∧
        e_ks = 0) ∧
      ∃ e_d : ℤ,
        (mkLWEKeySwitch b_ks kskd ctd).phase s_out = ctd.phase (fun _ => Fin.elim0) - (e_d : ZMod q)
          ∧ e_d = 0 := by
  obtain ⟨e_ks, hph, hbd⟩ := phase_mkLWEKeySwitch (k := 0) (B_ks := B_ks)
    (fun h => absurd rfl h.1) (fun h => absurd rfl h.1) Fin.elim0 Fin.elim0 ksk0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) ct0
  obtain ⟨e_d, hphd, hbdd⟩ := phase_mkLWEKeySwitch (d := 0) (B_ks := B_ks)
    (fun h => absurd rfl h.2) (fun h => absurd rfl h.2) s_out (fun _ => Fin.elim0) kskd
    (fun _ => Fin.elim0) (fun _ j => j.elim0) (fun _ j => j.elim0) ctd
  exact ⟨by simp [mkLWEKSNoiseBound], by simp [mkFullPBSNoiseBound, mkLWEKSNoiseBound],
    ⟨e_ks, hph, by simpa [mkLWEKSNoiseBound] using hbd⟩,
    ⟨e_d, hphd, by simpa [mkLWEKSNoiseBound] using hbdd⟩⟩

-- Witness 4 (Odd `q = 9` boundary for `.const` and `.not`): neither `8 ∣ q` nor valid evaluation
-- keys nor a bootstrapping margin are required for zero-bootstrapping ops.
private example {k d ℓ n ℓ_ks B : ℕ} [NeZero d]
    (b b_ks : ℕ) (a a' : Fin ℓ → Negacyclic (ZMod 9) d)
    (s_in : Fin k → Fin n → Bool) (pk : Fin k → Fin ℓ → Negacyclic (ZMod 9) d)
    (bk : Fin k → Fin n → MKUniEnc d 9 ℓ) (ksk : Fin k → TFHE.LWEKeySwitchKey d n 9 ℓ_ks)
    (ct : MKLWECiphertext k n 9) (bit : Bool) (hct : MKEncryptsBool 9 s_in B ct bit) :
    ¬ (8 ∣ 9) ∧
      MKEncryptsBool 9 s_in 0
        (mkBootInterpretation b b_ks a a' pk bk ksk (.const false) Fin.elim0) false ∧
      MKEncryptsBool 9 s_in B
        (mkBootInterpretation b b_ks a a' pk bk ksk .not ![ct]) (!bit) :=
  ⟨by decide,
    encryptsBool_mkBootInterpretation (B := 0) (B_s := 0) (B_r := 0) (B_b := 0) (B_d := 0)
      (B_f := 0) (B_ks := 0) (s := fun _ => 0) (.const false) (by simp) (by simp) (by simp)
      Fin.elim0 Fin.elim0 (fun i => i.elim0),
    encryptsBool_mkBootInterpretation (B_s := 0) (B_r := 0) (B_b := 0) (B_d := 0) (B_f := 0)
      (B_ks := 0) (s := fun _ => 0) .not (by simp) (by simp) (by simp)
      ![ct] ![bit] (Fin.forall_fin_one.mpr hct)⟩

end Cslib.Crypto.RLWE.MultiKey
