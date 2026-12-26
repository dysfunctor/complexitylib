/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Automorphism
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.CKKS.BSGSLinear
import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Key Packed BSGS Diagonal Linear Transforms

Formalizes non-interactive multi-key baby-step / giant-step (BSGS) homomorphic diagonal linear
transforms over `MKCiphertext n (2 ^ m) q` for packed BGV, BFV, and CKKS, reusing the shared
plaintext action `RLWE.bsgsPoly`, `MKCiphertext.mulConst`, `mkAutomorphKeySwitch`,
`CKKS.canonicalEmbed_bsgsPoly_eq_mulVec`, and `mkMultiCombine_closeTo_of_ne_univ` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [SmartVercauteren2014]):

1. **Shift-`0`-skipping multi-key rotation step (`mkRotStep`, `mkRotStep_zero`,
   `mkRotStep_of_ne_zero`)**: returns `ct` unchanged without key switching when `r = 0`, and
   otherwise invokes `mkAutomorphKeySwitch` with `Nat.powMod 5 r (2 * 2 ^ m)`.
2. **Multi-key BSGS diagonal transform (`mkBsgsDiag`, `mkBsgsKsNoiseBound`,
   `mkBsgsDiag_phase_and_noise_le`)**: factors `n₂ * n₁` diagonals into `n₁` baby steps (tabulated
   once in a `Vector` so each rotation runs once, not `n₂` times), inner plaintext-diagonal sums
   via `MKCiphertext.mulConst`, and `n₂` giant steps (each tabulated once in a `Vector`), using
   only `(n₁ - 1) + (n₂ - 1)` per-party rotation keys instead of `n₁ * n₂ - 1`. Modulus premises
   are sharply guarded on `n ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) →`.
3. **Packed SIMD BGV, BFV, and CKKS decryption (`batchEquiv_mkBsgsDiag_bgvDecrypt`,
   `batchEquiv_mkBsgsDiag_bfvDecrypt`, `mkBsgsDiag_ckksDecrypt_error_le`)**: instantiates
   `mkBsgsDiag_phase_and_noise_le` at `η = t` (BGV) and `η = 1` (BFV, CKKS) under 1-round smudged
   partial decryption to certify per-row `h × h` matrix-vector products (BGV/BFV) and slotwise
   complex matrix-vector approximation (CKKS), stated directly in terms of pre-rotated integer
   diagonals matching `CslibFrontier.Crypto.Computational.RLWE.CKKS.BSGSLinear`.
4. **Multi-query proper-coalition smudging simulation
   (`mkBsgsDiag_multiCombine_closeTo_of_ne_univ`)**: composes `mkBsgsDiag_phase_and_noise_le` with
   `mkMultiCombine_closeTo_of_ne_univ` for any proper corrupt coalition `C ≠ Finset.univ` and `Q`
   transformed ciphertexts, guarding active key, modulus, and `hC` premises on `Q ≠ 0 →`.

## Scope

* All results are deterministic worst-case base-`2 ^ b` gadget `ℓ_∞` bounds and non-adaptive
  statistical smudging bounds over `MKCiphertext n (2 ^ m) q`. `mkBsgsDiag` tabulates baby steps
  and giant steps in `Vector`s and materializes inner and outer sums via `RLWE.materializePoly`
  to avoid recomputing rotations across iterations; no asymptotic runtime claim or compiled
  benchmark certificate is made.
* Contrast with `CslibFrontier/Crypto/Computational/RLWE/BSGS.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/BSGSLinear.lean` (single-key BSGS),
  `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean` (single-key CRT BFV/BGV
  linear transforms), and `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Automorphism.lean`
  (single multi-key automorphism key-switch).
* Cross-row slot swaps, approximate diagonal encodings, RNS decompositions, hoisting, and
  computational RLWE security are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkRotStep`: multi-key rotation by `τ_{5 ^ r}` (skipping key
  switching at `r = 0` and reducing the exponent via `Nat.powMod`).
* `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiag`: `Vector`-tabulated multi-key BSGS homomorphic diagonal
  transform with `n₁` baby steps and `n₂` giant steps.
* `Cslib.Crypto.RLWE.MultiKey.mkBsgsKsNoiseBound`: worst-case `ℓ_∞` key-switching noise bound
  `(n₂ * (n₁ - 1) * d * B_diag + (n₂ - 1)) * mkAutomorphNoiseBound n d b ℓ B_ksk`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiag_phase_and_noise_le`: unified `η`-scaled phase and
  `ℓ_∞` key-switching noise bound for `mkBsgsDiag`.
* `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkBsgsDiag_bgvDecrypt`,
  `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkBsgsDiag_bfvDecrypt`: slotwise 1-round smudged
  multi-key BGV and BFV decryption correctness for per-row `h × h` linear transforms.
* `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiag_ckksDecrypt_error_le`: slotwise 1-round smudged
  multi-key CKKS approximation error bound for `M.mulVec z`.
* `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiag_multiCombine_closeTo_of_ne_univ`: multi-query
  proper-coalition smudging simulation for `mkBsgsDiag`.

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
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS vol. 7237,
  pp. 465–482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS vol. 7417,
  pp. 850–867, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open scoped NNReal

/-! ### Private Algebraic and Rotation-Step Helpers -/

private theorem bsgsPoly_add_smul_right {m n₁ n₂ : ℕ} (c : ℤ)
    (d : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (a b : Negacyclic ℤ (2 ^ m)) :
    bsgsPoly d (c • a + b) = c • bsgsPoly d a + bsgsPoly d b := by
  simp only [bsgsPoly, map_add, map_zsmul, mul_add, mul_smul_comm, Finset.sum_add_distrib,
    Finset.smul_sum]

private theorem batchEquiv_bsgsPoly_eq_mulVec {m t n₁ n₂ : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic (ZMod t) (2 ^ m))
    (hdiag : ∀ (i : Fin n₂) (j : Fin n₁) (row : Fin 2) (col : Fin (2 ^ m / 2)),
      SlotBatching.batchEquiv hm ζ hprim (preDiag i j) row col =
        M row (col - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (col + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (a : Negacyclic (ZMod t) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    SlotBatching.batchEquiv hm ζ hprim (bsgsPoly preDiag a) row col =
      (M row).mulVec (fun c => SlotBatching.batchEquiv hm ζ hprim a row c) col := by
  have _ : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (halfDim_pos hm)⟩
  have hpre : preDiag = fun (i : Fin n₂) (j : Fin n₁) =>
      SlotBatching.diagPoly hm ζ hprim n₁ i.val j.val M :=
    funext fun i => funext fun j => (SlotBatching.batchEquiv hm ζ hprim).injective <|
      funext fun r => funext fun c => by
        have hlt : i.val * n₁ < 2 ^ m / 2 :=
          hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)
        rw [hdiag, SlotBatching.diagPoly, RingEquiv.apply_symm_apply]
        congr 1
        · exact Fin.ext (by
            simp [SlotBatching.rotCol_val, Fin.sub_def, Nat.mod_eq_of_lt hlt, add_comm])
        · exact Fin.ext (by simp [SlotBatching.rotCol_val, Fin.add_def])
  rw [hpre]
  exact SlotBatching.batchEquiv_bsgsPoly hm ζ hprim hn M a row col

/-! ### 1. Multi-Key Rotation Step and BSGS Diagonal Transform -/

/-- Rotate a multi-key ciphertext `ct` by `τ_{5 ^ r}`, returning `ct` unchanged (without key
switching) when `r = 0` and reducing the Galois exponent modulo `2 * 2 ^ m` via `Nat.powMod`. -/
@[expose] def mkRotStep {n m q : ℕ} (b ℓ r : ℕ) (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : MKCiphertext n (2 ^ m) q) : MKCiphertext n (2 ^ m) q :=
  if r = 0 then ct
  else mkAutomorphKeySwitch b ℓ (Nat.powMod 5 r (2 * 2 ^ m)) (odd_powMod_five m r) rotKeys ct

/-- `mkRotStep` at shift `0` returns the ciphertext unchanged without key switching. -/
@[simp] theorem mkRotStep_zero {n m q : ℕ} (b ℓ : ℕ)
    (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q) :
    mkRotStep b ℓ 0 rotKeys ct = ct := rfl

/-- For `r ≠ 0`, `mkRotStep` agrees with `mkAutomorphKeySwitch` at the unreduced exponent
`5 ^ r`. -/
theorem mkRotStep_of_ne_zero {n m q : ℕ} (b ℓ : ℕ) {r : ℕ} (hr : r ≠ 0)
    (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q) :
    mkRotStep b ℓ r rotKeys ct =
      mkAutomorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) rotKeys ct := by
  simp only [mkRotStep, hr, ↓reduceIte, mkAutomorphKeySwitch, galoisAutomorph_powMod_five]

private theorem mkRotStep_phase_eq {n m q : ℕ} (b ℓ η B_ksk r : ℕ)
    (hq_pos : n ≠ 0 → r ≠ 0 → 0 < q) (hq_decomp : n ≠ 0 → r ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : r ≠ 0 → ∀ p : Fin n, IsKSK b (s p)
      (galoisAutomorph (5 ^ r) (Odd.pow odd_five) (s p)) (rotKeys p)
      fun k => (η : ℤ) • e_rot p k)
    (he_rot : r ≠ 0 → ∀ p k l, |(e_rot p k).coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (mkRotStep b ℓ r rotKeys ct).phase s =
        galoisAutomorph (5 ^ r) (Odd.pow odd_five) (ct.phase s) - castPoly ((η : ℤ) • e_ks) ∧
      (n = 0 ∨ r = 0 → e_ks = 0) ∧
      ∀ l : Fin (2 ^ m), |e_ks.coeffs l| ≤
        if r = 0 then 0 else mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk := by
  by_cases hr : r = 0
  · refine ⟨0, ?_, fun _ => rfl, fun _ => by simp [hr]⟩
    simp only [mkRotStep, hr, ↓reduceIte, pow_zero, galoisAutomorph_one, smul_zero, map_zero,
      sub_zero]
  · obtain ⟨e_ks, hph, hbd⟩ := mkAutomorphKeySwitch_phase_eq b ℓ η B_ksk (5 ^ r)
      (Odd.pow odd_five) (fun hn => hq_pos hn hr) (fun hn => hq_decomp hn hr)
      s rotKeys e_rot (hrot hr) (he_rot hr) ct
    refine ⟨e_ks, ?_, fun h => Negacyclic.ext (funext fun l => by
        rw [Negacyclic.coeffs_zero, Pi.zero_apply]
        simpa [h.resolve_right hr, mkAutomorphNoiseBound] using hbd l),
      fun l => by simpa only [hr, ↓reduceIte] using hbd l⟩
    simpa only [mkRotStep, hr, ↓reduceIte, mkAutomorphKeySwitch, galoisAutomorph_powMod_five]
      using hph

private theorem phase_mkVecSum {n d q k : ℕ} (s : Fin n → Negacyclic (ZMod q) d)
    (f : Fin k → MKCiphertext n d q) :
    let v : Vector (MKCiphertext n d q) k := Vector.ofFn f
    MKCiphertext.phase s
      { masks := fun p => materializePoly (∑ i : Fin k, v[i.val].masks p)
        body := materializePoly (∑ i : Fin k, v[i.val].body) } =
      ∑ i : Fin k, (f i).phase s := by
  intro v
  simp only [v, MKCiphertext.phase, materializePoly_eq, Vector.getElem_ofFn, Fin.eta,
    Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]

/-- `Vector`-tabulated multi-key baby-step / giant-step homomorphic diagonal transform with `n₁`
baby steps `τ_{5 ^ j}` and `n₂` giant steps `τ_{5 ^ (i * n₁)}`, using pre-rotated integer
plaintext diagonals `diagPt`. Each baby-step rotation runs once into a `Vector` before the `n₂`
inner sums, and each giant-step output is tabulated once before summing masks and body. -/
@[expose] def mkBsgsDiag {n m q : ℕ} (b ℓ n₁ n₂ : ℕ)
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : MKCiphertext n (2 ^ m) q) : MKCiphertext n (2 ^ m) q :=
  let baby : Vector (MKCiphertext n (2 ^ m) q) n₁ :=
    Vector.ofFn fun j => mkRotStep b ℓ j.val (babyKeys j) ct
  let inner : Fin n₂ → MKCiphertext n (2 ^ m) q := fun i =>
    let scaled : Vector (MKCiphertext n (2 ^ m) q) n₁ :=
      Vector.ofFn fun j => baby[j.val].mulConst (castPoly (diagPt i j))
    { masks := fun p => materializePoly (∑ j : Fin n₁, scaled[j.val].masks p)
      body := materializePoly (∑ j : Fin n₁, scaled[j.val].body) }
  let giant : Vector (MKCiphertext n (2 ^ m) q) n₂ :=
    Vector.ofFn fun i => mkRotStep b ℓ (i.val * n₁) (giantKeys i) (inner i)
  { masks := fun p => materializePoly (∑ i : Fin n₂, giant[i.val].masks p)
    body := materializePoly (∑ i : Fin n₂, giant[i.val].body) }

/-- Worst-case `ℓ_∞` key-switching noise bound for `mkBsgsDiag`:
`(n₂ * (n₁ - 1) * d * B_diag + (n₂ - 1)) * mkAutomorphNoiseBound n d b ℓ B_ksk`. -/
@[expose] def mkBsgsKsNoiseBound (n d b ℓ B_ksk B_diag n₁ n₂ : ℕ) : ℕ :=
  (n₂ * (n₁ - 1) * d * B_diag + (n₂ - 1)) * mkAutomorphNoiseBound n d b ℓ B_ksk

/-- Unified `η`-scaled phase decomposition and worst-case `ℓ_∞` key-switching noise bound for
`mkBsgsDiag`: yields `e_ks` with `ct_out.phase s = castPoly (bsgsPoly diagPt w + η • e_ks)` and
`‖e_ks‖_∞ ≤ mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂`. All active modulus and key
premises are guarded on the nonzero shifts actually executed. -/
theorem mkBsgsDiag_phase_and_noise_le {n m q n₁ n₂ : ℕ} (b ℓ η B_ksk B_diag : ℕ)
    (hq_pos : n ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → 0 < q)
    (hq_decomp : n ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : n₂ ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (s p))
        (babyKeys j p) fun k => (η : ℤ) • e_baby j p k)
    (hgiant : n₁ ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (s p))
        (giantKeys i p) fun k => (η : ℤ) • e_giant i p k)
    (he_baby : n₂ ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 → ∀ p k l, |(e_baby j p k).coeffs l| ≤ B_ksk)
    (he_giant : n₁ ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 → ∀ p k l, |(e_giant i p k).coeffs l| ≤ B_ksk)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : n ≠ 0 → ∀ i j, j.val ≠ 0 → ∀ l, |(diagPt i j).coeffs l| ≤ B_diag)
    (ct : MKCiphertext n (2 ^ m) q) (w : Negacyclic ℤ (2 ^ m))
    (hph : n₁ ≠ 0 → n₂ ≠ 0 → ct.phase s = castPoly w) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct).phase s =
        castPoly (bsgsPoly diagPt w + (η : ℤ) • e_ks) ∧
      ∀ l : Fin (2 ^ m),
        |e_ks.coeffs l| ≤ mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ := by
  by_cases hn0 : n₁ = 0 ∨ n₂ = 0
  · rcases hn0 with rfl | rfl <;> exact ⟨0, by simp [mkBsgsDiag, bsgsPoly, MKCiphertext.phase,
      materializePoly_eq], by simp⟩
  obtain ⟨hn₁, hn₂⟩ : n₁ ≠ 0 ∧ n₂ ≠ 0 := not_or.mp hn0
  choose e_b hbaby_ph hbaby_z hbaby_bd using fun j : Fin n₁ =>
    mkRotStep_phase_eq b ℓ η B_ksk j.val (fun hn _ => hq_pos hn hn₁ hn₂ (Or.inl (by omega)))
      (fun hn _ => hq_decomp hn hn₁ hn₂ (Or.inl (by omega))) s (babyKeys j) (e_baby j)
      (hbaby hn₂ j) (he_baby hn₂ j) ct
  let baby : Vector _ n₁ := Vector.ofFn fun j => mkRotStep b ℓ j.val (babyKeys j) ct
  let inner (i : Fin n₂) : MKCiphertext n (2 ^ m) q :=
    ⟨fun p => materializePoly (∑ j : Fin n₁,
      (Vector.ofFn fun j => baby[j.val].mulConst (castPoly (diagPt i j)))[j.val].masks p),
      materializePoly (∑ j : Fin n₁,
        (Vector.ofFn fun j => baby[j.val].mulConst (castPoly (diagPt i j)))[j.val].body)⟩
  let e_in (i : Fin n₂) := ∑ j : Fin n₁, diagPt i j * e_b j
  have hinner (i : Fin n₂) : (inner i).phase s = castPoly
      ((∑ j : Fin n₁, diagPt i j * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) w) -
        (η : ℤ) • e_in i) := by
    rw [show (inner i).phase s = _ from phase_mkVecSum s fun j =>
        baby[j.val].mulConst (castPoly (diagPt i j)), Finset.sum_congr rfl fun j _ => by
      simp only [baby, Vector.getElem_ofFn, Fin.eta]
      rw [MKCiphertext.phase_mulConst, hbaby_ph j, hph hn₁ hn₂, ← mapPoly_galoisAutomorph,
        ← map_sub, ← map_mul, mul_sub, mul_smul_comm],
      ← map_sum, Finset.sum_sub_distrib, ← Finset.smul_sum]
  choose e_g hgiant_ph _ hgiant_bd using fun i : Fin n₂ =>
    have hgt (h : i.val * n₁ ≠ 0) : 1 < n₂ :=
      (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (left_ne_zero_of_mul h))).trans_lt i.isLt
    mkRotStep_phase_eq b ℓ η B_ksk (i.val * n₁) (fun hn h => hq_pos hn hn₁ hn₂ (Or.inr (hgt h)))
      (fun hn h => hq_decomp hn hn₁ hn₂ (Or.inr (hgt h))) s (giantKeys i) (e_giant i)
      (fun h => hgiant hn₁ i (left_ne_zero_of_mul h))
      (fun h => he_giant hn₁ i (left_ne_zero_of_mul h)) (inner i)
  refine ⟨-(∑ i : Fin n₂,
    (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (e_in i) + e_g i)), ?_, fun l => ?_⟩
  · rw [show (mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct).phase s = _ from
        phase_mkVecSum s fun i => mkRotStep b ℓ (i.val * n₁) (giantKeys i) (inner i),
      Finset.sum_congr rfl fun i _ => by
        rw [hgiant_ph i, hinner i, ← mapPoly_galoisAutomorph, ← map_sub,
          map_sub (galoisAutomorph _ _), galoisAutomorph_smul, sub_sub, ← smul_add],
      ← map_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_neg, sub_eq_add_neg,
      ← bsgsPoly_eq_nested]
  · let B_ks := mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk
    have he_in_bd (i : Fin n₂) (r) : |(e_in i).coeffs r| ≤ ((n₁ - 1) * 2 ^ m * B_diag * B_ks : ℕ) :=
      (Negacyclic.abs_sum_coeffs_le Finset.univ (fun j : Fin n₁ => diagPt i j * e_b j) r
        (B := fun j => if j.val = 0 then (0 : ℤ) else ((2 ^ m * B_diag * B_ks : ℕ) : ℤ))
        fun j _ => if h : n = 0 ∨ j.val = 0 then by
          simp only [hbaby_z j h, mul_zero, Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero]
          split_ifs <;> positivity
        else by simpa only [(not_or.mp h).2, ↓reduceIte] using (Negacyclic.abs_mul_coeffs_le
          (hdiag_bd (not_or.mp h).1 i j (not_or.mp h).2)
          (fun t => by simpa only [(not_or.mp h).2, ↓reduceIte] using hbaby_bd j t) r)).trans_eq
        (by rw [sum_ite_val_eq_zero, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← mul_assoc])
    simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using
      (Negacyclic.abs_sum_coeffs_le Finset.univ (fun i : Fin n₂ =>
        galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (e_in i) + e_g i) l fun i _ =>
        (abs_add_le _ _).trans (add_le_add (abs_galoisAutomorph_le (Odd.pow odd_five)
          ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m) (he_in_bd i) l)
          (by simpa only [Nat.mul_eq_zero, hn₁, or_false, Nat.cast_ite, Nat.cast_zero] using
            hgiant_bd i l))).trans_eq (by simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_val_eq_zero, mkBsgsKsNoiseBound,
        B_ks, Nat.cast_mul, Nat.cast_add, add_mul, mul_assoc])

/-! ### 2. Multi-Key Packed BGV, BFV, and CKKS Decryption Theorems -/

/-- Exact 1-round smudged multi-key BGV decryption after `mkBsgsDiag`: certifies per-row `h × h`
matrix-vector multiplication `(M row).mulVec (u row) col` from pre-rotated integer diagonals
`diagPt` (`η = t`), deriving `0 < q` from `hdec`. -/
theorem batchEquiv_mkBsgsDiag_bgvDecrypt {n m t q n₁ n₂ : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (b ℓ B_ksk B_diag B_v B_sm : ℕ)
    (hq_decomp : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (s p))
        (babyKeys j p) fun k => (t : ℤ) • e_baby j p k)
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (s p))
        (giantKeys i p) fun k => (t : ℤ) • e_giant i p k)
    (he_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ p k l, |(e_baby j p k).coeffs l| ≤ B_ksk)
    (he_giant : ∀ i : Fin n₂, i.val ≠ 0 → ∀ p k l, |(e_giant i p k).coeffs l| ≤ B_ksk)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (hM : ∀ (i : Fin n₂) (j : Fin n₁) (row : Fin 2) (col : Fin (2 ^ m / 2)),
      SlotBatching.batchEquiv hm ζ hprim (castPoly (q := t) (diagPt i j)) row col =
        M row (col - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (col + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (SlotBatching.batchEquiv hm ζ hprim).symm u)
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B_v) (hsm : ∀ p l, |(e_sm p).coeffs l| ≤ B_sm)
    (hdec : 2 * (n₂ * n₁ * 2 ^ m * B_diag * B_v +
      t * mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + t * n * B_sm) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
    SlotBatching.batchEquiv hm ζ hprim
        (bgvDecrypt t ct' fun p => mkPartial t ct' p (s p) (e_sm p)) row col =
      (M row).mulVec (u row) col := by
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkBsgsDiag_phase_and_noise_le b ℓ t B_ksk B_diag
    (fun _ _ _ _ => by omega) (fun hn0 _ _ h => hq_decomp hn0 h)
    s babyKeys giantKeys e_baby e_giant (fun _ => hbaby) (fun _ => hgiant)
    (fun _ => he_baby) (fun _ => he_giant) diagPt (fun _ i j _ => hdiag_bd i j)
    ct v (fun _ _ => hph)
  let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
  have hbgv := bgvDecrypt_correct s ct' (bsgsPoly diagPt v + (t : ℤ) • e_ks)
    (castPoly (q := t) (bsgsPoly diagPt v)) e_sm hph_out
    (by rw [map_add, castPoly_smul_self, add_zero])
    (fun l => by
      simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add, Nat.cast_mul]
      exact (abs_add_le _ _).trans (add_le_add (SlotBatching.abs_bsgsPoly_le hdiag_bd hv l)
        (BGV.abs_natSmul_coeffs_le hbd_ks l)))
    hsm hdec
  dsimp only
  rw [hbgv, mapPoly_bsgsPoly, hmu,
    batchEquiv_bsgsPoly_eq_mulVec hm ζ hprim hn M (fun i j => castPoly (q := t) (diagPt i j)) hM]
  simp only [RingEquiv.apply_symm_apply]

/-- Exact 1-round smudged multi-key BFV decryption after `mkBsgsDiag`: certifies per-row `h × h`
matrix-vector multiplication `(M row).mulVec (u row) col` from pre-rotated integer diagonals
`diagPt` (`η = 1`) via `BFV.decrypt_correct_int`, deriving `0 < q` from `hdec`. -/
theorem batchEquiv_mkBsgsDiag_bfvDecrypt {n m t q n₁ n₂ : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (b ℓ B_ksk B_diag B_v B_sm : ℕ)
    (hq_decomp : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (s p))
        (babyKeys j p) (e_baby j p))
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (s p))
        (giantKeys i p) (e_giant i p))
    (he_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ p k l, |(e_baby j p k).coeffs l| ≤ B_ksk)
    (he_giant : ∀ i : Fin n₂, i.val ≠ 0 → ∀ p k l, |(e_giant i p k).coeffs l| ≤ B_ksk)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (hM : ∀ (i : Fin n₂) (j : Fin n₁) (row : Fin 2) (col : Fin (2 ^ m / 2)),
      SlotBatching.batchEquiv hm ζ hprim (castPoly (q := t) (diagPt i j)) row col =
        M row (col - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (col + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (ct : MKCiphertext n (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) •
      BFV.plainLift ((SlotBatching.batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B_v) (hsm : ∀ p l, |(e_sm p).coeffs l| ≤ B_sm)
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_diag * B_v +
        mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + n * B_sm) +
      (q % t) * (n₂ * n₁ * 2 ^ m * B_diag * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
    SlotBatching.batchEquiv hm ζ hprim
        (bfvDecrypt t ct' fun p => mkPartial 1 ct' p (s p) (e_sm p)) row col =
      (M row).mulVec (u row) col := by
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkBsgsDiag_phase_and_noise_le b ℓ 1 B_ksk B_diag
    (fun _ _ _ _ => by omega) (fun hn0 _ _ h => hq_decomp hn0 h)
    s babyKeys giantKeys e_baby e_giant
    (fun _ => by simpa only [Nat.cast_one, one_smul] using hbaby)
    (fun _ => by simpa only [Nat.cast_one, one_smul] using hgiant)
    (fun _ => he_baby) (fun _ => he_giant) diagPt (fun _ i j _ => hdiag_bd i j)
    ct _ (fun _ _ => hph)
  let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
  let m_in := BFV.plainLift ((SlotBatching.batchEquiv hm ζ hprim).symm u)
  let m_int := bsgsPoly diagPt m_in
  let e_tot := bsgsPoly diagPt v + e_ks - ∑ p, e_sm p
  have hdec' := BFV.decrypt_correct_int (t := t) 0
    ⟨0, mkCombine ct' fun p => mkPartial 1 ct' p (s p) (e_sm p)⟩ m_int e_tot (by
      simp only [Ciphertext.phase, zero_mul, sub_zero, mkCombine_eq, Nat.cast_one, one_smul,
        ct', hph_out, bsgsPoly_add_smul_right, m_int, m_in, e_tot, ← map_sub]
      congr 1
      abel) (fun l => by
      have hm_bd := SlotBatching.abs_bsgsPoly_le hdiag_bd
        (BFV.abs_plainLift_le ((SlotBatching.batchEquiv hm ζ hprim).symm u)) l
      have hsum_sm := Negacyclic.abs_sum_coeffs_le Finset.univ e_sm l fun p _ => hsm p l
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_sm
      have he_bd : |e_tot.coeffs l| ≤
          (n₂ * n₁ * 2 ^ m * B_diag * B_v +
            mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + n * B_sm : ℕ) := by
        simp only [e_tot, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply,
          Nat.cast_add, Nat.cast_mul]
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (SlotBatching.abs_bsgsPoly_le hdiag_bd hv l) (hbd_ks l))) hsum_sm)
      have h1 := mul_le_mul_of_nonneg_left he_bd (Int.natCast_nonneg t)
      have h2 := mul_le_mul_of_nonneg_left hm_bd (Int.natCast_nonneg (q % t))
      have hqZ : 2 * ((t : ℤ) * ((n₂ * n₁ * 2 ^ m * B_diag * B_v +
          mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + n * B_sm : ℕ) : ℤ) +
          ((q % t : ℕ) : ℤ) * ((n₂ * n₁ * 2 ^ m * B_diag * (t - 1) : ℕ) : ℤ)) < (q : ℤ) := by
        exact_mod_cast hdec
      linarith)
  change SlotBatching.batchEquiv hm ζ hprim
    (BFV.decrypt t 0 ⟨0, mkCombine ct' fun p => mkPartial 1 ct' p (s p) (e_sm p)⟩) row col = _
  rw [hdec', mapPoly_bsgsPoly, BFV.castPoly_plainLift,
    batchEquiv_bsgsPoly_eq_mulVec hm ζ hprim hn M (fun i j => castPoly (q := t) (diagPt i j)) hM]
  simp only [RingEquiv.apply_symm_apply]

/-- Slotwise 1-round smudged multi-key CKKS approximate linear transform error bound for
`mkBsgsDiag`: composes `mkBsgsDiag_phase_and_noise_le` (`η = 1`) with
`CKKS.canonicalEmbed_bsgsPoly_eq_mulVec` and `mkCKKSDecrypt_approx_error_le`, deriving `0 < q`
from `hnowrap`. -/
theorem mkBsgsDiag_ckksDecrypt_error_le {n m q n₁ n₂ : ℕ}
    (hn : n₂ * n₁ = 2 ^ m / 2) (b ℓ B_ksk B_diag B_sm : ℕ) {Δ M_z E_in B_M : ℝ} (hΔ : 0 < Δ)
    (hq_decomp : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (s p))
        (babyKeys j p) (e_baby j p))
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (s p))
        (giantKeys i p) (e_giant i p))
    (he_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ p k l, |(e_baby j p k).coeffs l| ≤ B_ksk)
    (he_giant : ∀ i : Fin n₂, i.val ≠ 0 → ∀ p k l, |(e_giant i p k).coeffs l| ≤ B_ksk)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : n ≠ 0 → ∀ i j, j.val ≠ 0 → ∀ l, |(diagPt i j).coeffs l| ≤ B_diag)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      embedInt (pow_ne_zero m two_ne_zero) (diagPt i j) r =
        M (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (hBM : ∀ r : Fin (2 ^ m / 2), ∑ c : Fin (2 ^ m / 2), ‖M r c‖ ≤ B_M)
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hMz : ∀ r : Fin (2 ^ m / 2), ‖z r‖ ≤ M_z)
    (hE : ∀ r : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) v r - (Δ : ℂ) * z r‖ ≤ E_in)
    (hsm : ∀ p l, |(e_sm p).coeffs l| ≤ B_sm)
    (hnowrap : Δ * (B_M * M_z) + B_M * E_in +
      (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) +
      (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
    ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
        (fun p => mkPartial 1 ct' p (s p) (e_sm p)) r - M.mulVec z r‖ ≤
      (B_M * E_in + ((2 ^ m : ℕ) : ℝ) *
        ((mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) + (n : ℝ) * (B_sm : ℝ))) /
        Δ := by
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hBM0 : 0 ≤ B_M := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hBM r)
  have hMz0 : 0 ≤ M_z := (norm_nonneg _).trans (hMz r)
  have hE0 : 0 ≤ E_in := (norm_nonneg _).trans (hE r)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
    simp only [hq0, Nat.cast_zero, zero_div] at hnowrap
    have hnn : 0 ≤ Δ * (B_M * M_z) + B_M * E_in +
        (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) +
        (n : ℝ) * (B_sm : ℝ) := by positivity
    linarith
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkBsgsDiag_phase_and_noise_le b ℓ 1 B_ksk B_diag
    (fun _ _ _ _ => hq_pos) (fun hn0 _ _ h => hq_decomp hn0 h)
    s babyKeys giantKeys e_baby e_giant
    (fun _ => by simpa only [Nat.cast_one, one_smul] using hbaby)
    (fun _ => by simpa only [Nat.cast_one, one_smul] using hgiant)
    (fun _ => he_baby) (fun _ => he_giant) diagPt hdiag_bd ct v (fun _ _ => hph)
  have hemb_bsgs : embedInt hd (bsgsPoly diagPt v) = M.mulVec (embedInt hd v) := by
    rw [funext (embedInt_apply hd _), funext (embedInt_apply hd _)]
    simpa only [mapPoly_bsgsPoly] using canonicalEmbed_bsgsPoly_eq_mulVec hn M
      (fun i j => mapPoly (Int.castRingHom ℂ) (diagPt i j))
      (fun i j x => (embedInt_apply hd _ x).symm.trans (hM i j x)) _
  have hrow_le {B_u : ℝ} (hBu : 0 ≤ B_u) (u : Fin (2 ^ m / 2) → ℂ)
      (hu : ∀ c, ‖u c‖ ≤ B_u) (x : Fin (2 ^ m / 2)) : ‖M.mulVec u x‖ ≤ B_M * B_u :=
    (norm_sum_le _ _).trans (((Finset.sum_le_sum fun c _ => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hu c) (norm_nonneg _))).trans_eq
      (Finset.sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right (hBM x) hBu))
  have hE_bsgs (x : Fin (2 ^ m / 2)) :
      ‖embedInt hd (bsgsPoly diagPt v) x - (Δ : ℂ) * M.mulVec z x‖ ≤ B_M * E_in := by
    rw [show embedInt hd (bsgsPoly diagPt v) x - (Δ : ℂ) * M.mulVec z x =
        M.mulVec (fun c => embedInt hd v c - (Δ : ℂ) * z c) x by
      rw [hemb_bsgs]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
      refine Finset.sum_congr rfl fun _ _ => by ring]
    exact hrow_le hE0 _ hE x
  have hM_bsgs := hrow_le hMz0 z hMz
  let v' := bsgsPoly diagPt v + e_ks
  have hE' : ‖embedInt hd v' r - (Δ : ℂ) * M.mulVec z r‖ ≤ B_M * E_in +
      ((2 ^ m : ℕ) : ℝ) * (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) := by
    rw [show embedInt hd v' r - (Δ : ℂ) * M.mulVec z r =
        (embedInt hd (bsgsPoly diagPt v) r - (Δ : ℂ) * M.mulVec z r) + embedInt hd e_ks r by
      simp only [v', map_add, Pi.add_apply]
      ring]
    exact (norm_add_le _ _).trans (add_le_add (hE_bsgs r)
      (norm_embedInt_le hd e_ks (fun i => by exact_mod_cast hbd_ks i) r))
  refine (mkCKKSDecrypt_approx_error_le hd hΔ s _ v' e_sm (M.mulVec z)
    (by simpa only [v', Nat.cast_one, one_smul] using hph_out) hsm (fun l => ?_) r hE').trans_eq
    (by ring)
  have hm : 1 ≤ m := one_le_of_fin_half r
  have ha := abs_coeffs_int_le_of_approx hm hΔ.le (bsgsPoly diagPt v) (M.mulVec z) hM_bsgs hE_bsgs l
  have hk : |(e_ks.coeffs l : ℝ)| ≤ (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) := by
    exact_mod_cast hbd_ks l
  have htri : |(v'.coeffs l : ℝ)| ≤
      |((bsgsPoly diagPt v).coeffs l : ℝ)| + |(e_ks.coeffs l : ℝ)| := by
    simp only [v', Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
    exact abs_add_le _ _
  linarith

/-! ### 3. Multi-Query Proper-Coalition Smudging Simulation -/

/-- Multi-query proper-coalition smudging simulation for `mkBsgsDiag`: for any proper corrupt
coalition `C ≠ Finset.univ` and `Q` ciphertexts with phases `castPoly (w r + η • e_in r)` and
`‖e_in r‖_∞ ≤ B_in r`, the combined transcripts of their BSGS-transformed outputs stay within
`CloseTo` distance
`∑ r, (2 ^ m * (n₂ * n₁ * 2 ^ m * B_diag * B_in r + mkBsgsKsNoiseBound ...)) / (2 * B_sm + 1)`.
All active key, modulus, and `hC` premises are guarded on `Q ≠ 0 →`. -/
theorem mkBsgsDiag_multiCombine_closeTo_of_ne_univ {n m q Q n₁ n₂ B_sm : ℕ}
    (b ℓ η B_ksk B_diag : ℕ)
    (hq_pos : Q ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → 0 < q)
    (hq_decomp : Q ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (e_giant : Fin n₂ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : Q ≠ 0 → n₂ ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (s p))
        (babyKeys j p) fun k => (η : ℤ) • e_baby j p k)
    (hgiant : Q ≠ 0 → n₁ ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (s p))
        (giantKeys i p) fun k => (η : ℤ) • e_giant i p k)
    (he_baby : Q ≠ 0 → n₂ ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 →
      ∀ p k l, |(e_baby j p k).coeffs l| ≤ B_ksk)
    (he_giant : Q ≠ 0 → n₁ ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 →
      ∀ p k l, |(e_giant i p k).coeffs l| ≤ B_ksk)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : Q ≠ 0 → ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (cts : Fin Q → MKCiphertext n (2 ^ m) q) (w e_in : Fin Q → Negacyclic ℤ (2 ^ m))
    (B_in : Fin Q → ℕ)
    (hphase : ∀ r : Fin Q, (cts r).phase s = castPoly (w r + (η : ℤ) • e_in r))
    (he_in : ∀ r : Fin Q, ∀ l : Fin (2 ^ m), |(e_in r).coeffs l| ≤ B_in r)
    (C : Finset (Fin n)) (hC : Q ≠ 0 → C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal η B_sm
        (fun r => mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt (cts r)) s C)
      (mkMultiCombineSim η B_sm (fun r => castPoly (bsgsPoly diagPt (w r))) C)
      ((∑ r : Fin Q,
        (((2 ^ m * (n₂ * n₁ * 2 ^ m * B_diag * B_in r +
          mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂) : ℕ) : ℝ≥0) /
          (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have heq : mkMultiCombineReal η B_sm
        (fun r => mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt (cts r)) s C =
        mkMultiCombineSim η B_sm (fun r => castPoly (bsgsPoly diagPt (w r))) C :=
      PMF.ext fun x => by
        simp only [mkMultiCombineReal, mkMultiCombineSim, PMF.piFin_apply,
          Finset.univ_eq_empty, Finset.prod_empty]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, heq]
    exact CloseTo.refl _
  · have hQ0 : Q ≠ 0 := hQ.ne'
    choose e_ks hph_out hbd_ks using fun r : Fin Q =>
      mkBsgsDiag_phase_and_noise_le b ℓ η B_ksk B_diag (fun _ => hq_pos hQ0)
        (fun _ => hq_decomp hQ0) s babyKeys giantKeys e_baby e_giant (hbaby hQ0) (hgiant hQ0)
        (he_baby hQ0) (he_giant hQ0) diagPt (fun _ i j _ => hdiag_bd hQ0 i j)
        (cts r) (w r + (η : ℤ) • e_in r) (fun _ _ => hphase r)
    refine mkMultiCombine_closeTo_of_ne_univ η
      (fun r => mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt (cts r)) s
      (fun r => castPoly (bsgsPoly diagPt (w r)))
      (fun r => bsgsPoly diagPt (e_in r) + e_ks r)
      (fun r => n₂ * n₁ * 2 ^ m * B_diag * B_in r +
        mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂)
      (fun r => ?_) (fun r l => ?_) C (hC hQ0)
    · rw [hph_out r, show w r + (η : ℤ) • e_in r = (η : ℤ) • e_in r + w r from add_comm _ _,
        bsgsPoly_add_smul_right, ← map_add]
      congr 1
      rw [smul_add]
      abel
    · simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add
        (SlotBatching.abs_bsgsPoly_le (hdiag_bd hQ0) (he_in r) l) (hbd_ks r l))

/-! ### 4. Witnesses and Boundary Checks -/

private def witMasks (q : ℕ) : Fin 2 → Negacyclic (ZMod q) 8 :=
  ![Negacyclic.ofCoeffs ![1, 2, 0, 0, 0, 0, 0, 0],
    Negacyclic.ofCoeffs ![2, 0, 1, 0, 0, 0, 0, 0]]

private def witSecrets (q : ℕ) : Fin 2 → Negacyclic (ZMod q) 8 :=
  ![Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0],
    Negacyclic.ofCoeffs ![1, 1, 0, 0, 0, 0, 0, 0]]

private def witRotKeys (q b ℓ η : ℕ) (r : ℕ) : Fin 2 → KeySwitchKey 8 q ℓ := fun p =>
  kskEncrypt b (witSecrets q p) (galoisAutomorph (5 ^ r) (Odd.pow odd_five) (witSecrets q p))
    (fun _ => witMasks q p) (fun _ => (η : ℤ) • 1)

private def witCRT : Fin 2 → Fin 2 → Negacyclic ℤ 8 :=
  ![![1, 1], ![Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0], 0]]

private def witInputU : Fin 2 → Fin (2 ^ 3 / 2) → ZMod 17 :=
  ![![1, 2, 3, 0], ![4, 0, 1, 2]]

private def witCRTMat (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)) :
    Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 17) :=
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  fun row => Matrix.of fun r c =>
    let k := c - r
    SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
      (castPoly (q := 17) (witCRT ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)) row
      (r + ⟨k.val / 2 * 2, by omega⟩)

private theorem witCRT_hM (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3))
    (i j : Fin 2) (row : Fin 2) (col : Fin 4) :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
        (castPoly (q := 17) (witCRT i j)) row col =
      witCRTMat hprim row (col - ⟨i.val * 2, by omega⟩) (col + ⟨j.val, by omega⟩) := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hcr : (col + ⟨j.val, by omega⟩ : Fin 4) - (col - ⟨i.val * 2, by omega⟩) =
      ⟨i.val * 2 + j.val, by omega⟩ := by fin_cases i <;> fin_cases j <;> fin_cases col <;> decide
  simp [witCRTMat, hcr, show (i.val * 2 + j.val) / 2 = i.val by omega,
    show (i.val * 2 + j.val) % 2 = j.val by omega]

private theorem witCRT_diag_bd (i j : Fin 2) (l : Fin 8) :
    |(witCRT i j).coeffs l| ≤ (1 : ℕ) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> decide

private theorem wit1_bd (l : Fin 8) : |(1 : Negacyclic ℤ 8).coeffs l| ≤ (1 : ℕ) := by
  fin_cases l <;> decide

private theorem witESm_bd (p : Fin 2) (l : Fin 8) :
    |((![1, -1] : Fin 2 → Negacyclic ℤ 8) p).coeffs l| ≤ (1 : ℕ) := by
  fin_cases p <;> fin_cases l <;> decide

-- W1: 2-party Multi-Key BGV BSGS (`m = 3, d = 8, n₁ = n₂ = 2, h = 4, t = 17, ζ = 3, q = 2 ^ 24`),
-- non-trivial non-circulant `4 × 4` per-row linear transform (`M 0 0 2 ≠ M 0 2 0`, `M 0 0 1 ≠ 0`),
-- distinct nonzero secrets/masks/errors/smudging.
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q : ℕ := 2 ^ 24
    let mA := (SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim).symm witInputU
    let ct : MKCiphertext 2 8 q :=
      ⟨witMasks q, castPoly (centerLiftPoly mA + (17 : ℤ) • 1) +
        ∑ p : Fin 2, witMasks q p * witSecrets q p⟩
    let ct' := mkBsgsDiag 1 24 2 2 (fun j => witRotKeys q 1 24 17 j.val)
      (fun i => witRotKeys q 1 24 17 (i.val * 2)) witCRT ct
    witSecrets q 0 ≠ witSecrets q 1 ∧ witCRTMat hprim 0 0 1 ≠ 0 ∧
      witCRTMat hprim 0 0 2 ≠ witCRTMat hprim 0 2 0 ∧
      ∀ row col, SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
        (bgvDecrypt 17 ct' fun p => mkPartial 17 ct' p (witSecrets q p)
          ((![1, -1] : Fin 2 → Negacyclic ℤ 8) p)) row col =
        (witCRTMat hprim row).mulVec (witInputU row) col := by
  intro _ hprim q mA ct ct'
  have hv_bd (l : Fin 8) : |(centerLiftPoly mA + (17 : ℤ) • (1 : Negacyclic ℤ 8)).coeffs l| ≤
      (25 : ℕ) := (BGV.abs_encrypt_phase_le mA wit1_bd l).trans (by decide)
  have hph : ct.phase (witSecrets q) = castPoly (centerLiftPoly mA + (17 : ℤ) • 1) := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  have hmu : castPoly (q := 17) (centerLiftPoly mA + (17 : ℤ) • 1) = mA := by
    rw [map_add, castPoly_centerLiftPoly,
      show castPoly (q := 17) ((17 : ℤ) • (1 : Negacyclic ℤ 8)) = 0 from castPoly_smul_self 1,
      add_zero]
  have h01 : witCRTMat hprim 0 0 1 ≠ 0 := by
    change SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
      (castPoly (q := 17) (1 : Negacyclic ℤ 8)) 0 ⟨0, by decide⟩ ≠ 0
    rw [map_one, map_one]
    exact one_ne_zero
  have hnc : witCRTMat hprim 0 0 2 ≠ witCRTMat hprim 0 2 0 := fun heq => by
    have h0 : witCRTMat hprim 0 0 2 =
        SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
          (castPoly (q := 17) (witCRT 1 0)) 0 ⟨2, by decide⟩ := rfl
    have h2 : witCRTMat hprim 0 2 0 =
        SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
          (castPoly (q := 17) (witCRT 1 0)) 0 ⟨0, by decide⟩ := rfl
    rw [h0, h2] at heq
    have hval : (3 : ZMod 17) ^ (2 * 4 + 1) = (3 : ZMod 17) ^ (2 * 0 + 1) := by
      rw [SlotBatching.batchEquiv_apply, negacyclicCRTEquiv_apply, SlotBatching.slotIndex_val,
        SlotBatching.batchEquiv_apply, negacyclicCRTEquiv_apply, SlotBatching.slotIndex_val] at heq
      have hheq : ∑ i : Fin 8, (castPoly (q := 17) (witCRT 1 0)).coeffs i *
            ((3 : ZMod 17) ^ (2 * (5 ^ 2 * (2 * 2 ^ 3 - 1) ^ 0 % (2 * 2 ^ 3) / 2) + 1)) ^ i.val =
          ∑ i : Fin 8, (castPoly (q := 17) (witCRT 1 0)).coeffs i *
            ((3 : ZMod 17) ^ (2 * (5 ^ 0 * (2 * 2 ^ 3 - 1) ^ 0 % (2 * 2 ^ 3) / 2) + 1)) ^
              i.val := heq
      rw [Fin.sum_univ_eight, Fin.sum_univ_eight] at hheq
      simpa [witCRT, coeffs_mapPoly] using hheq
    exact absurd hval (by decide)
  refine ⟨by decide, h01, hnc, fun row col =>
    batchEquiv_mkBsgsDiag_bgvDecrypt (m := 3) (t := 17) (q := q) (n₁ := 2) (n₂ := 2)
      (by decide) 3 hprim rfl 1 24 1 1 25 1 (fun _ _ => by decide)
      (witSecrets q) _ _ (fun _ _ _ => 1) (fun _ _ _ => 1)
      (fun _ _ _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ _ => isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ _ _ => wit1_bd) (fun _ _ _ _ => wit1_bd) witCRT witCRT_diag_bd
      (witCRTMat hprim) (witCRT_hM hprim) ct _ witInputU ![1, -1]
      hph hmu hv_bd witESm_bd (by decide) row col⟩

-- W2: 2-party Multi-Key BFV BSGS (`m = 3, d = 8, n₁ = n₂ = 2, h = 4, t = 17, ζ = 3, q = 2 ^ 24`),
-- `q % 17 = 1 ≠ 0` exercising the `(q % t) * (n₂ * n₁ * d * B_diag * (t - 1))` carry term.
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q : ℕ := 2 ^ 24
    let mA := (SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim).symm witInputU
    let ct : MKCiphertext 2 8 q :=
      ⟨witMasks q, castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1) +
        ∑ p : Fin 2, witMasks q p * witSecrets q p⟩
    let ct' := mkBsgsDiag 1 24 2 2 (fun j => witRotKeys q 1 24 1 j.val)
      (fun i => witRotKeys q 1 24 1 (i.val * 2)) witCRT ct
    q % 17 ≠ 0 ∧ witSecrets q 0 ≠ witSecrets q 1 ∧
      ∀ row col, SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
        (bfvDecrypt 17 ct' fun p => mkPartial 1 ct' p (witSecrets q p)
          ((![1, -1] : Fin 2 → Negacyclic ℤ 8) p)) row col =
        (witCRTMat hprim row).mulVec (witInputU row) col := by
  intro _ hprim q mA ct ct'
  have hph : ct.phase (witSecrets q) =
      castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1) := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  refine ⟨by decide, by decide, fun row col =>
    batchEquiv_mkBsgsDiag_bfvDecrypt (m := 3) (t := 17) (q := q) (n₁ := 2) (n₂ := 2)
      (by decide) 3 hprim rfl 1 24 1 1 1 1 (fun _ _ => by decide)
      (witSecrets q) _ _ (fun _ _ _ => 1) (fun _ _ _ => 1)
      (fun _ _ _ => by
        simpa only [witRotKeys, Nat.cast_one, one_smul] using isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ _ => by
        simpa only [witRotKeys, Nat.cast_one, one_smul] using isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ _ _ => wit1_bd) (fun _ _ _ _ => wit1_bd) witCRT witCRT_diag_bd
      (witCRTMat hprim) (witCRT_hM hprim) ct witInputU 1 ![1, -1]
      hph wit1_bd witESm_bd (by decide) row col⟩

private def witCKKSDiag : Fin 2 → Fin 2 → Negacyclic ℤ 8 :=
  ![![(10 : ℤ) • 1, (3 : ℤ) • 1],
    ![Negacyclic.ofCoeffs ![0, 2, 0, 0, 0, 0, 0, 0], (1 : ℤ) • 1]]

private def witCKKSZ : Fin 4 → ℂ := ![3, -1, 2, 0]

private theorem witCKKSDiag_bd (i j : Fin 2) (l : Fin 8) :
    |(witCKKSDiag i j).coeffs l| ≤ (10 : ℕ) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> decide

-- W3: 2-party Multi-Key CKKS BSGS (`m = 3, d = 8, n₁ = n₂ = 2, h = 4, q = 2 ^ 48, b = 4, ℓ = 12,
-- Δ = 10 ^ 9`) with dense non-circulant `4 × 4` matrix (`M 0 2 ≠ M 2 0`), decryption error
-- `< 1 / 100` (`B_sm = 1`).
private example :
    let hd := pow_ne_zero 3 two_ne_zero
    let q : ℕ := 2 ^ 48
    let Δ : ℝ := 10 ^ 9
    let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r c =>
      let k := c - r
      embedInt hd (witCKKSDiag ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)
        (r + ⟨k.val / 2 * 2, by omega⟩)
    let v : Negacyclic ℤ 8 := encode (m := 3) (by decide) Δ witCKKSZ + 1
    let ct : MKCiphertext 2 8 q :=
      ⟨witMasks q, castPoly v + ∑ p : Fin 2, witMasks q p * witSecrets q p⟩
    let ct' := mkBsgsDiag 4 12 2 2 (fun j => witRotKeys q 4 12 1 j.val)
      (fun i => witRotKeys q 4 12 1 (i.val * 2)) witCKKSDiag ct
    M 0 1 ≠ 0 ∧ M 0 2 ≠ M 2 0 ∧ witCKKSZ 0 ≠ witCKKSZ 1 ∧
      ∀ r : Fin 4, ‖mkCKKSDecrypt hd Δ ct' (fun p => mkPartial 1 ct' p (witSecrets q p)
          ((![1, -1] : Fin 2 → Negacyclic ℤ 8) p)) r - M.mulVec witCKKSZ r‖ < 1 / 100 := by
  intro hd q Δ M v ct ct'
  have hM (i j : Fin 2) (r : Fin 4) : embedInt hd (witCKKSDiag i j) r =
      M (r - ⟨i.val * 2, by omega⟩) (r + ⟨j.val, by omega⟩) := by
    have hcr : (r + ⟨j.val, by omega⟩ : Fin 4) - (r - ⟨i.val * 2, by omega⟩) =
        ⟨i.val * 2 + j.val, by omega⟩ := by fin_cases i <;> fin_cases j <;> fin_cases r <;> decide
    simp [M, hcr, show (i.val * 2 + j.val) / 2 = i.val by omega,
      show (i.val * 2 + j.val) % 2 = j.val by omega]
  let dVal : Fin 4 → ℝ := ![10, 3, 2, 1]
  have hBM (r : Fin 4) : ∑ c : Fin 4, ‖M r c‖ ≤ 16 := by
    have hk (k : Fin 4) : ∑ t : Fin 8, ‖(mapPoly (Int.castRingHom ℂ)
        (witCKKSDiag ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)).coeffs t‖ ≤ dVal k := by
      fin_cases k <;> norm_num [Fin.sum_univ_eight, witCKKSDiag, dVal, coeffs_mapPoly]
    refine (Finset.sum_le_sum fun c _ => (embedInt_apply hd _ _ ▸
      norm_canonicalEmbed_le_sum 8 hd _ _).trans (hk (c - r))).trans ?_
    fin_cases r <;> norm_num [Fin.sum_univ_four, dVal]
  have hph : ct.phase (witSecrets q) = castPoly v := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  have hE (r : Fin 4) : ‖embedInt hd v r - (Δ : ℂ) * witCKKSZ r‖ ≤ 12 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) Δ witCKKSZ 1 (B := 1)
      (fun l => by exact_mod_cast wit1_bd l) r).trans (by norm_num)
  have hnc : M 0 2 ≠ M 2 0 := fun heq => by
    have hev (x : Fin 4) : embedInt hd (witCKKSDiag 1 0) x = 2 * root 8 x := by
      rw [embedInt_apply (d := 8), canonicalEmbed_apply]
      simp [Fin.sum_univ_eight, witCKKSDiag, coeffs_mapPoly]
    rw [show M 0 2 = embedInt hd (witCKKSDiag 1 0) (2 : Fin 4) from rfl,
      show M 2 0 = embedInt hd (witCKKSDiag 1 0) (0 : Fin 4) from rfl, hev, hev] at heq
    exact absurd (root_injective (m := 3) (by decide)
      (show root 8 (2 : Fin 4) = root 8 (0 : Fin 4) by linear_combination heq / 2)) (by decide)
  refine ⟨by norm_num [M, witCKKSDiag, embedInt_apply], hnc, by norm_num [witCKKSZ], fun r =>
    (mkBsgsDiag_ckksDecrypt_error_le (m := 3) (q := q) (n₁ := 2) (n₂ := 2)
      rfl 4 12 1 10 1 (Δ := Δ) (M_z := 3) (E_in := 12) (B_M := 16)
      (by norm_num [Δ]) (fun _ _ => by decide) (witSecrets q) _ _
      (fun _ _ _ => 1) (fun _ _ _ => 1)
      (fun _ _ _ => by
        simpa only [witRotKeys, Nat.cast_one, one_smul] using isKSK_kskEncrypt 4 _ _ _ _)
      (fun _ _ _ => by
        simpa only [witRotKeys, Nat.cast_one, one_smul] using isKSK_kskEncrypt 4 _ _ _ _)
      (fun _ _ _ _ => wit1_bd) (fun _ _ _ _ => wit1_bd) witCKKSDiag
      (fun _ i j _ => witCKKSDiag_bd i j) M hM hBM ct v witCKKSZ ![1, -1] hph
      (fun k => match k with
        | ⟨0, _⟩ => show ‖witCKKSZ 0‖ ≤ 3 by norm_num [witCKKSZ]
        | ⟨1, _⟩ => show ‖witCKKSZ 1‖ ≤ 3 by norm_num [witCKKSZ]
        | ⟨2, _⟩ => show ‖witCKKSZ 2‖ ≤ 3 by norm_num [witCKKSZ]
        | ⟨3, _⟩ => show ‖witCKKSZ 3‖ ≤ 3 by norm_num [witCKKSZ]) hE witESm_bd
      (by norm_num [Δ, mkBsgsKsNoiseBound, mkAutomorphNoiseBound]) r).trans_lt
      (by norm_num [Δ, mkBsgsKsNoiseBound, mkAutomorphNoiseBound])⟩

-- W4: Single-query (`Q = 1`) proper-coalition (`C = {0}`) smudging `CloseTo` bound `< 1` for
-- 2-party Multi-Key CKKS BSGS at `B_sm = 2 * 10 ^ 6`.
private example :
    let q : ℕ := 2 ^ 48
    let Δ : ℝ := 10 ^ 9
    let v : Negacyclic ℤ 8 := encode (m := 3) (by decide) Δ witCKKSZ + 1
    let ct : MKCiphertext 2 8 q :=
      ⟨witMasks q, castPoly v + ∑ p : Fin 2, witMasks q p * witSecrets q p⟩
    let ct' := mkBsgsDiag 4 12 2 2 (fun j => witRotKeys q 4 12 1 j.val)
      (fun i => witRotKeys q 4 12 1 (i.val * 2)) witCKKSDiag ct
    let ε : ℝ≥0 := ∑ _r : Fin 1, (((8 * (2 * 2 * 8 * 10 * 1 +
      mkBsgsKsNoiseBound 2 8 4 12 1 10 2 2) : ℕ) : ℝ≥0) / (2 * 2000000 + 1 : ℝ≥0) : ℝ≥0)
    ε < 1 ∧
      CloseTo (mkMultiCombineReal 1 2000000 (fun _ : Fin 1 => ct') (witSecrets q) {0})
        (mkMultiCombineSim 1 2000000
          (fun _ : Fin 1 => castPoly (bsgsPoly witCKKSDiag
            (encode (m := 3) (by decide) Δ witCKKSZ))) {0}) ε := by
  intro q Δ v ct ct' ε
  have hph : ct.phase (witSecrets q) = castPoly v := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  refine ⟨by norm_num [ε, mkBsgsKsNoiseBound, mkAutomorphNoiseBound],
    mkBsgsDiag_multiCombine_closeTo_of_ne_univ (n := 2) (m := 3) (q := q) (Q := 1)
      (n₁ := 2) (n₂ := 2) (B_sm := 2000000) 4 12 1 1 10
      (fun _ _ _ _ => by decide) (fun _ _ _ _ => by decide) (witSecrets q) _ _
      (fun _ _ _ => 1) (fun _ _ _ => 1)
      (fun _ _ _ _ _ => by
        simpa only [witRotKeys, Nat.cast_one, one_smul] using isKSK_kskEncrypt 4 _ _ _ _)
      (fun _ _ _ _ _ => by
        simpa only [witRotKeys, Nat.cast_one, one_smul] using isKSK_kskEncrypt 4 _ _ _ _)
      (fun _ _ _ _ _ _ => wit1_bd) (fun _ _ _ _ _ _ => wit1_bd) witCKKSDiag
      (fun _ => witCKKSDiag_bd)
      (fun _ => ct) (fun _ => encode (m := 3) (by decide) Δ witCKKSZ) (fun _ => 1) (fun _ => 1)
      (fun _ => by simpa only [v, Nat.cast_one, one_smul] using hph) (fun _ => wit1_bd)
      {0} (fun _ => by decide)⟩

-- W5: Boundary checks exercising `mkBsgsDiag_phase_and_noise_le` at `n₁ = 1, n₂ = 1` (zero
-- rotations, universal keys, `q = b = ℓ = 0`) and at `n = 0`, and
-- `mkBsgsDiag_multiCombine_closeTo_of_ne_univ` at `Q = 0, C = Finset.univ`.
private example :
    (∀ (ct : MKCiphertext 2 (2 ^ 2) 0) (s : Fin 2 → Negacyclic (ZMod 0) (2 ^ 2))
      (bK gK : Fin 1 → Fin 2 → KeySwitchKey (2 ^ 2) 0 0)
      (d : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 2)) (w : Negacyclic ℤ (2 ^ 2)),
      ct.phase s = castPoly w →
      ∃ e_ks : Negacyclic ℤ (2 ^ 2),
        (mkBsgsDiag 0 0 1 1 bK gK d ct).phase s = castPoly (bsgsPoly d w + (1 : ℤ) • e_ks) ∧
        ∀ l : Fin (2 ^ 2), |e_ks.coeffs l| ≤ 0) ∧
    (∀ (ct : MKCiphertext 0 (2 ^ 2) 0) (bK gK : Fin 2 → Fin 0 → KeySwitchKey (2 ^ 2) 0 0)
      (d : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2)) (w : Negacyclic ℤ (2 ^ 2)),
      ct.phase Fin.elim0 = castPoly w →
      ∃ e_ks : Negacyclic ℤ (2 ^ 2),
        (mkBsgsDiag 0 0 2 2 bK gK d ct).phase Fin.elim0 =
          castPoly (bsgsPoly d w + (1 : ℤ) • e_ks) ∧
        ∀ l : Fin (2 ^ 2), |e_ks.coeffs l| ≤ 0) ∧
    (∀ (cts : Fin 0 → MKCiphertext 2 (2 ^ 2) 0) (w : Fin 0 → Negacyclic ℤ (2 ^ 2))
      (s : Fin 2 → Negacyclic (ZMod 0) (2 ^ 2)) (bK gK : Fin 2 → Fin 2 → KeySwitchKey (2 ^ 2) 0 0)
      (d : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2)),
      CloseTo
        (mkMultiCombineReal 1 0 (fun r => mkBsgsDiag 0 0 2 2 bK gK d (cts r)) s Finset.univ)
        (mkMultiCombineSim 1 0 (fun r => castPoly (bsgsPoly d (w r))) Finset.univ)
        0) :=
  ⟨fun ct s bK gK d w hph => by
      simpa only [mkBsgsKsNoiseBound, Nat.sub_self, zero_mul, mul_zero, add_zero, Nat.cast_zero,
        Nat.cast_one] using mkBsgsDiag_phase_and_noise_le (n := 2) (m := 2) (q := 0) (n₁ := 1)
        (n₂ := 1) 0 0 1 0 0 (fun _ _ _ h => by omega) (fun _ _ _ h => by omega) s bK gK
        (fun _ _ k => k.elim0) (fun _ _ k => k.elim0)
        (fun _ j hj => absurd (Nat.lt_one_iff.mp j.isLt) hj)
        (fun _ i hi => absurd (Nat.lt_one_iff.mp i.isLt) hi)
        (fun _ j hj => absurd (Nat.lt_one_iff.mp j.isLt) hj)
        (fun _ i hi => absurd (Nat.lt_one_iff.mp i.isLt) hi)
        d (fun _ _ j hj => absurd (Nat.lt_one_iff.mp j.isLt) hj) ct w (fun _ _ => hph),
   fun ct bK gK d w hph => by
      simpa only [mkBsgsKsNoiseBound, mkAutomorphNoiseBound, zero_mul, mul_zero, Nat.cast_zero,
        Nat.cast_one] using mkBsgsDiag_phase_and_noise_le (n := 0) (m := 2) (q := 0) (n₁ := 2)
        (n₂ := 2) 0 0 1 0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) Fin.elim0 bK gK
        (fun _ p => p.elim0) (fun _ p => p.elim0)
        (fun _ _ _ p => p.elim0) (fun _ _ _ p => p.elim0)
        (fun _ _ _ p => p.elim0) (fun _ _ _ p => p.elim0)
        d (fun h => (h rfl).elim) ct w (fun _ _ => hph),
   fun cts w s bK gK d => by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, ENNReal.coe_zero] using
        mkBsgsDiag_multiCombine_closeTo_of_ne_univ (n := 2) (m := 2) (q := 0) (Q := 0)
          (n₁ := 2) (n₂ := 2) (B_sm := 0) 0 0 1 0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim)
          s bK gK (fun _ _ k => k.elim0) (fun _ _ k => k.elim0)
          (fun h => (h rfl).elim) (fun h => (h rfl).elim)
          (fun h => (h rfl).elim) (fun h => (h rfl).elim)
          d (fun h => (h rfl).elim) cts w (fun r => r.elim0) (fun _ => 0)
          (fun r => r.elim0) (fun r => r.elim0) Finset.univ (fun h => (h rfl).elim)⟩

end Cslib.Crypto.RLWE.MultiKey
