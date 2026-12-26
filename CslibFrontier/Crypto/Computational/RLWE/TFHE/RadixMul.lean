/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log

import Batteries.Data.Vector.Lemmas

/-!
# Homomorphic Arbitrary-Width Radix-`B` Select, Equality, and Multiplication for TFHE

Formalizes deterministic multi-limb radix-`B` unsigned integer selection, maximum/minimum,
equality, and exact `2 * k`-limb (and arbitrary-width modular `m`-limb) multiplication over
`LWECiphertext n q` using `fullDomainPBS` and the carry-buffer `EncryptsLimb (2 * B)` encoding
from `CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]), expressing integer values via
`Nat.ofDigits B (List.ofFn ·)` from `CslibFrontier.Foundations.Data.Nat.Radix`:

1. **Homomorphic limb select, `k`-limb mux, `max`, and `min` (`tfheMaskLimb`, `tfheRadixSelect`,
   `tfheRadixMax`, `tfheRadixMin`)**: given a `{0, B}`-encoded control mask `ct_mask` and limb
   `x < B` inside message space `2 * B`, `tfheMaskLimb` adds `x` (`x + b * B < 2 * B`, zero
   overflow) and applies `fullDomainPBS` with `fun u => if u < B then 0 else u - B` to recover
   `if keep then x else 0` with refreshed noise `≤ fullDomainPBSNoiseBound`. `tfheRadixSelect`
   scales a `{0, 1}` control bit `b` to shared `{0, B}` and `{B, 0}` masks and returns a
   materialized `Vector (LWECiphertext n q) k` via `Vector.ofFn` so both masks are computed once
   across all `k` limbs; `tfheRadixMax` and `tfheRadixMin` bind `tfheRadixLt` once and delegate to
   `tfheRadixSelect`.
2. **Constant-budget `k`-limb equality (`tfheRadixEq`, `tfheRadixEq_correct`,
   `tfheRadixEq_decode_correct`)**: recurses over `k` limbs from `lweConst (2 * B) q 1`, testing
   `a_i + (B - 1 - c_i) = B - 1` via `negateLimb` and `fullDomainPBS` and combining via the
   `u = 2` AND lookup table (using `2 ≤ B` for `k ≠ 0` so `2 < 2 * B`, and `1 ≤ B` at `k = 0`).
3. **Arbitrary-base (`1 ≤ B`) `k`-limb multiplication (`tfheRadixMulLimb`, `tfheRadixMulMod`,
   `tfheRadixMul`)**: stays entirely inside message space `2 * B` (avoiding `B ^ 2` blowup) by
   running MSB-first binary double-and-add over `Nat.clog 2 B` bits via `tfheRadixAdd` and
   `tfheMaskLimb`, then accumulating noiselessly limb-shifted partial products across `j : Fin k`.
   `tfheRadixMulMod` computes `(a * b) % B ^ m` as a materialized `Vector (LWECiphertext n q) m`
   (with exact `a * b` whenever `2 * k ≤ m`), and `tfheRadixMul` specializes `m = 2 * k`.

## Scope

* All results are deterministic algebraic phase identities and worst-case `ℓ_∞` bounds over
  `LWECiphertext n q` built directly on `TFHE.RadixArith` (`EncryptsLimb`, `lweConst`,
  `negateLimb`, `radixLUT`, `ValidFDPBSKeys`, `encryptsLimb_fullDomainPBS`,
  `budget_of_flat_margin`, `tfheRadixAdd`, `tfheRadixSub`, `tfheRadixLt`).
* Every flat-bucket noise margin is independent of the limb width `k` (and `m`), depending only
  on `B`, `d`, `q`, input noise, secret weight, and `B_fd := fullDomainPBSNoiseBound ...`.
* Thin modulus-switch decoding corollaries (`tfheRadixMax_decode_correct`,
  `tfheRadixMin_decode_correct`, `tfheRadixEq_decode_correct`, `tfheRadixMul_decode_correct`)
  derive their `k ≠ 0` decoding budget directly via `budget_of_flat_margin` (so only
  `tfheRadixEq_decode_correct` keeps a budget hypothesis, guarded by the sharp condition
  `k = 0 → 2 * B ≤ q` for `lweConst (2 * B) q 1`).
* Empty-width premises are guarded on non-emptiness: zero PBS keys, `B ∣ d`, or flat-bucket
  margin hypotheses are required when `k = 0` (or `m = 0`), `tfheRadixSelect_correct` guards `hb`
  and `hb_enc` on `k ≠ 0 →`, `tfheRadixMulLimb_correct` guards `hy_lt` on `m ≠ 0 →`, `hA` on
  `2 ≤ B →`, and `hBd`, `hkeys`, `hflat_margin`, `hy` on `m ≠ 0 → 2 ≤ B →` (since
  `Nat.clog 2 1 = 0` returns `Vector.replicate m (lweConst 2 q 0)`), and `tfheRadixMulMod_correct`
  guards `ha_lt`, `hb_lt`, `hA`, `hB_ct` on `m ≠ 0 →` and requires `hB : m ≠ 0 → k = 0 → 1 ≤ B`
  only for its zero-padding branch. `tfheRadixEq_correct` and `tfheRadixEq_decode_correct` take
  `hB1 : 1 ≤ B` and `hB2 : k ≠ 0 → 2 ≤ B`.
* All multi-limb operations return `Vector (LWECiphertext n q) _` and materialize intermediate
  multi-limb values with `Vector.ofFn` (and individual ciphertexts with `materializeLWECt`) so
  shared masks, comparators, and partial products are evaluated once rather than re-executed per
  limb lookup. Runtime cost certificates, probabilistic noise bounds, signed multiplication, and
  computational/circular security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheMaskLimb`: single-limb selection against a `{0, B}`-encoded mask.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixSelect`, `Cslib.Crypto.RLWE.TFHE.tfheRadixMax`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMin`: `k`-limb mux, unsigned maximum, and unsigned minimum.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixEq`: `k`-limb homomorphic equality bit.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixMulLimb`, `Cslib.Crypto.RLWE.TFHE.tfheRadixMulMod`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMul`: limbwise scalar multiplication, modular `m`-limb
  multiplication, and exact `2 * k`-limb multiplication.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheMaskLimb_correct`: single-limb mask correctness.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixSelect_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMax_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMin_correct`: `k`-limb select, max, and min correctness.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixEq_correct`: `k`-limb equality correctness.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixMulLimb_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMulMod_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMul_correct`: modular and exact multiplication correctness.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, LNCS 10031, Springer, 2016, pp. 3--33.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, LNCS 8042, Springer, 2013, pp. 75--92.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### 1. Private Arithmetic and Margin Helpers -/

private theorem flatMargin_mono {d B q w B₁ B₂ : ℕ} (hle : B₁ ≤ B₂)
    (h : 2 * (2 * d * B₂ + (2 * B - 1) * (d / B) * (q % (2 * B))) + q * w < q * (d / B)) :
    2 * (2 * d * B₁ + (2 * B - 1) * (d / B) * (q % (2 * B))) + q * w < q * (d / B) := by
  have : 2 * d * B₁ ≤ 2 * d * B₂ := Nat.mul_le_mul_left _ hle
  omega

private theorem ofDigits_trunc_modEq (B k m : ℕ) (a : Fin k → ℕ) :
    Nat.ofDigits B (List.ofFn fun i : Fin m => if h : i.val < k then a ⟨i.val, h⟩ else 0) ≡
      Nat.ofDigits B (List.ofFn a) [MOD B ^ m] := by
  induction m generalizing k with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ m ih =>
    cases k with
    | zero =>
      rw [Nat.ofDigits_ofFn_eq_sum]
      simp [Nat.ModEq]
    | succ k =>
      rw [Nat.ofDigits_ofFn_succ, Nat.ofDigits_ofFn_succ, pow_succ']
      simpa only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, Fin.mk_zero, Fin.val_succ,
        Nat.add_lt_add_iff_right, Fin.succ_mk] using
        ((ih k (fun i => a i.succ)).mul_left' B).add_left (a 0)

private theorem ofDigits_shift_modEq (B k m j : ℕ) (a : Fin k → ℕ) :
    Nat.ofDigits B (List.ofFn fun i : Fin m =>
        if h : j ≤ i.val ∧ i.val - j < k then a ⟨i.val - j, h.2⟩ else 0) ≡
      Nat.ofDigits B (List.ofFn a) * B ^ j [MOD B ^ m] := by
  induction j generalizing m with
  | zero => simpa using ofDigits_trunc_modEq B k m a
  | succ j ih =>
    cases m with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ m =>
      rw [Nat.ofDigits_ofFn_succ, pow_succ', pow_succ', ← mul_left_comm]
      have h0 : ¬ (j + 1 ≤ 0 ∧ 0 - (j + 1) < k) := by omega
      simpa only [Fin.val_zero, h0, ↓reduceDIte, Fin.val_succ,
        Nat.add_le_add_iff_right, Nat.add_sub_add_right, zero_add] using
        (ih m).mul_left' B

private theorem div_two_pow_step (y w r : ℕ) (hr : r < w) :
    y / 2 ^ (w - (r + 1)) = 2 * (y / 2 ^ (w - r)) + if y.testBit (w - 1 - r) then 1 else 0 := by
  have h1 : w - (r + 1) = w - 1 - r := by omega
  have h2 : w - r = (w - 1 - r) + 1 := by omega
  rw [h1, h2, pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  have := Nat.div_add_mod (y / 2 ^ (w - 1 - r)) 2
  have := Nat.mod_two_eq_zero_or_one (y / 2 ^ (w - 1 - r))
  split_ifs <;> omega

private theorem sum_lt_succ {k : ℕ} (f : Fin k → ℕ) (j : Fin k) :
    (∑ t : Fin k, if t.val < j.val + 1 then f t else 0) =
      (∑ t : Fin k, if t.val < j.val then f t else 0) + f j := by
  have hpt : ∀ t : Fin k, (if t.val < j.val + 1 then f t else 0) =
      (if t.val < j.val then f t else 0) + if t = j then f t else 0 := fun t => by
    by_cases htj : t = j
    · subst htj
      simp
    · have : t.val < j.val + 1 ↔ t.val < j.val := by
        have := Fin.val_ne_of_ne htj
        omega
      simp [htj, this]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem tfheRadix_foldl_modEq {n q m steps : ℕ} (B B_err : ℕ) (s_in : Fin n → Bool)
    (hB : m ≠ 0 → 0 < B)
    (step : Vector (LWECiphertext n q) m → Fin steps → Vector (LWECiphertext n q) m)
    (target : ℕ → ℕ) (ht0 : target 0 = 0)
    (hstep : m ≠ 0 → ∀ (j : Fin steps) (acc : Vector (LWECiphertext n q) m) (u : Fin m → ℕ),
      (∀ i, u i < B) → (∀ i, EncryptsLimb (2 * B) s_in B_err (acc.get i) (u i)) →
      Nat.ofDigits B (List.ofFn u) ≡ target j.val [MOD B ^ m] →
      ∃ v : Fin m → ℕ, (∀ i, v i < B) ∧
        (∀ i, EncryptsLimb (2 * B) s_in B_err ((step acc j).get i) (v i)) ∧
        Nat.ofDigits B (List.ofFn v) ≡ target (j.val + 1) [MOD B ^ m]) :
    ∃ out : Fin m → ℕ, (∀ i, out i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_err
        ((Fin.foldl steps step (Vector.replicate m (lweConst (2 * B) q 0))).get i) (out i)) ∧
      Nat.ofDigits B (List.ofFn out) = target steps % B ^ m := by
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp [Nat.mod_one]⟩
  have hB0 : 0 < B := hB hm0
  let inv (r : ℕ) (acc : Vector (LWECiphertext n q) m) : Prop :=
    ∃ u : Fin m → ℕ, (∀ i, u i < B) ∧ (∀ i, EncryptsLimb (2 * B) s_in B_err (acc.get i) (u i)) ∧
      Nat.ofDigits B (List.ofFn u) ≡ target r [MOD B ^ m]
  have hfold : ∀ (s : ℕ)
      (f : Vector (LWECiphertext n q) m → Fin s → Vector (LWECiphertext n q) m),
      (∀ (j : Fin s) acc, inv j.val acc → inv (j.val + 1) (f acc j)) →
      inv s (Fin.foldl s f (Vector.replicate m (lweConst (2 * B) q 0))) := by
    intro s f hf
    induction s with
    | zero =>
      refine ⟨fun _ => 0, fun _ => hB0,
        fun i => by
          simpa only [Fin.foldl_zero, Vector.get_replicate] using
            encryptsLimb_mono (Nat.zero_le _) (encryptsLimb_lweConst s_in (by omega)), ?_⟩
      simp [ht0, Nat.ModEq]
    | succ s ih =>
      rw [Fin.foldl_succ_last]
      exact hf (Fin.last s) _ (ih (fun a j => f a j.castSucc) fun j a h => hf j.castSucc a h)
  obtain ⟨out, hlt, henc, hmod⟩ := hfold steps step fun j acc ⟨u, hu_lt, hu_enc, hu_mod⟩ =>
    hstep hm0 j acc u hu_lt hu_enc hu_mod
  exact ⟨out, hlt, henc, (Nat.mod_eq_of_lt (Nat.ofDigits_ofFn_lt out hlt)).symm.trans hmod⟩

/-! ### 2. Homomorphic Limb Select, `k`-Limb Mux, `max`, and `min` -/

/-- Masks a limb ciphertext `ct_x` (`x < B`) by a `{0, B}`-encoded control ciphertext `ct_mask`
inside message space `2 * B`, returning a refreshed encryption of `x` when `ct_mask` encrypts `B`
and `0` when `ct_mask` encrypts `0`. -/
@[expose] def tfheMaskLimb {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct_mask ct_x : LWECiphertext n q) : LWECiphertext n q :=
  let ct_sum := materializeLWECt (ct_x + ct_mask)
  materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
    (radixLUT (2 * B) d q (fun u => if u < B then 0 else u - B)) ct_sum)

/-- Correctness of `tfheMaskLimb`: if `ct_mask` encrypts `if keep then B else 0` (noise `≤ B_m`)
and `ct_x` encrypts `x < B` (noise `≤ B_x`), then `tfheMaskLimb` encrypts `if keep then x else 0`
with noise `≤ fullDomainPBSNoiseBound`. -/
theorem tfheMaskLimb_correct {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B B_m B_x b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin :
      2 * (2 * d * (B_x + B_m) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (ct_mask ct_x : LWECiphertext n q) (keep : Bool) (x : ℕ) (hx : x < B)
    (hmask : EncryptsLimb (2 * B) s_in B_m ct_mask (if keep then B else 0))
    (hx_enc : EncryptsLimb (2 * B) s_in B_x ct_x x) :
    EncryptsLimb (2 * B) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out)
      (tfheMaskLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk ct_mask ct_x)
      (if keep then x else 0) := by
  have hsum := encryptsLimb_add (by cases keep <;> simp <;> omega) hx_enc hmask
  have hval : (if x + (if keep then B else 0) < B then 0 else x + (if keep then B else 0) - B) =
      if keep then x else 0 := by cases keep <;> simp [hx]
  have hpbs := encryptsLimb_fullDomainPBS B (B_x + B_m)
    b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin
    (fun u => if u < B then 0 else u - B) (ct_x + ct_mask) _ hsum (by
      rw [hval]
      cases keep <;> simp <;> omega)
  simpa only [tfheMaskLimb, materializeLWECt_eq, hval] using hpbs

/-- Homomorphic `k`-limb radix-`B` multiplexer: selects `A` when `ct_b` encrypts `1` and `C` when
`ct_b` encrypts `0`, sharing the two `{0, B}` and `{B, 0}` control masks across all `k` limbs and
refreshing each output limb via `fullDomainPBS`. -/
@[expose] def tfheRadixSelect {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct_b : LWECiphertext n q) (A C : Fin k → LWECiphertext n q) :
    Vector (LWECiphertext n q) k :=
  let mA := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
    (radixLUT (2 * B) d q (fun u => if u % 2 = 1 then B else 0)) ct_b)
  let mC := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
    (radixLUT (2 * B) d q (fun u => if u % 2 = 1 then 0 else B)) ct_b)
  Vector.ofFn fun i =>
    let sA := tfheMaskLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk mA (A i)
    let sC := tfheMaskLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk mC (C i)
    materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q id) (materializeLWECt (sA + sC)))

/-- Correctness of `tfheRadixSelect`: for any `k : ℕ`, encrypts `if b = 1 then a i else c i` at
every limb with noise `≤ fullDomainPBSNoiseBound`, guarding `B ∣ d`, `ValidFDPBSKeys`, the
`k`-independent flat-bucket margin, and control-bit premises `hb`, `hb_enc` on `k ≠ 0 →`. -/
theorem tfheRadixSelect_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_b B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_b (max B_in B_fd + B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (ct_b : LWECiphertext n q) (A C : Fin k → LWECiphertext n q)
    (b : ℕ) (a c : Fin k → ℕ)
    (hb : k ≠ 0 → b < 2) (ha_lt : ∀ i, a i < B) (hc_lt : ∀ i, c i < B)
    (hb_enc : k ≠ 0 → EncryptsLimb (2 * B) s_in B_b ct_b b)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hC : ∀ i, EncryptsLimb (2 * B) s_in B_in (C i) (c i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let out := tfheRadixSelect B b_br b_ks b_pf b_out ℓ_out cbk ksk ct_b A C
    ∀ i, EncryptsLimb (2 * B) s_in B_fd (out.get i) (if b = 1 then a i else c i) := by
  dsimp only
  intro i
  have hne : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  have hbd := hBd hne
  have hk := hkeys hne
  have hfm := hflat_margin hne
  have hb' := hb hne
  have hb_e := hb_enc hne
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (ha_lt i)
  have hmod : b % 2 = 1 ↔ b = 1 := by omega
  have hmA_eq : (if b % 2 = 1 then B else 0) = if decide (b = 1) then B else 0 := by simp [hmod]
  have hmC_eq : (if b % 2 = 1 then 0 else B) = if !decide (b = 1) then B else 0 := by
    by_cases h1 : b = 1 <;> simp [hmod, h1]
  have hmA := encryptsLimb_fullDomainPBS B B_b b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hbd s_in cbk ksk hk (flatMargin_mono (le_max_left _ _) hfm)
    (fun u => if u % 2 = 1 then B else 0) ct_b b hb_e (by split_ifs <;> omega)
  have hmC := encryptsLimb_fullDomainPBS B B_b b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hbd s_in cbk ksk hk (flatMargin_mono (le_max_left _ _) hfm)
    (fun u => if u % 2 = 1 then 0 else B) ct_b b hb_e (by split_ifs <;> omega)
  have hfm_in := flatMargin_mono ((Nat.add_le_add_right (le_max_left _ _) _).trans
    (le_max_right _ _)) hfm
  have hsA := tfheMaskLimb_correct B _ B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hbd s_in cbk ksk hk hfm_in _ (A i) (decide (b = 1)) (a i) (ha_lt i)
    (by simpa only [hmA_eq, materializeLWECt_eq] using hmA) (hA i)
  have hsC := tfheMaskLimb_correct B _ B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hbd s_in cbk ksk hk hfm_in _ (C i) (!decide (b = 1)) (c i) (hc_lt i)
    (by simpa only [hmC_eq, materializeLWECt_eq] using hmC) (hC i)
  have hcomb : (if decide (b = 1) = true then a i else 0) +
      (if (!decide (b = 1)) = true then c i else 0) = if b = 1 then a i else c i := by
    by_cases h1 : b = 1 <;> simp [h1]
  have hsum := encryptsLimb_add (by
    have := ha_lt i
    have := hc_lt i
    rw [hcomb]
    split_ifs <;> omega) hsA hsC
  rw [hcomb] at hsum
  have hfm_id := flatMargin_mono ((Nat.add_le_add_right (le_max_right _ _) _).trans
    (le_max_right _ _)) hfm
  have href := encryptsLimb_fullDomainPBS B _ b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hbd s_in cbk ksk hk hfm_id id _ _ hsum (by
      have := ha_lt i
      have := hc_lt i
      dsimp only [id]
      split_ifs <;> omega)
  simpa only [tfheRadixSelect, Vector.get_ofFn, materializeLWECt_eq,
    id_eq] using href

/-- Homomorphic `k`-limb radix-`B` unsigned maximum via `tfheRadixLt` and `tfheRadixSelect`. -/
@[expose] def tfheRadixMax {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A C : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  let lt := tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
  tfheRadixSelect B b_br b_ks b_pf b_out ℓ_out cbk ksk lt C A

/-- Homomorphic `k`-limb radix-`B` unsigned minimum via `tfheRadixLt` and `tfheRadixSelect`. -/
@[expose] def tfheRadixMin {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A C : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  let lt := tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
  tfheRadixSelect B b_br b_ks b_pf b_out ℓ_out cbk ksk lt A C

private theorem tfheRadixLt_select_enc {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max (2 * B_in + B_fd) (2 * B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A C X Y : Fin k → LWECiphertext n q) (a c x y : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hc_lt : ∀ i, c i < B)
    (hx_lt : ∀ i, x i < B) (hy_lt : ∀ i, y i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hC : ∀ i, EncryptsLimb (2 * B) s_in B_in (C i) (c i))
    (hX : ∀ i, EncryptsLimb (2 * B) s_in B_in (X i) (x i))
    (hY : ∀ i, EncryptsLimb (2 * B) s_in B_in (Y i) (y i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let lt := Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn c)
    let out := if lt then x else y
    ∀ i, EncryptsLimb (2 * B) s_in B_fd
      ((tfheRadixSelect B b_br b_ks b_pf b_out ℓ_out cbk ksk
        (tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A C) X Y).get i) (out i) := by
  dsimp only
  intro i
  have hne : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  have hB : 1 ≤ B := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (ha_lt i))
  set bit := if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn c) then 1 else 0
  have hlt_enc := (tfheRadixLt_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hB hBd s_in cbk ksk hkeys (fun hk => flatMargin_mono (le_max_left _ _) (hflat_margin hk))
    (fun hk => budget_of_flat_margin (by omega) (hflat_margin hk))
    A C a c ha_lt hc_lt hA hC).1
  simp only [hne, ↓reduceIte] at hlt_enc
  have hsel := tfheRadixSelect_correct B _ B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hBd s_in cbk ksk hkeys (fun hk => flatMargin_mono (by omega) (hflat_margin hk))
    _ X Y bit x y (fun _ => by
      dsimp [bit]
      split_ifs <;> omega) hx_lt hy_lt (fun _ => hlt_enc) hX hY i
  by_cases hlt : Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn c) <;>
    simpa only [bit, hlt, ↓reduceIte, one_ne_zero, zero_ne_one] using hsel

/-- Correctness of `tfheRadixMax`: yields limbs `out i < B` with noise `≤ fullDomainPBSNoiseBound`
whose radix-`B` value equals `max (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn c))`.
-/
theorem tfheRadixMax_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max (2 * B_in + B_fd) (2 * B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A C : Fin k → LWECiphertext n q) (a c : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hc_lt : ∀ i, c i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hC : ∀ i, EncryptsLimb (2 * B) s_in B_in (C i) (c i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheRadixMax B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
    ∃ out : Fin k → ℕ, (∀ i, out i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.get i) (out i)) ∧
      Nat.ofDigits B (List.ofFn out) =
        max (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn c)) := by
  refine ⟨if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn c) then c else a,
    fun i => by
      split_ifs
      · exact hc_lt i
      · exact ha_lt i,
    tfheRadixLt_select_enc B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      hBd s_in cbk ksk hkeys hflat_margin A C C A a c c a ha_lt hc_lt hc_lt ha_lt hA hC hC hA,
    by split_ifs <;> omega⟩

/-- Decoding corollary of `tfheRadixMax_correct` (deriving the `k ≠ 0` decoding budget via
`budget_of_flat_margin`). -/
theorem tfheRadixMax_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max (2 * B_in + B_fd) (2 * B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A C : Fin k → LWECiphertext n q) (a c : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hc_lt : ∀ i, c i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hC : ∀ i, EncryptsLimb (2 * B) s_in B_in (C i) (c i)) :
    let res := tfheRadixMax B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
    ∃ out : Fin k → ℕ, (∀ i, out i < B) ∧
      (∀ i, ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (out i : ZMod (2 * B))) ∧
      Nat.ofDigits B (List.ofFn out) =
        max (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn c)) := by
  obtain ⟨out, hlt, henc, hval⟩ := tfheRadixMax_correct B B_in b_br b_ks b_pf b_out ℓ_out
    B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin A C a c ha_lt hc_lt hA hC
  refine ⟨out, hlt, fun i => ?_, hval⟩
  have hne : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  exact encryptsLimb_decode (henc i) (budget_of_flat_margin (by omega) (hflat_margin hne))

/-- Correctness of `tfheRadixMin`: yields limbs `out i < B` with noise `≤ fullDomainPBSNoiseBound`
whose radix-`B` value equals `min (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn c))`.
-/
theorem tfheRadixMin_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max (2 * B_in + B_fd) (2 * B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A C : Fin k → LWECiphertext n q) (a c : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hc_lt : ∀ i, c i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hC : ∀ i, EncryptsLimb (2 * B) s_in B_in (C i) (c i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheRadixMin B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
    ∃ out : Fin k → ℕ, (∀ i, out i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.get i) (out i)) ∧
      Nat.ofDigits B (List.ofFn out) =
        min (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn c)) := by
  exact ⟨if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn c) then a else c,
    fun i => by
      by_cases h : Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn c)
      · simp only [h, ↓reduceIte]
        exact ha_lt i
      · simp only [h, ↓reduceIte]
        exact hc_lt i,
    tfheRadixLt_select_enc B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      hBd s_in cbk ksk hkeys hflat_margin A C A C a c a c ha_lt hc_lt ha_lt hc_lt hA hC hA hC,
    by split_ifs <;> omega⟩

/-- Decoding corollary of `tfheRadixMin_correct` (deriving the `k ≠ 0` decoding budget via
`budget_of_flat_margin`). -/
theorem tfheRadixMin_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max (2 * B_in + B_fd) (2 * B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A C : Fin k → LWECiphertext n q) (a c : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hc_lt : ∀ i, c i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hC : ∀ i, EncryptsLimb (2 * B) s_in B_in (C i) (c i)) :
    let res := tfheRadixMin B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
    ∃ out : Fin k → ℕ, (∀ i, out i < B) ∧
      (∀ i, ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (out i : ZMod (2 * B))) ∧
      Nat.ofDigits B (List.ofFn out) =
        min (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn c)) := by
  obtain ⟨out, hlt, henc, hval⟩ := tfheRadixMin_correct B B_in b_br b_ks b_pf b_out ℓ_out
    B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin A C a c ha_lt hc_lt hA hC
  refine ⟨out, hlt, fun i => ?_, hval⟩
  have hne : k ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  exact encryptsLimb_decode (henc i) (budget_of_flat_margin (by omega) (hflat_margin hne))

/-! ### 3. Constant-Budget `k`-Limb Equality -/

/-- Homomorphic `k`-limb radix-`B` equality (`1 ≤ B`, and `2 ≤ B` for `k ≠ 0`): folds from
`lweConst (2 * B) q 1`, testing `A i + negateLimb B q (C i) = B - 1` via `fullDomainPBS` and
combining via `u = 2`. -/
@[expose] def tfheRadixEq {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    ∀ {k : ℕ}, (Fin k → LWECiphertext n q) → (Fin k → LWECiphertext n q) → LWECiphertext n q
  | 0, _, _ => lweConst (2 * B) q 1
  | _ + 1, A, C =>
    let acc := tfheRadixEq B b_br b_ks b_pf b_out ℓ_out cbk ksk (Fin.init A) (Fin.init C)
    let diff := materializeLWECt (A (Fin.last _) + negateLimb B q (C (Fin.last _)))
    let eq_i := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q (fun u => if u = B - 1 then 1 else 0)) diff)
    materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q (fun u => if u = 2 then 1 else 0)) (materializeLWECt (acc + eq_i)))

/-- Correctness of `tfheRadixEq` (`1 ≤ B`, and `2 ≤ B` for `k ≠ 0`): encrypts
`if Nat.ofDigits B (List.ofFn a) = Nat.ofDigits B (List.ofFn c) then 1 else 0` with noise
`≤ if k = 0 then 0 else fullDomainPBSNoiseBound`, needing zero PBS keys, `B ∣ d`, margin, or
decoding budget at `k = 0`. -/
theorem tfheRadixEq_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB1 : 1 ≤ B) (hB2 : k ≠ 0 → 2 ≤ B) (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (2 * max B_in B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A C : Fin k → LWECiphertext n q) (a c : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hc_lt : ∀ i, c i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hC : ∀ i, EncryptsLimb (2 * B) s_in B_in (C i) (c i)) :
    let B_out := if k = 0 then 0
      else fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
    EncryptsLimb (2 * B) s_in B_out (tfheRadixEq B b_br b_ks b_pf b_out ℓ_out cbk ksk A C)
      (if Nat.ofDigits B (List.ofFn a) = Nat.ofDigits B (List.ofFn c) then 1 else 0) := by
  suffices h : EncryptsLimb (2 * B) s_in
      (if k = 0 then 0 else fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
        b_pf ℓ_pf B_pf b_out ℓ_out)
      (tfheRadixEq B b_br b_ks b_pf b_out ℓ_out cbk ksk A C) (if a = c then 1 else 0) by
    have hiff : a = c ↔ Nat.ofDigits B (List.ofFn a) = Nat.ofDigits B (List.ofFn c) :=
      ⟨fun h => by rw [h], Nat.ofDigits_ofFn_inj ha_lt hc_lt⟩
    simpa only [← hiff] using h
  induction k with
  | zero =>
    have heq : a = c := funext fun i => i.elim0
    simpa only [tfheRadixEq, heq, ↓reduceIte] using encryptsLimb_lweConst (n := n) s_in (by omega)
  | succ k ih =>
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hB := hB2 hne
    have hbd := hBd hne
    have hk := hkeys hne
    have hfm := hflat_margin hne
    have hacc := encryptsLimb_mono (B₂ := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S
        b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out) (by cases k <;> simp)
      (ih (fun _ => hB) (fun _ => hbd) (fun _ => hk) (fun _ => hfm) (Fin.init A) (Fin.init C)
        (Fin.init a) (Fin.init c) (fun i => ha_lt i.castSucc) (fun i => hc_lt i.castSucc)
        (fun i => hA i.castSucc) (fun i => hC i.castSucc))
    have hal := ha_lt (Fin.last k)
    have hcl := hc_lt (Fin.last k)
    have hdiff := encryptsLimb_add (by omega) (hA (Fin.last k))
      (encryptsLimb_negateLimb hcl (hC (Fin.last k)))
    have heqi_eq : (if a (Fin.last k) + (B - 1 - c (Fin.last k)) = B - 1 then 1 else 0) =
        if a (Fin.last k) = c (Fin.last k) then 1 else 0 := by
      have : a (Fin.last k) + (B - 1 - c (Fin.last k)) = B - 1 ↔
          a (Fin.last k) = c (Fin.last k) := by omega
      simp [this]
    have heqi := encryptsLimb_fullDomainPBS B (B_in + B_in) b_br b_ks b_pf b_out ℓ_out
      B_br B_S B_ks B_pf hbd s_in cbk ksk hk (flatMargin_mono (by omega) hfm)
      (fun u => if u = B - 1 then 1 else 0) _ _ hdiff (by split_ifs <;> omega)
    rw [heqi_eq] at heqi
    have hand := encryptsLimb_add (by split_ifs <;> omega) hacc heqi
    have hiff : a = c ↔ Fin.init a = Fin.init c ∧ a (Fin.last k) = c (Fin.last k) :=
      ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun ⟨h1, h2⟩ => funext
        (Fin.lastCases h2 (fun j => congrFun h1 j))⟩
    have hand_eq : (if (if Fin.init a = Fin.init c then 1 else 0) +
          (if a (Fin.last k) = c (Fin.last k) then 1 else 0) = 2 then 1 else 0) =
        if a = c then 1 else 0 := by
      by_cases h1 : Fin.init a = Fin.init c <;> by_cases h2 : a (Fin.last k) = c (Fin.last k) <;>
        simp [hiff, h1, h2]
    have hres := encryptsLimb_fullDomainPBS B _ b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      hbd s_in cbk ksk hk (flatMargin_mono (by omega) hfm)
      (fun u => if u = 2 then 1 else 0) _ _ hand (by split_ifs <;> omega)
    simpa only [tfheRadixEq, hne, ↓reduceIte, materializeLWECt_eq, hand_eq] using hres

/-- Decoding corollary of `tfheRadixEq_correct`: derives the `k ≠ 0` decoding budget via
`budget_of_flat_margin` and guards `hbudget` on the sharp `k = 0 → 2 * B ≤ q` condition for
`lweConst (2 * B) q 1`. -/
theorem tfheRadixEq_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB1 : 1 ≤ B) (hB2 : k ≠ 0 → 2 ≤ B) (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (2 * max B_in B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (hbudget : k = 0 → 2 * B ≤ q)
    (A C : Fin k → LWECiphertext n q) (a c : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hc_lt : ∀ i, c i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hC : ∀ i, EncryptsLimb (2 * B) s_in B_in (C i) (c i)) :
    let bit : ℕ := if Nat.ofDigits B (List.ofFn a) = Nat.ofDigits B (List.ofFn c) then 1 else 0
    ZMod.modulusSwitch (2 * B)
      ((tfheRadixEq B b_br b_ks b_pf b_out ℓ_out cbk ksk A C).phase (binarySecret q s_in)) =
      (bit : ZMod (2 * B)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hq_ge : 2 * B ≤ q := hbudget rfl
    have hq_mod : 2 * (2 * B * 0 + (q % (2 * B)) * 1) < q := by
      have := Nat.div_add_mod q (2 * B)
      have := Nat.mod_lt q (by omega : 0 < 2 * B)
      have := Nat.le_mul_of_pos_right (2 * B) (Nat.div_pos hq_ge (by omega))
      omega
    have hdec := ZMod.modulusSwitch_scale_add_eq (Q := q) (q := 2 * B) (B_M := 1) (B_e := 0)
      (M := 1) (e := 0) (by decide) (by decide) hq_mod
    simpa [tfheRadixEq, lweConst, LWECiphertext.phase, -Int.natCast_ediv] using hdec
  · refine encryptsLimb_decode (tfheRadixEq_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks
      B_pf hB1 hB2 hBd s_in cbk ksk hkeys hflat_margin A C a c ha_lt hc_lt hA hC) ?_
    simp only [hk0, ↓reduceIte]
    exact budget_of_flat_margin (by omega) (hflat_margin hk0)

/-! ### 4. Arbitrary-Base `k`-Limb Multiplication -/

private theorem tfheRadixAdd_zero_modEq {n d q ℓ_br ℓ_ks ℓ_pf m : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB : 0 < B) (hBd : B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hfm :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in (2 * B_fd) + B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A C : Fin m → LWECiphertext n q) (a c : Fin m → ℕ)
    (ha_lt : ∀ i, a i < B) (hc_lt : ∀ i, c i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out)
      (A i) (a i))
    (hC : ∀ i, EncryptsLimb (2 * B) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out)
      (C i) (c i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    ∃ s : Fin m → ℕ, (∀ i, s i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd
        ((tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A C (lweConst (2 * B) q 0)).1 i)
        (s i)) ∧
      Nat.ofDigits B (List.ofFn s) ≡
        Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn c) [MOD B ^ m] := by
  obtain ⟨s, cout, hs_lt, _, hs_enc, _, hs_val⟩ :=
    tfheRadixAdd_correct B _ 0 b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf (fun _ => hBd) s_in
      cbk ksk (fun _ => hkeys) (fun _ => flatMargin_mono (by omega) hfm) A C
      (lweConst (2 * B) q 0) a c 0 ha_lt hc_lt (by decide) hA hC
      (encryptsLimb_lweConst s_in (by omega))
  refine ⟨s, hs_lt, hs_enc, ?_⟩
  rw [add_zero] at hs_val
  rw [← hs_val]
  exact ((Nat.modEq_zero_iff_dvd.mpr ⟨cout, by ring⟩).add_left _).symm

/-- Multiplies an `m`-limb radix-`B` ciphertext `A` by a single limb `ct_y` (`y < B`) modulo
`B ^ m` via MSB-first binary double-and-add over `Nat.clog 2 B` bits, staying entirely in message
space `2 * B`. -/
@[expose] def tfheRadixMulLimb {n d q ℓ_br ℓ_ks ℓ_pf m : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin m → LWECiphertext n q) (ct_y : LWECiphertext n q) : Vector (LWECiphertext n q) m :=
  Fin.foldl (Nat.clog 2 B) (fun acc r =>
    let dbl := Vector.ofFn (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk
      acc.get acc.get (lweConst (2 * B) q 0)).1
    let mask := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q
        (fun u => if u.testBit (Nat.clog 2 B - 1 - r.val) then B else 0)) ct_y)
    let term := Vector.ofFn fun i => tfheMaskLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk mask (A i)
    Vector.ofFn (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk
      dbl.get term.get (lweConst (2 * B) q 0)).1)
    (Vector.replicate m (lweConst (2 * B) q 0))

/-- Correctness of `tfheRadixMulLimb`: yields `m` limbs `out i < B` with noise
`≤ fullDomainPBSNoiseBound` satisfying
`Nat.ofDigits B (List.ofFn out) = (Nat.ofDigits B (List.ofFn a) * y) % B ^ m`. At `m = 0` or
`B = 1` (`Nat.clog 2 1 = 0`), no PBS calls occur, so `hBd`, `hkeys`, `hflat_margin`, `hA`, and
`hy` are guarded on `2 ≤ B →` (and `m ≠ 0 →`). -/
theorem tfheRadixMulLimb_correct {n d q ℓ_br ℓ_ks ℓ_pf m : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : m ≠ 0 → 2 ≤ B → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : m ≠ 0 → 2 ≤ B →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : m ≠ 0 → 2 ≤ B →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in (2 * B_fd) + B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A : Fin m → LWECiphertext n q) (ct_y : LWECiphertext n q) (a : Fin m → ℕ) (y : ℕ)
    (ha_lt : ∀ i, a i < B) (hy_lt : m ≠ 0 → y < B)
    (hA : 2 ≤ B → ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hy : m ≠ 0 → 2 ≤ B → EncryptsLimb (2 * B) s_in B_in ct_y y) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheRadixMulLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk A ct_y
    ∃ out : Fin m → ℕ, (∀ i, out i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.get i) (out i)) ∧
      Nat.ofDigits B (List.ofFn out) = (Nat.ofDigits B (List.ofFn a) * y) % B ^ m := by
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp [Nat.mod_one]⟩
  have hylt := hy_lt hm0
  by_cases hB2 : 2 ≤ B
  swap
  · obtain rfl : B = 1 := by omega
    exact ⟨fun _ => 0, fun _ => Nat.zero_lt_one, fun i => by
      simpa [tfheRadixMulLimb] using
        encryptsLimb_mono (Nat.zero_le _) (encryptsLimb_lweConst (q := q) s_in Nat.two_pos),
      by simp [Nat.mod_one]⟩
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  set w := Nat.clog 2 B
  have hB : 0 < B := by omega
  rw [show Nat.ofDigits B (List.ofFn a) * y =
      Nat.ofDigits B (List.ofFn a) * (y / 2 ^ (w - w)) by simp]
  refine tfheRadix_foldl_modEq B B_fd s_in (fun _ => hB) _
    (fun r => Nat.ofDigits B (List.ofFn a) * (y / 2 ^ (w - r)))
    (by rw [Nat.sub_zero, Nat.div_eq_of_lt (hylt.trans_le (Nat.le_pow_clog one_lt_two B)),
      mul_zero])
    fun _ r acc u hu_lt hu_enc hu_mod => by
      have hbd := hBd hm0 hB2
      have hk := hkeys hm0 hB2
      have hfm := hflat_margin hm0 hB2
      obtain ⟨dv, hdv_lt, hdv_enc, hdv_m⟩ := tfheRadixAdd_zero_modEq B B_in b_br b_ks b_pf b_out
        ℓ_out B_br B_S B_ks B_pf hB hbd s_in cbk ksk hk hfm acc.get acc.get u u hu_lt hu_lt hu_enc
        hu_enc
      have hmask := encryptsLimb_fullDomainPBS B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        hbd s_in cbk ksk hk (flatMargin_mono (by omega) hfm)
        (fun z => if z.testBit (w - 1 - r.val) then B else 0) ct_y y (hy hm0 hB2)
        (by split_ifs <;> omega)
      set bit := y.testBit (w - 1 - r.val)
      let tv : Fin m → ℕ := fun i => if bit then a i else 0
      let mct := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * B) d q (fun z => if z.testBit (w - 1 - r.val) then B else 0)) ct_y)
      have htv_enc : ∀ i, EncryptsLimb (2 * B) s_in B_fd
          ((Vector.ofFn fun i => tfheMaskLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk mct (A i)).get
            i) (tv i) := fun i => by
        rw [Vector.get_ofFn]
        exact tfheMaskLimb_correct B B_fd B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
          hbd s_in cbk ksk hk (flatMargin_mono (by omega) hfm) mct (A i) bit (a i) (ha_lt i)
          (by simpa only [mct, materializeLWECt_eq] using hmask) (hA hB2 i)
      obtain ⟨nv, hnv_lt, hnv_enc, hnv_m⟩ := tfheRadixAdd_zero_modEq B B_in b_br b_ks b_pf b_out
        ℓ_out B_br B_S B_ks B_pf hB hbd s_in cbk ksk hk hfm (Vector.ofFn _).get _ dv tv hdv_lt
        (fun i => by cases hbit : bit <;> simp [tv, hbit, ha_lt i, hB])
        (fun i => by simpa only [Vector.get_ofFn] using hdv_enc i)
        htv_enc
      refine ⟨nv, hnv_lt,
        fun i => by simpa only [Vector.get_ofFn] using hnv_enc i, ?_⟩
      have htv_val : Nat.ofDigits B (List.ofFn tv) =
          Nat.ofDigits B (List.ofFn a) * if bit then 1 else 0 := by
        cases hbit : bit <;> simp [tv, hbit]
      refine (hnv_m.trans ((hdv_m.trans (hu_mod.add hu_mod)).add_right _)).trans
        (congrArg (· % B ^ m) ?_)
      rw [htv_val, div_two_pow_step y w r.val r.isLt, mul_add]
      ring

/-- Homomorphic modular `m`-limb multiplication of two `k`-limb radix-`B` ciphertexts `A` and
`B_ct`, accumulating noiselessly limb-shifted scalar products via `tfheRadixMulLimb` and
`tfheRadixAdd`. -/
@[expose] def tfheRadixMulMod {n d q ℓ_br ℓ_ks ℓ_pf k m : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) m :=
  Fin.foldl k (fun acc j =>
    let shifted := Vector.ofFn fun i : Fin m =>
      if h : j.val ≤ i.val ∧ i.val - j.val < k then A ⟨i.val - j.val, h.2⟩
      else lweConst (2 * B) q 0
    let prod := tfheRadixMulLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk shifted.get (B_ct j)
    Vector.ofFn (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk
      acc.get prod.get (lweConst (2 * B) q 0)).1)
    (Vector.replicate m (lweConst (2 * B) q 0))

/-- Correctness of `tfheRadixMulMod`: yields `m` limbs `out i < B` with noise
`≤ fullDomainPBSNoiseBound` satisfying
`Nat.ofDigits B (List.ofFn out) = (Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b)) %
B ^ m`, and exact equality whenever `2 * k ≤ m`. Operand premises are guarded on `m ≠ 0 →`, and
`hB` is required only when `m ≠ 0` and `k = 0`. -/
theorem tfheRadixMulMod_correct {n d q ℓ_br ℓ_ks ℓ_pf k m : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB : m ≠ 0 → k = 0 → 1 ≤ B) (hBd : m ≠ 0 → k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : m ≠ 0 → k ≠ 0 →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : m ≠ 0 → k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in (2 * B_fd) + B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : m ≠ 0 → ∀ i, a i < B) (hb_lt : m ≠ 0 → ∀ i, b i < B)
    (hA : m ≠ 0 → ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : m ≠ 0 → ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheRadixMulMod (m := m) B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    ∃ out : Fin m → ℕ, (∀ i, out i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.get i) (out i)) ∧
      Nat.ofDigits B (List.ofFn out) =
        (Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b)) % B ^ m ∧
      (2 * k ≤ m → Nat.ofDigits B (List.ofFn out) =
        Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b)) := by
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  have hB_pos : m ≠ 0 → 0 < B := fun hm0 =>
    if hk : k = 0 then hB hm0 hk else lt_of_le_of_lt (Nat.zero_le _) (ha_lt hm0 ⟨0, by omega⟩)
  have hmod_res : ∃ out : Fin m → ℕ, (∀ i, out i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd
        ((tfheRadixMulMod (m := m) B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).get i)
        (out i)) ∧
      Nat.ofDigits B (List.ofFn out) =
        (Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b)) % B ^ m := by
    rw [show Nat.ofDigits B (List.ofFn b) =
        ∑ t : Fin k, if t.val < k then b t * B ^ t.val else 0 by
      simp [Nat.ofDigits_ofFn_eq_sum]]
    refine tfheRadix_foldl_modEq B B_fd s_in hB_pos _
        (fun r => Nat.ofDigits B (List.ofFn a) *
          ∑ t : Fin k, if t.val < r then b t * B ^ t.val else 0) (by simp)
        fun hm0 j acc u hu_lt hu_enc hu_mod => by
          have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
          let shifted := Vector.ofFn fun i : Fin m =>
            if h : j.val ≤ i.val ∧ i.val - j.val < k then A ⟨i.val - j.val, h.2⟩
            else lweConst (2 * B) q 0
          let sh : Fin m → ℕ := fun i =>
            if h : j.val ≤ i.val ∧ i.val - j.val < k then a ⟨i.val - j.val, h.2⟩ else 0
          obtain ⟨pv, hpv_lt, hpv_enc, hpv_val⟩ :=
            tfheRadixMulLimb_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
              (fun _ _ => hBd hm0 hk0) s_in cbk ksk (fun _ _ => hkeys hm0 hk0)
              (fun _ _ => hflat_margin hm0 hk0) shifted.get (B_ct j) sh (b j)
              (fun i => if h : j.val ≤ i.val ∧ i.val - j.val < k then
                by simpa [sh, h] using ha_lt hm0 _ else by simpa [sh, h] using hB_pos hm0)
              (fun _ => hb_lt hm0 j)
              (fun _ i => by
                dsimp [shifted, sh]
                rw [Vector.get_ofFn]
                split_ifs
                · exact hA hm0 _
                · exact encryptsLimb_mono (Nat.zero_le _)
                    (encryptsLimb_lweConst s_in (Nat.mul_pos Nat.two_pos (hB_pos hm0))))
              (fun _ _ => hB_ct hm0 j)
          obtain ⟨nv, hnv_lt, hnv_enc, hnv_m⟩ := tfheRadixAdd_zero_modEq B B_in b_br b_ks b_pf b_out
            ℓ_out B_br B_S B_ks B_pf (hB_pos hm0) (hBd hm0 hk0) s_in cbk ksk (hkeys hm0 hk0)
            (hflat_margin hm0 hk0) _ _ u pv hu_lt hpv_lt hu_enc hpv_enc
          have hpv_m : Nat.ofDigits B (List.ofFn pv) ≡
              Nat.ofDigits B (List.ofFn a) * (b j * B ^ j.val) [MOD B ^ m] :=
            (hpv_val ▸ Nat.mod_modEq _ _).trans
              (((ofDigits_shift_modEq B k m j.val a).mul_right (b j)).trans
                (congrArg (· % B ^ m) (by ring)))
          refine ⟨nv, hnv_lt,
            fun i => by simpa only [Vector.get_ofFn] using hnv_enc i,
            (hnv_m.trans (hu_mod.add hpv_m)).trans (congrArg (· % B ^ m) ?_)⟩
          rw [sum_lt_succ (fun t => b t * B ^ t.val) j, mul_add]
  obtain ⟨out, hout_lt, hout_enc, hout_mod⟩ := hmod_res
  refine ⟨out, hout_lt, hout_enc, hout_mod, fun h2k => ?_⟩
  by_cases hm0 : m = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := ⟨hm0, by omega⟩
    simp
  · have hltp := Nat.mul_lt_mul'' (Nat.ofDigits_ofFn_lt a (ha_lt hm0))
      (Nat.ofDigits_ofFn_lt b (hb_lt hm0))
    rw [← pow_add, ← two_mul] at hltp
    exact hout_mod.trans (Nat.mod_eq_of_lt (hltp.trans_le (Nat.pow_le_pow_right (hB_pos hm0) h2k)))

/-- Homomorphic exact `2 * k`-limb multiplication of two `k`-limb radix-`B` ciphertexts `A` and
`B_ct` (`tfheRadixMulMod` with output width `2 * k`). -/
@[expose] def tfheRadixMul {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) (2 * k) :=
  tfheRadixMulMod (m := 2 * k) B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct

/-- Exact `2 * k`-limb TFHE multiplication correctness: under a single `k`-independent flat-bucket
margin (guarded on `k ≠ 0 →` together with `B ∣ d` and `ValidFDPBSKeys`), recovers exact
`Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b)` with zero overflow and noise
`≤ fullDomainPBSNoiseBound`. -/
theorem tfheRadixMul_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in (2 * B_fd) + B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheRadixMul B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    ∃ out : Fin (2 * k) → ℕ, (∀ i, out i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.get i) (out i)) ∧
      Nat.ofDigits B (List.ofFn out) =
        Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b) := by
  obtain ⟨out, hout_lt, hout_enc, _, hout_eq⟩ := tfheRadixMulMod_correct (m := 2 * k)
    B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf (fun _ _ => by omega)
    (fun _ hk => hBd hk) s_in cbk ksk (fun _ hk => hkeys hk) (fun _ hk => hflat_margin hk)
    A B_ct a b (fun _ => ha_lt) (fun _ => hb_lt) (fun _ => hA) (fun _ => hB_ct)
  exact ⟨out, hout_lt, hout_enc, hout_eq le_rfl⟩

/-- Decoding corollary of `tfheRadixMul_correct` (deriving the `k ≠ 0` decoding budget via
`budget_of_flat_margin`). -/
theorem tfheRadixMul_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in (2 * B_fd) + B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    let res := tfheRadixMul B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    ∃ out : Fin (2 * k) → ℕ, (∀ i, out i < B) ∧
      (∀ i, ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (out i : ZMod (2 * B))) ∧
      Nat.ofDigits B (List.ofFn out) =
        Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b) := by
  obtain ⟨out, hlt, henc, hval⟩ := tfheRadixMul_correct B B_in b_br b_ks b_pf b_out ℓ_out
    B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin A B_ct a b ha_lt hb_lt hA hB_ct
  refine ⟨out, hlt, fun i => ?_, hval⟩
  have hne : k ≠ 0 := fun h0 => Nat.not_lt_zero i.val (by simpa [h0] using i.isLt)
  exact encryptsLimb_decode (henc i)
    (budget_of_flat_margin (Nat.le_add_left _ _) (hflat_margin hne))

/-! ### 5. Concrete Non-Degenerate Witnesses (`d = 12`, `q = 2 ^ 28 - 1`, `B = 4` and `B = 3`) -/

private abbrev witQ : ℕ := 268435455

private abbrev witBfd : ℕ := fullDomainPBSNoiseBound 1 12 1 28 1 1 1 28 1 1 28 1 1 28

private def witMulS : Negacyclic ℤ 12 :=
  Negacyclic.ofCoeffs fun i => if i.val ≤ 2 then 1 else 0

private def witMulCBK : CircuitBootKey 1 12 witQ 28 28 :=
  let S : Negacyclic (ZMod witQ) 12 := castPoly witMulS
  let mk (out : Negacyclic (ZMod witQ) 12) : PrivFuncKSKey 12 12 witQ 28 :=
    ⟨fun i => kskEncrypt 1 S (S.coeffs i • out) (fun _ => 2) (fun _ => 1),
      kskEncrypt 1 S out (fun _ => 3) (fun _ => 1)⟩
  ⟨fun i => rgswEncrypt 1 S (if (![true] : Fin 1 → Bool) i then 1 else 0) 1 3
      (fun _ => 1) (fun _ => 1), mk (-S), mk 1⟩

private def witMulKSK : LWEKeySwitchKey 12 1 witQ 28 :=
  ⟨fun j r => ⟨![2], ![2] ⬝ᵥ binarySecret witQ ![true] +
    (2 ^ (r.val * 1) : ZMod witQ) * (castPoly witMulS).coeffs j + 1⟩⟩

private theorem witMul_keys :
    ValidFDPBSKeys (n := 1) (d := 12) (q := witQ) (ℓ_br := 28) (ℓ_ks := 28) (ℓ_pf := 28)
      1 1 1 1 28 1 1 1 1 ![true] witMulCBK witMulKSK where
  hq_odd := ⟨134217727, by decide⟩
  hq_br := by decide
  hq_ks := by decide
  hq_pf := by decide
  hq_out := by decide
  hmargin := by decide
  valid :=
    ⟨witMulS, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ => 1, fun _ => 1,
      fun _ _ => 1, fun r => by
        simp only [witMulS, Negacyclic.coeffs_ofCoeffs]
        split_ifs <;> decide,
      ⟨fun i => isRGSW_rgswEncrypt _ _ _ _ _ _ _,
        ⟨fun _ => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
        ⟨fun _ => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩⟩,
      fun _ _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ _ => by
        simp only [witMulKSK, LWECiphertext.phase]
        ring,
      fun _ _ => by simp⟩

private def witMulCt (B : ℕ) (a : Fin 1 → ZMod witQ) (e : ℤ) (v : ℕ) : LWECiphertext 1 witQ :=
  ⟨a, a ⬝ᵥ binarySecret witQ ![true] + (((v * (witQ / (2 * B)) : ℕ) : ℤ) + e : ZMod witQ)⟩

private theorem witMul_enc (B : ℕ) (a : Fin 1 → ZMod witQ) (e : ℤ) (he : |e| ≤ 2)
    (v : ℕ) (hv : v < B) : EncryptsLimb (2 * B) ![true] witBfd (witMulCt B a e v) v :=
  ⟨by omega, e, by
    simp only [witMulCt, LWECiphertext.phase]
    ring,
    he.trans (by decide : (2 : ℤ) ≤ witBfd)⟩

private theorem ofDigits_two (B x y : ℕ) :
    Nat.ofDigits B (List.ofFn ![x, y]) = x + y * B := by
  simp [Nat.ofDigits, mul_comm]

-- W1: `k = 2, B = 4` (`4 ∣ 12`, `Odd q = 2 ^ 28 - 1`), `a = 13 = ![1, 3]`, `b = 11 = ![3, 2]`,
-- `a * b = 143 = ![3, 3, 0, 2]`, `max = 13`, `min = 11`, `eq = 0`, distinct nonzero masks
-- (`![1]`, `![2]`) and non-cancelling errors (`1`, `2`), plus nonzero key errors (`1`).
private example :
    let A : Fin 2 → LWECiphertext 1 witQ := fun i => witMulCt 4 ![1] 1 ((![1, 3] : Fin 2 → ℕ) i)
    let B_ct : Fin 2 → LWECiphertext 1 witQ := fun i => witMulCt 4 ![2] 2 ((![3, 2] : Fin 2 → ℕ) i)
    let prod := tfheRadixMul 4 1 1 1 1 28 witMulCBK witMulKSK A B_ct
    let mx := tfheRadixMax 4 1 1 1 1 28 witMulCBK witMulKSK A B_ct
    let mn := tfheRadixMin 4 1 1 1 1 28 witMulCBK witMulKSK A B_ct
    let eq := tfheRadixEq 4 1 1 1 1 28 witMulCBK witMulKSK A B_ct
    (∃ out : Fin 4 → ℕ, (∀ i, out i < 4) ∧
      (∀ i, ZMod.modulusSwitch 8 ((prod.get i).phase (binarySecret witQ ![true])) =
        (out i : ZMod 8)) ∧
      Nat.ofDigits 4 (List.ofFn out) = 143 ∧ out = ![3, 3, 0, 2]) ∧
    (∃ out : Fin 2 → ℕ, (∀ i, out i < 4) ∧
      (∀ i, ZMod.modulusSwitch 8 ((mx.get i).phase (binarySecret witQ ![true])) =
        (out i : ZMod 8)) ∧
      Nat.ofDigits 4 (List.ofFn out) = 13) ∧
    (∃ out : Fin 2 → ℕ, (∀ i, out i < 4) ∧
      (∀ i, ZMod.modulusSwitch 8 ((mn.get i).phase (binarySecret witQ ![true])) =
        (out i : ZMod 8)) ∧
      Nat.ofDigits 4 (List.ofFn out) = 11) ∧
    ZMod.modulusSwitch 8 (eq.phase (binarySecret witQ ![true])) = (0 : ZMod 8) := by
  have ha : ∀ i, (![1, 3] : Fin 2 → ℕ) i < 4 := by decide
  have hb : ∀ i, (![3, 2] : Fin 2 → ℕ) i < 4 := by decide
  have hA := fun i => witMul_enc 4 ![1] 1 (by decide) _ (ha i)
  have hB := fun i => witMul_enc 4 ![2] 2 (by decide) _ (hb i)
  have hmul := tfheRadixMul_decode_correct (k := 2) 4 witBfd 1 1 1 1 28 1 1 1 1
    (fun _ => by decide) ![true] witMulCBK witMulKSK (fun _ => witMul_keys)
    (fun _ => by decide) _ _ _ _ ha hb hA hB
  have hmx := tfheRadixMax_decode_correct (k := 2) 4 witBfd 1 1 1 1 28 1 1 1 1
    (fun _ => by decide) ![true] witMulCBK witMulKSK (fun _ => witMul_keys)
    (fun _ => by decide) _ _ _ _ ha hb hA hB
  have hmn := tfheRadixMin_decode_correct (k := 2) 4 witBfd 1 1 1 1 28 1 1 1 1
    (fun _ => by decide) ![true] witMulCBK witMulKSK (fun _ => witMul_keys)
    (fun _ => by decide) _ _ _ _ ha hb hA hB
  have heq := tfheRadixEq_decode_correct (k := 2) 4 witBfd 1 1 1 1 28 1 1 1 1 (by decide)
    (fun _ => by decide) (fun _ => by decide) ![true] witMulCBK witMulKSK (fun _ => witMul_keys)
    (fun _ => by decide) (fun h => absurd h (by decide)) _ _ _ _ ha hb hA hB
  obtain ⟨op, hplt, hpdec, hpval⟩ := hmul
  rw [ofDigits_two, ofDigits_two] at hpval hmx hmn heq
  refine ⟨⟨op, hplt, hpdec, hpval, Nat.ofDigits_ofFn_inj hplt (by decide)
    (hpval.trans (by decide))⟩, hmx, hmn, heq⟩

-- W2: Non-power-of-two `B = 3, k = 2` (`3 ∣ 12`, `Nat.clog 2 3 = 2`), `a = 5 = ![2, 1]`,
-- `b = 7 = ![1, 2]`, exact `a * b = 35 = ![2, 2, 0, 1]`, plus equality `a = a` decoding to `1`
-- and modular `k`-limb product `5 * 7 mod 9 = 8`.
private example :
    let A : Fin 2 → LWECiphertext 1 witQ := fun i => witMulCt 3 ![1] 1 ((![2, 1] : Fin 2 → ℕ) i)
    let B_ct : Fin 2 → LWECiphertext 1 witQ := fun i => witMulCt 3 ![2] 2 ((![1, 2] : Fin 2 → ℕ) i)
    let prod := tfheRadixMul 3 1 1 1 1 28 witMulCBK witMulKSK A B_ct
    let pmod := tfheRadixMulMod (m := 2) 3 1 1 1 1 28 witMulCBK witMulKSK A B_ct
    let eq := tfheRadixEq 3 1 1 1 1 28 witMulCBK witMulKSK A A
    (∃ out : Fin 4 → ℕ, (∀ i, out i < 3) ∧
      (∀ i, EncryptsLimb 6 ![true] witBfd (prod.get i) (out i)) ∧
      Nat.ofDigits 3 (List.ofFn out) = 35 ∧ out = ![2, 2, 0, 1]) ∧
    (∃ out : Fin 2 → ℕ, (∀ i, out i < 3) ∧ Nat.ofDigits 3 (List.ofFn out) = 8 ∧
      ∀ i, EncryptsLimb 6 ![true] witBfd (pmod.get i) (out i)) ∧
    ZMod.modulusSwitch 6 (eq.phase (binarySecret witQ ![true])) = (1 : ZMod 6) := by
  have ha : ∀ i, (![2, 1] : Fin 2 → ℕ) i < 3 := by decide
  have hb : ∀ i, (![1, 2] : Fin 2 → ℕ) i < 3 := by decide
  have hA := fun i => witMul_enc 3 ![1] 1 (by decide) _ (ha i)
  have hB := fun i => witMul_enc 3 ![2] 2 (by decide) _ (hb i)
  obtain ⟨op, hplt, hpenc, hpval⟩ := tfheRadixMul_correct (k := 2) 3 witBfd 1 1 1 1 28 1 1 1 1
    (fun _ => by decide) ![true] witMulCBK witMulKSK (fun _ => witMul_keys)
    (fun _ => by decide) _ _ _ _ ha hb hA hB
  obtain ⟨om, hmlt, hmenc, hmval, _⟩ := tfheRadixMulMod_correct (k := 2) (m := 2) 3 witBfd
    1 1 1 1 28 1 1 1 1 (fun _ _ => by decide) (fun _ _ => by decide) ![true] witMulCBK witMulKSK
    (fun _ _ => witMul_keys) (fun _ _ => by decide) _ _ _ _ (fun _ => ha) (fun _ => hb)
    (fun _ => hA) (fun _ => hB)
  have heq := tfheRadixEq_decode_correct (k := 2) 3 witBfd 1 1 1 1 28 1 1 1 1 (by decide)
    (fun _ => by decide) (fun _ => by decide) ![true] witMulCBK witMulKSK (fun _ => witMul_keys)
    (fun _ => by decide) (fun h => absurd h (by decide)) _ _ _ _ ha ha hA hA
  rw [ofDigits_two, ofDigits_two] at hpval hmval
  refine ⟨⟨op, hplt, hpenc, hpval, Nat.ofDigits_ofFn_inj hplt (by decide)
    (hpval.trans (by decide))⟩,
    ⟨om, hmlt, hmval, hmenc⟩, by simpa only [↓reduceIte, Nat.cast_one] using heq⟩

-- W3: Boundary `k = 0` (`d = 5`, `q = 4`, invalid keys, universal `ct_b`/`b`), sharp `k = 0`
-- equality decode at `B = 4, q = 15` (`8 ≤ 15` while `2 * 7 * 7 ≮ 15`), and `B = 1, m = 2`
-- `tfheRadixMulLimb_correct` with arbitrary unencrypted inputs (`Nat.clog 2 1 = 0`).
private example (cbk : CircuitBootKey 1 5 4 1 1) (ksk : LWEKeySwitchKey 5 1 4 1)
    (cbk15 : CircuitBootKey 1 5 15 1 1) (ksk15 : LWEKeySwitchKey 5 1 15 1)
    (A1 : Fin 2 → LWECiphertext 1 4) (ct_b : LWECiphertext 1 4) (b : ℕ) :
    (∀ i, EncryptsLimb 8 ![false] (fullDomainPBSNoiseBound 1 5 1 1 0 0 1 1 0 1 1 0 1 1)
      ((tfheRadixSelect (d := 5) 4 1 1 1 1 1 cbk ksk ct_b Fin.elim0 Fin.elim0).get i)
      (if b = 1 then Fin.elim0 i else Fin.elim0 i)) ∧
    EncryptsLimb 2 ![false] 0
      (tfheRadixEq (d := 5) 1 1 1 1 1 1 cbk ksk Fin.elim0 Fin.elim0) 1 ∧
    ZMod.modulusSwitch 8
      ((tfheRadixEq (d := 5) 4 1 1 1 1 1 cbk15 ksk15 Fin.elim0 Fin.elim0).phase
        (binarySecret 15 ![false])) = (1 : ZMod 8) ∧
    (∃ out : Fin 0 → ℕ, Nat.ofDigits 4 (List.ofFn out) = 0 ∧
      ∀ i, EncryptsLimb 8 ![false] (fullDomainPBSNoiseBound 1 5 1 1 0 0 1 1 0 1 1 0 1 1)
        ((tfheRadixMul 4 1 1 1 1 1 cbk ksk Fin.elim0 Fin.elim0).get i) (out i)) ∧
    (∃ out : Fin 2 → ℕ, (∀ i, out i < 4) ∧ Nat.ofDigits 4 (List.ofFn out) = 0 ∧
      ∀ i, EncryptsLimb 8 ![false] (fullDomainPBSNoiseBound 1 5 1 1 0 0 1 1 0 1 1 0 1 1)
        ((tfheRadixMulMod (m := 2) 4 1 1 1 1 1 cbk ksk Fin.elim0 Fin.elim0).get i) (out i)) ∧
    (∃ out : Fin 2 → ℕ, (∀ i, out i < 1) ∧ Nat.ofDigits 1 (List.ofFn out) = 0 ∧
      ∀ i, EncryptsLimb 2 ![false] (fullDomainPBSNoiseBound 1 5 1 1 0 0 1 1 0 1 1 0 1 1)
        ((tfheRadixMulLimb (d := 5) 1 1 1 1 1 1 cbk ksk A1 ct_b).get i) (out i)) := by
  have hvac : ∀ {P : Prop}, 0 ≠ 0 → P := fun h => absurd rfl h
  have hB1 : ∀ {P : Prop}, 2 ≤ 1 → P := fun h => absurd h (by decide)
  have hsel := tfheRadixSelect_correct (k := 0) (d := 5) 4 0 0 1 1 1 1 1 0 0 0 0 hvac ![false]
    cbk ksk hvac hvac ct_b Fin.elim0 Fin.elim0 b Fin.elim0 Fin.elim0 hvac (fun i => i.elim0)
    (fun i => i.elim0) hvac (fun i => i.elim0) (fun i => i.elim0)
  have heq := tfheRadixEq_correct (k := 0) (d := 5) 1 0 1 1 1 1 1 0 0 0 0 (by decide) hvac hvac
    ![false] cbk ksk hvac hvac Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have heq15 := tfheRadixEq_decode_correct (k := 0) (d := 5) 4 0 1 1 1 1 1 0 0 0 0 (by decide)
    hvac hvac ![false] cbk15 ksk15 hvac hvac (fun _ => by decide) Fin.elim0 Fin.elim0 Fin.elim0
    Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨om, _, hmenc, hmval⟩ := tfheRadixMul_correct (k := 0) (d := 5) 4 0 1 1 1 1 1 0 0 0 0
    hvac ![false] cbk ksk hvac hvac Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨oz, hzlt, hzenc, _, hzeq⟩ := tfheRadixMulMod_correct (k := 0) (m := 2) (d := 5)
    4 0 1 1 1 1 1 0 0 0 0 (fun _ _ => by decide) (fun _ => hvac) ![false] cbk ksk (fun _ => hvac)
    (fun _ => hvac) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ i => i.elim0)
    (fun _ i => i.elim0) (fun _ i => i.elim0) (fun _ i => i.elim0)
  obtain ⟨o1, h1lt, h1enc, h1val⟩ := tfheRadixMulLimb_correct (m := 2) (d := 5)
    1 0 1 1 1 1 1 0 0 0 0 (fun _ => hB1) ![false] cbk ksk (fun _ => hB1) (fun _ => hB1)
    A1 ct_b (fun _ => 0) 0 (fun _ => by decide) (fun _ => by decide) (fun h => hB1 h)
    (fun _ => hB1)
  exact ⟨hsel, by simpa using heq, by simpa using heq15, ⟨om, hmval, hmenc⟩,
    ⟨oz, hzlt, hzeq (by decide), hzenc⟩, ⟨o1, h1lt, h1val, h1enc⟩⟩

end Cslib.Crypto.RLWE.TFHE
