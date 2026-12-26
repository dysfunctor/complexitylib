/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Tails for TFHE Radix Arithmetic

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith`, defining probabilistic
decoding-error games, tail union bounds, independent sub-Gaussian specializations, and exact `= 1`
noise-shift failure sharpness for `k`-limb radix-`B` TFHE addition (`tfheRadixAdd`), subtraction
(`tfheRadixSub`), and strict comparison (`tfheRadixLt`) (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [Hoeffding1963], [Vershynin2018]):

1. **Operation decoding-error games (`tfheRadixAddDecodeErrorGame`, `tfheRadixSubDecodeErrorGame`,
   `tfheRadixLtDecodeErrorGame`)**:
   samples binary LWE secret `s_in`, integer RLWE secret `S`, independent per-limb masks and error
   vectors `(a_A, e_A)` and `(a_B, e_B)`, carry-in ciphertext `ct_cin`, circuit-bootstrapping key
   `cbk` via `circuitBootKeyLaw`, and key-switching key `ksk` via `lweKskLaw` when `k ≠ 0`. At
   `k = 0`, no RLWE secret, operand limbs, or bootstrapping/key-switching keys are sampled.
2. **Union bounds and independent sub-Gaussian specializations**: bounds failure probability by the
   sum of the active tail charges (guarding `k = 0` sharply on every unused key, secret, operand,
   margin, and divisibility hypothesis, and deriving the `k ≠ 0` decoding budget from `hBd` and
   `hflat_margin`), reusing `toOuterMeasure_circuitBootKeyLaw_bind_le`,
   `toOuterMeasure_lweKskLaw_bind_le`, `ThresholdFHE.toOuterMeasure_bind_tail_le`, and
   `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp`; specializes operand, bootstrapping, PFKS, and
   key-switching error laws to independent coordinate-product sub-Gaussian laws with zero-proxy
   `σ_* : ℝ≥0`.
3. **Exact `= 1` unit-limb shift failure sharpness**: because carry-buffered radix encoding uses
   step size `q / (2 * B)`, shifting the carry-in error law (for `tfheRadixAdd` at `cin = 0`, for
   every `k` including `k = 0`) or limb `0` of `aErrLaw` (for `tfheRadixSub` and `tfheRadixLt` with
   `k ≠ 0` and `a 0 + 1 < B`) by `((q / (2 * B) : ℕ) : ℤ)` increments the encoded value by exactly
   `1` with zero extra rounding noise, forcing decoding failure probability `1`.

## Scope

* All upper bounds feed the deterministic worst-case guarantees of `tfheRadixAdd_decode_correct`,
  `tfheRadixSub_correct`, and `tfheRadixLt_correct`: randomness across secrets, masks, input
  errors, `cbk`, and `ksk` is independent conditional on `(s_in, S)`.
* Because `tfheRadixAdd`, `tfheRadixSub`, and `tfheRadixLt` use `fullDomainPBS`, `[NeZero d]` is
  required throughout, and `Odd q` is guarded by `k ≠ 0 →` (`[NeZero q]` stays on the games for
  uniform mask sampling).
* At `k ≠ 0`, the decoding budget for `ZMod.modulusSwitch (2 * B)` is derived internally from
  `[NeZero d]`, `hBd : B ∣ d`, and `hflat_margin` (and for `Sub`/`Lt` shift sharpness with
  `2 ≤ B`, `hmargin` is likewise derived from `hq_odd`, `hBd`, and `hflat_margin`).
* At `k = 0`:
  * `tfheRadixAddDecodeErrorGame` evaluates only the carry-in ciphertext, so `hBd`, `hq_odd`,
    `hq_*`, `hmargin`, `hflat_margin`, `hcin_lt`, `hsIn`, `hS`, `hA`, `hB_err`, `hbk`, `hpm`,
    `hpb`, and `hks` are all guarded by `k ≠ 0 →` (keeping `hcin` and the `k = 0` carry-in budget
    `2 * (2 * B * B_c + cin * (q % (2 * B))) < q` active; the shift theorem drops `hk` and `hB`,
    needing only `k = 0 → 2 * (2 * B * B_c + q % (2 * B)) < q` and `hcin_supp`).
  * `tfheRadixSubDecodeErrorGame` evaluates only `lweConst (2 * B) q 1`, so every key/secret/error
    hypothesis is guarded by `k ≠ 0 →` (keeping `k = 0 → 1 ≤ B` and the exact `k = 0 → 2 * B ≤ q`
    condition).
  * `tfheRadixLtDecodeErrorGame` evaluates only `0`, so every hypothesis drops at `k = 0` and the
    failure probability is `≤ 0`.
* **Zero-proxy convention.** Sub-Gaussian theorems impose no positivity hypothesis on variance
  proxies `σ_* : ℝ≥0`; at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, reducing the per-coord
  tail to `2 * exp 0 = 2`.
* All game definitions are `noncomputable`. Runtime certificates, variance-based noise bounds, and
  computational or circular security assumptions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheRadixAddDecodeErrorGame`: decoding-error game for `tfheRadixAdd`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixSubDecodeErrorGame`: decoding-error game for `tfheRadixSub`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixLtDecodeErrorGame`: decoding-error game for `tfheRadixLt`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixAddDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixAddDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixAddDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` carry-in shift failure for `tfheRadixAdd`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixSubDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixSubDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixSubDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` limb-`0` shift failure for `tfheRadixSub`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixLtDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixLtDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixLtDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` limb-`0` shift failure for `tfheRadixLt`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Radix Decoding-Error Games -/

/-- Probabilistic decoding-error game for `tfheRadixAdd`: returns `true` iff any output limb or
the carry-out fails to match the canonical base-`B` digits of
`Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b) + cin` under
`ZMod.modulusSwitch (2 * B)`. At `k = 0`, samples only `(s_in, ct_cin)`. -/
@[expose] noncomputable def tfheRadixAddDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ)) (cinErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (cin : ℕ) : Game :=
  let ctCinLaw (s_in : Fin n → Bool) : PMF (LWECiphertext n q) := do
    let a_c ← PMF.uniformOfFintype (Fin n → ZMod q)
    let e_c ← cinErrLaw
    pure (lweEncrypt (binarySecret q s_in) a_c
      (((cin * (q / (2 * B)) : ℕ) : ZMod q) + (e_c : ZMod q)))
  if k = 0 then do
    let s_in ← sInLaw
    let ct_cin ← ctCinLaw s_in
    pure (decide (ZMod.modulusSwitch (2 * B) (ct_cin.phase (binarySecret q s_in)) ≠
      (cin : ZMod (2 * B))))
  else do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_B ← bErrLaw
    let ct_cin ← ctCinLaw s_in
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
        Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    let N := Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b) + cin
    let res := tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a) (mk a_B e_B b)
      ct_cin
    pure (decide (¬ ((∀ i : Fin k,
        ZMod.modulusSwitch (2 * B) ((res.1 i).phase (binarySecret q s_in)) =
          (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
      ZMod.modulusSwitch (2 * B) (res.2.phase (binarySecret q s_in)) =
        ((N / B ^ k : ℕ) : ZMod (2 * B)))))

/-- Probabilistic decoding-error game for `tfheRadixSub`: returns `true` iff any difference limb or
the carry-out fails to match the canonical base-`B` digits of
`Nat.ofDigits B (List.ofFn a) + B ^ k - Nat.ofDigits B (List.ofFn b)` under
`ZMod.modulusSwitch (2 * B)`. At `k = 0`, evaluates `lweConst (2 * B) q 1` with no sampling. -/
@[expose] noncomputable def tfheRadixSubDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) : Game :=
  if k = 0 then
    pure (decide (ZMod.modulusSwitch (2 * B) ((1 * (q / (2 * B)) : ℕ) : ZMod q) ≠
      (1 : ZMod (2 * B))))
  else do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_B ← bErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
        Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    let N := Nat.ofDigits B (List.ofFn a) + B ^ k - Nat.ofDigits B (List.ofFn b)
    let res := tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a) (mk a_B e_B b)
    pure (decide (¬ ((∀ i : Fin k,
        ZMod.modulusSwitch (2 * B) ((res.1 i).phase (binarySecret q s_in)) =
          (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
      ZMod.modulusSwitch (2 * B) (res.2.phase (binarySecret q s_in)) =
        ((N / B ^ k : ℕ) : ZMod (2 * B)))))

/-- Probabilistic decoding-error game for `tfheRadixLt`: returns `true` iff
`ZMod.modulusSwitch (2 * B)` fails to recover
`if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn b) then 1 else 0`.
At `k = 0`, returns `pure false` with no sampling. -/
@[expose] noncomputable def tfheRadixLtDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) : Game :=
  if k = 0 then pure false
  else do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_B ← bErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
        Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    let bit := if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn b) then 1 else 0
    let ct_lt := tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a) (mk a_B e_B b)
    pure (decide (ZMod.modulusSwitch (2 * B) (ct_lt.phase (binarySecret q s_in)) ≠
      (bit : ZMod (2 * B))))

/-! ### 2. Shared Algebraic and Outer-Measure Helpers -/

private theorem eq_div_mod_of_ofDigits_add {B k : ℕ} {s : Fin k → ℕ}
    {cout N : ℕ} (hs : ∀ i, s i < B) (hval : Nat.ofDigits B (List.ofFn s) + cout * B ^ k = N) :
    (∀ i : Fin k, s i = (N / B ^ i.val) % B) ∧ cout = N / B ^ k := by
  cases k with
  | zero => exact ⟨fun i => i.elim0, by simpa using hval⟩
  | succ k =>
    have hBpos : 0 < B := Nat.zero_lt_of_lt (hs ⟨0, Nat.succ_pos k⟩)
    have hlt : Nat.ofDigits B (List.ofFn s) < B ^ (k + 1) := Nat.ofDigits_ofFn_lt s hs
    have hq : cout = N / B ^ (k + 1) := by
      rw [← hval, Nat.add_mul_div_right _ _ (pow_pos hBpos (k + 1)), Nat.div_eq_of_lt hlt, zero_add]
    have hr : Nat.ofDigits B (List.ofFn s) = N % B ^ (k + 1) := by
      rw [← hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    refine ⟨fun i => ?_, hq⟩
    obtain ⟨t, ht⟩ := pow_dvd_pow B (Nat.succ_le_of_lt i.isLt)
    have hN_eq : N = N % B ^ (k + 1) + B ^ i.val * (B * (t * (N / B ^ (k + 1)))) := by
      calc N = N % B ^ (k + 1) + B ^ (k + 1) * (N / B ^ (k + 1)) :=
            (Nat.mod_add_div N (B ^ (k + 1))).symm
        _ = N % B ^ (k + 1) + B ^ (i.val + 1) * t * (N / B ^ (k + 1)) := by rw [ht]
        _ = N % B ^ (k + 1) + B ^ i.val * (B * (t * (N / B ^ (k + 1)))) := by
            rw [pow_succ]
            ring
    have hd : N / B ^ i.val % B = (N % B ^ (k + 1)) / B ^ i.val % B := by
      conv_lhs => rw [hN_eq]
      rw [Nat.add_mul_div_left _ _ (pow_pos hBpos i.val), Nat.add_mul_mod_self_left]
    rw [hd, ← hr, Nat.ofDigits_ofFn_div_mod s hs i]

private theorem margin_of_flat_margin {n d q ℓ_br ℓ_ks ℓ_pf : ℕ}
    {B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ}
    (hB2 : 2 ≤ B) (hq_odd : Odd q) (hBd : B ∣ d)
    (hflat :
      2 * (2 * d * (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B)) :
    d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q := by
  have hmul_eq : B * (d / B) = d := Nat.mul_div_cancel' hBd
  have hq_mod_odd : q % (2 * B) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd q (dvd_mul_right 2 B)]
    exact Nat.odd_iff.mp hq_odd
  have hq_mod_pos : 1 ≤ q % (2 * B) := by omega
  have hq4_le : q % 4 ≤ 2 * (2 * B - 1) * (q % (2 * B)) := by
    have h1 : 3 ≤ 2 * B - 1 := by omega
    have h2 : 6 ≤ 2 * (2 * B - 1) * (q % (2 * B)) :=
      (by decide : 6 ≤ 2 * 3 * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hq_mod_pos)
    omega
  have hpbs_le : pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks ≤
      B * (2 * B_in + fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf
        B_pf b_out ℓ_out) := by
    have h1 : pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks ≤
        fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out
          ℓ_out := Nat.le_add_left _ _
    have h2 : fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out
          ℓ_out ≤ 2 * B_in + fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf
          ℓ_pf B_pf b_out ℓ_out := Nat.le_add_left _ _
    exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hmul_lt := Nat.mul_lt_mul_of_pos_left hflat (by omega : 0 < B)
  have hlhs_le : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) ≤ B * (2 * (2 * d * (2 * B_in +
        fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
          b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) + q * (1 + W)) := by
    calc d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) + q * (1 + W)
        ≤ d * (4 * (B * (2 * B_in +
            fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
              b_out ℓ_out)) + 2 * (2 * B - 1) * (q % (2 * B))) + B * (q * (1 + W)) :=
          Nat.add_le_add (Nat.mul_le_mul_left d (Nat.add_le_add (Nat.mul_le_mul_left 4 hpbs_le)
            hq4_le)) (Nat.le_mul_of_pos_left (q * (1 + W)) (Nat.lt_of_lt_of_le (by decide : 0 < 2)
              hB2))
      _ = B * (2 * (2 * d * (2 * B_in +
            fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
              b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) + q * (1 + W)) := by
          have hd_rhs : 2 * (2 * B - 1) * (q % (2 * B)) * d =
              B * (2 * ((2 * B - 1) * (d / B) * (q % (2 * B)))) := by
            calc 2 * (2 * B - 1) * (q % (2 * B)) * d
                = 2 * (2 * B - 1) * (q % (2 * B)) * (B * (d / B)) := by rw [hmul_eq]
              _ = B * (2 * ((2 * B - 1) * (d / B) * (q % (2 * B)))) := by ring
          linarith
  have hrhs_eq : B * (q * (d / B)) = d * q := by
    calc B * (q * (d / B)) = B * (d / B) * q := by ring
      _ = d * q := by rw [hmul_eq]
  exact lt_of_le_of_lt hlhs_le (hrhs_eq ▸ hmul_lt)

private theorem modulusSwitch_of_lweEncrypt {n q B B_err v : ℕ} {s_in : Fin n → Bool}
    {a : Fin n → ZMod q} {e : ℤ} (he : |e| ≤ (B_err : ℤ))
    (hbd : 2 * (2 * B * B_err + v * (q % (2 * B))) < q) :
    ZMod.modulusSwitch (2 * B)
      ((lweEncrypt (binarySecret q s_in) a
        (((v * (q / (2 * B)) : ℕ) : ZMod q) + (e : ZMod q))).phase (binarySecret q s_in)) =
      (v : ZMod (2 * B)) := by
  rw [phase_lweEncrypt]
  have hcast : (((v * (q / (2 * B)) : ℕ) : ZMod q) + (e : ZMod q)) =
      ((((q / (2 * B) : ℕ) : ℤ) * (v : ℤ) + e : ℤ) : ZMod q) := by
    simp only [Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hcast]
  simpa only [Int.cast_natCast] using
    ZMod.modulusSwitch_scale_add_eq (M := (v : ℤ)) (B_M := v) (B_e := B_err)
      (by simp only [Int.abs_natCast, le_refl]) he
      (by simpa only [mul_comm v (q % (2 * B))] using hbd)

private theorem lt_two_mul_of_lt {B x : ℕ} (hx : x < B) : x < 2 * B :=
  lt_of_lt_of_le hx (Nat.le_mul_of_pos_left B two_pos)

private theorem zmod_natCast_ne_of_lt {M x y : ℕ} (hx : x < M) (hy : y < M) (hne : x ≠ y) :
    (x : ZMod M) ≠ (y : ZMod M) := fun h => by
  have hval := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval
  exact hne hval

private theorem not_radixDecode_of_ne_lt {B k N N' : ℕ} {s' : Fin k → ℕ} {cout' : ℕ}
    (hs' : ∀ i, s' i < B) (hcout' : cout' < 2)
    (hval' : Nat.ofDigits B (List.ofFn s') + cout' * B ^ k = N')
    (hN_lt : N / B ^ k < 2 * B) (hN : N' ≠ N) (hB : 1 ≤ B) :
    ¬ ((∀ i : Fin k, (s' i : ZMod (2 * B)) = (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
      (cout' : ZMod (2 * B)) = ((N / B ^ k : ℕ) : ZMod (2 * B))) := fun ⟨hs, hc⟩ => by
  have hBpos : 0 < B := hB
  have hrec : ∀ i : Fin k, s' i = (N / B ^ i.val) % B := fun i => by
    by_contra hne
    exact zmod_natCast_ne_of_lt (lt_two_mul_of_lt (hs' i))
      (lt_two_mul_of_lt (Nat.mod_lt (N / B ^ i.val) hBpos)) hne (hs i)
  have hceq : cout' = N / B ^ k := by
    by_contra hne
    exact zmod_natCast_ne_of_lt (by omega) hN_lt hne hc
  obtain ⟨t, ht, ht_val⟩ := Nat.exists_ofDigits_ofFn (Nat.mod_lt N (pow_pos hBpos k))
  have ht_eq := (eq_div_mod_of_ofDigits_add ht (by rw [ht_val, Nat.mod_add_div'])).1
  have hs'_eq_t : s' = t := funext fun i => (hrec i).trans (ht_eq i).symm
  apply hN
  rw [← hval', hs'_eq_t, ht_val, hceq]
  exact Nat.mod_add_div' N (B ^ k)

private theorem ofDigits_update_zero_succ {B k : ℕ} (hk : k ≠ 0) (a : Fin k → ℕ) :
    Nat.ofDigits B (List.ofFn (Function.update a ⟨0, Nat.pos_of_ne_zero hk⟩
      (a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1))) = Nat.ofDigits B (List.ofFn a) + 1 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k =>
    rw [Nat.ofDigits_ofFn_succ B, Nat.ofDigits_ofFn_succ B]
    have htail : (fun i : Fin k => Function.update a ⟨0, Nat.succ_pos k⟩
        (a ⟨0, Nat.succ_pos k⟩ + 1) i.succ) = fun i => a i.succ :=
      funext fun i =>
        Function.update_of_ne (show i.succ ≠ ⟨0, Nat.succ_pos k⟩ from Fin.succ_ne_zero i) _ _
    rw [htail]
    change (a 0 + 1) + _ = a 0 + _ + 1
    omega

private theorem toOuterMeasure_vecErrLaw_subgaussian_le {k : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin k → PMF Ω) (σ : ℝ≥0) (B_in : ℕ)
    (hsub : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ i).toMeasure) :
    ((PMF.pi μ).map fun ω i => val (ω i)).toOuterMeasure
        {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤
      Real.toNNReal ((k : ℝ) * (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) :=
  (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B_in hsub
    (fun ω i => val (ω i)) {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
    fun _ hω hall => hω hall).trans_eq (by simp only [Fintype.card_fin])

private theorem toOuterMeasure_radixPairErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero q] (B b_br b_ks b_pf W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (ctCinLaw : (Fin n → Bool) → PMF (LWECiphertext n q))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ)
    (badA badB : Set (Fin k → ℤ)) (badCin : (Fin n → Bool) → Set (LWECiphertext n q))
    (δ_sIn δ_S δ_A δ_B δ_c δ_bk δ_pm δ_pb δ_ksk : ℝ≥0) (ev : Set Bool)
    (fail : (Fin n → Bool) → (Fin k → LWECiphertext n q) → (Fin k → LWECiphertext n q) →
      LWECiphertext n q → CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → Bool)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : aErrLaw.toOuterMeasure badA ≤ δ_A)
    (hB : bErrLaw.toOuterMeasure badB ≤ δ_B)
    (hc : ∀ s_in, BitString.weight s_in ≤ W → (ctCinLaw s_in).toOuterMeasure (badCin s_in) ≤ δ_c)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_A e_A a_B e_B ct_cin cbk ksk,
      BitString.weight s_in ≤ W → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
      e_A ∉ badA → e_B ∉ badB → ct_cin ∉ badCin s_in →
      (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_ks) →
      let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :=
        fun i => lweEncrypt (binarySecret q s_in) (av i)
          (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
      fail s_in (mk a_A e_A a) (mk a_B e_B b) ct_cin cbk ksk ∉ ev) :
    (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw
      let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_B ← bErrLaw
      let ct_cin ← ctCinLaw s_in
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
          Fin k → LWECiphertext n q := fun i =>
        lweEncrypt (binarySecret q s_in) (av i)
          (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
      pure (fail s_in (mk a_A e_A a) (mk a_B e_B b) ct_cin cbk ksk)).toOuterMeasure ev ≤
      ↑(δ_sIn + δ_S + δ_A + δ_B + δ_c + δ_bk + δ_pm + δ_pb + δ_ksk) := by
  have hcompl : ∀ {α : Type} (E : Set α), {x | ¬ x ∉ E} = E := fun E => by
    ext x
    simp
  have hnn : ∀ {x y : ℝ≥0}, x = y → (x : ℝ≥0∞) = (y : ℝ≥0∞) := fun h => congrArg _ h
  simp only [pmf_norm]
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le
    (err := δ_S + δ_A + δ_B + δ_c + δ_bk + δ_pm + δ_pb + δ_ksk)
    sInLaw _ (fun s => BitString.weight s ≤ W) ev hsIn fun s_in hW => ?_).trans_eq
    (hnn (by ring))
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le
    (err := δ_A + δ_B + δ_c + δ_bk + δ_pm + δ_pb + δ_ksk)
    sRLWELaw _ (fun S => ∀ r, |S.coeffs r| ≤ (B_S : ℤ)) ev hS fun S hS' => ?_).trans_eq
    (hnn (by ring))
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_A => ?_
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le
    (err := δ_B + δ_c + δ_bk + δ_pm + δ_pb + δ_ksk)
    aErrLaw _ (· ∉ badA) ev (by rwa [hcompl]) fun e_A he_A => ?_).trans_eq
    (hnn (by ring))
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_B => ?_
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le
    (err := δ_c + δ_bk + δ_pm + δ_pb + δ_ksk)
    bErrLaw _ (· ∉ badB) ev (by rwa [hcompl]) fun e_B he_B => ?_).trans_eq
    (hnn (by ring))
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le
    (δ := δ_c) (err := δ_bk + δ_pm + δ_pb + δ_ksk)
    (ctCinLaw s_in) _ (· ∉ badCin s_in) ev (by
      rw [hcompl]
      exact hc s_in hW)
    fun ct_cin hct_cin => ?_).trans_eq (hnn (by ring))
  refine toOuterMeasure_circuitBootKeyLaw_bind_le b_br b_pf B_br B_pf (castPoly S) s_in bkErrLaw
    pfksMaskErrLaw pfksBodyErrLaw δ_bk δ_pm δ_pb δ_ksk ev _ hbk hpm hpb fun cbk hcbk => ?_
  refine toOuterMeasure_lweKskLaw_bind_le b_ks B_ks (binarySecret q s_in) (castPoly S).coeffs
    kskErrLaw δ_ksk ev _ hks fun ksk hksk => ?_
  have hnot := hgood s_in S a_A e_A a_B e_B ct_cin cbk ksk hW hS' he_A he_B hct_cin hcbk hksk
  simp only [PMF.toOuterMeasure_pure_apply, hnot, ↓reduceIte, le_rfl]

private theorem toOuterMeasure_radixPairNoCin_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero q] (B b_br b_ks b_pf W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (badA badB : Set (Fin k → ℤ))
    (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0) (ev : Set Bool)
    (fail : (Fin n → Bool) → (Fin k → LWECiphertext n q) → (Fin k → LWECiphertext n q) →
      CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → Bool)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : aErrLaw.toOuterMeasure badA ≤ δ_A)
    (hB : bErrLaw.toOuterMeasure badB ≤ δ_B)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_A e_A a_B e_B cbk ksk,
      BitString.weight s_in ≤ W → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
      e_A ∉ badA → e_B ∉ badB →
      (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_ks) →
      let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :=
        fun i => lweEncrypt (binarySecret q s_in) (av i)
          (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
      fail s_in (mk a_A e_A a) (mk a_B e_B b) cbk ksk ∉ ev) :
    (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw
      let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_B ← bErrLaw
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
          Fin k → LWECiphertext n q := fun i =>
        lweEncrypt (binarySecret q s_in) (av i)
          (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
      pure (fail s_in (mk a_A e_A a) (mk a_B e_B b) cbk ksk)).toOuterMeasure ev ≤
      ↑(δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk) := by
  have h := toOuterMeasure_radixPairErrorGame_le (q := q) (k := k) B b_br b_ks b_pf W B_S
    B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw
    (fun _ => PMF.pure (lweConst (2 * B) q 1)) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
    a b badA badB (fun _ => ∅) δ_sIn δ_S δ_A δ_B 0 δ_bk δ_pm δ_pb δ_ksk ev
    (fun s_in A B_ct _ cbk ksk => fail s_in A B_ct cbk ksk)
    hsIn hS hA hB
    (fun _ _ => by simp only [PMF.toOuterMeasure_pure_apply, Set.mem_empty_iff_false,
      ↓reduceIte, ENNReal.coe_zero, le_rfl])
    hbk hpm hpb hks (fun s_in S a_A e_A a_B e_B _ cbk ksk hW hS' he_A he_B _ hcbk hksk =>
      hgood s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B hcbk hksk)
  have hsum : δ_sIn + δ_S + δ_A + δ_B + 0 + δ_bk + δ_pm + δ_pb + δ_ksk =
      δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by ring
  simpa only [pmf_norm, hsum] using h

private abbrev radixPairDecodeBad {n q k : ℕ} (B N : ℕ) (s_in : Fin n → Bool)
    (res : (Fin k → LWECiphertext n q) × LWECiphertext n q) : Bool :=
  decide (¬ ((∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.1 i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
    ZMod.modulusSwitch (2 * B) (res.2.phase (binarySecret q s_in)) =
      ((N / B ^ k : ℕ) : ZMod (2 * B))))

private abbrev tfheRadixSubFail {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (a b : Fin k → ℕ) (s_in : Fin n → Bool)
    (A B_ct : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) : Bool :=
  radixPairDecodeBad B (Nat.ofDigits B (List.ofFn a) + B ^ k - Nat.ofDigits B (List.ofFn b)) s_in
    (tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct)

private abbrev tfheRadixLtBad {n q k : ℕ} (B : ℕ) (a b : Fin k → ℕ) (s_in : Fin n → Bool)
    (ct_lt : LWECiphertext n q) : Bool :=
  decide (ZMod.modulusSwitch (2 * B) (ct_lt.phase (binarySecret q s_in)) ≠
    if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn b) then 1 else 0)

private theorem toOuterMeasure_ctCinLaw_le {n q : ℕ} [NeZero q] (B B_c v v' : ℕ)
    (s_in : Fin n → Bool) (cinErrLaw : PMF ℤ) (f : ℤ → ℤ) (δ_c : ℝ≥0)
    (hcin : cinErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_c : ℤ)} ≤ δ_c)
    (henc : ∀ a_c e, |e| ≤ (B_c : ℤ) → EncryptsLimb (2 * B) s_in B_c
      (lweEncrypt (binarySecret q s_in) a_c
        (((v * (q / (2 * B)) : ℕ) : ZMod q) + ((f e : ℤ) : ZMod q))) v') :
    (do
      let a_c ← PMF.uniformOfFintype (Fin n → ZMod q)
      let e_c ← cinErrLaw.map f
      pure (lweEncrypt (binarySecret q s_in) a_c
        (((v * (q / (2 * B)) : ℕ) : ZMod q) + (e_c : ZMod q)))).toOuterMeasure
      {ct | ¬ EncryptsLimb (2 * B) s_in B_c ct v'} ≤ (δ_c : ℝ≥0∞) := by
  simp only [pmf_norm]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_c => ?_
  exact (ThresholdFHE.toOuterMeasure_bind_tail_le (err := 0) cinErrLaw _
    (fun e => |e| ≤ (B_c : ℤ)) {ct | ¬ EncryptsLimb (2 * B) s_in B_c ct v'} hcin
    fun e he => by
      rw [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
        ite_eq_right (not_not.mpr (henc a_c e he))]
      exact zero_le).trans_eq (by simp)

private theorem radixSubgaussian_tails {n d ℓ_br ℓ_ks ℓ_pf k : ℕ}
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B_in B_br B_pf B_ks : ℕ)
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure) :
    let δ_in := Real.toNNReal ((k : ℝ) *
      (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
    let δ_bk := Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
      (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
    let δ_pm := Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
      (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2))))
    let δ_pb := Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
      (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2))))
    let δ_ks := Real.toNNReal ((d * ℓ_ks : ℝ) *
      (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
    (k ≠ 0 → ((PMF.pi μ_A).map fun ω i => val_in (ω i)).toOuterMeasure
        {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_in) ∧
    (k ≠ 0 → ((PMF.pi μ_B).map fun ω i => val_in (ω i)).toOuterMeasure
        {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_in) ∧
    (k ≠ 0 → (bkErrLawOfCoeff val_bk μ_bk).toOuterMeasure
        {err | ¬ ∀ i j r,
          |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk) ∧
    (k ≠ 0 → (pfksErrLawOfCoeff val_pm μ_pm).toOuterMeasure
        {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
          ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm) ∧
    (k ≠ 0 → (pfksErrLawOfCoeff val_pb μ_pb).toOuterMeasure
        {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
          ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb) ∧
    (k ≠ 0 → ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))).toOuterMeasure
        {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ks) :=
  ⟨fun hk => toOuterMeasure_vecErrLaw_subgaussian_le val_in μ_A σ_in B_in (hsub_A hk),
   fun hk => toOuterMeasure_vecErrLaw_subgaussian_le val_in μ_B σ_in B_in (hsub_B hk),
   fun hk => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_br (hsub_bk hk),
   fun hk => pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm B_pf (hsub_pm hk),
   fun hk => pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb B_pf (hsub_pb hk),
   fun hk => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_ks (hsub_ks hk)⟩

private theorem validFDPBSKeys_of_parts {n d q ℓ_br ℓ_ks ℓ_pf : ℕ}
    {b_br b_ks b_pf b_out ℓ_out W B_br B_S B_ks B_pf : ℕ} {s_in : Fin n → Bool}
    {S : Negacyclic ℤ d} {cbk : CircuitBootKey n d q ℓ_br ℓ_pf}
    {ksk : LWEKeySwitchKey d n q ℓ_ks}
    (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hW : BitString.weight s_in ≤ W) (hS' : ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hcbk : ∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
      (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
      IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
      (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
      (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
      (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf))
    (hksk : ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
      ∀ j r, |e_ksk j r| ≤ B_ks)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q) :
    ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk :=
  let ⟨e0, e1, em0, em1, eb0, eb1, hcb, h0, h1, hm0, hb0, hm1, hb1⟩ := hcbk
  let ⟨ek, hkk, hek⟩ := hksk
  ⟨hq_odd, hq_br, hq_ks, hq_pf, hq_out,
    ⟨S, e0, e1, em0, em1, eb0, eb1, ek, hS', hcb, h0, h1, hm0, hb0, hm1, hb1, hkk, hek⟩,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
      (Nat.add_le_add_left hW 1)) _) hmargin⟩

private theorem encryptsLimb_of_lweEncrypt {n q B B_err v : ℕ} {s_in : Fin n → Bool}
    {a : Fin n → ZMod q} {e : ℤ} (hv : v < 2 * B) (he : |e| ≤ (B_err : ℤ)) :
    EncryptsLimb (2 * B) s_in B_err
      (lweEncrypt (binarySecret q s_in) a (((v * (q / (2 * B)) : ℕ) : ZMod q) + (e : ZMod q)))
      v := by
  refine ⟨hv, e, ?_, he⟩
  rw [phase_lweEncrypt]
  simp only [Int.cast_natCast]

private theorem encryptsLimb_of_lweEncrypt_shift {n q B B_err v : ℕ} {s_in : Fin n → Bool}
    {a : Fin n → ZMod q} {e₀ : ℤ} (hv : v + 1 < 2 * B) (he : |e₀| ≤ (B_err : ℤ)) :
    EncryptsLimb (2 * B) s_in B_err
      (lweEncrypt (binarySecret q s_in) a
        (((v * (q / (2 * B)) : ℕ) : ZMod q) +
          ((e₀ + ((q / (2 * B) : ℕ) : ℤ) : ℤ) : ZMod q)))
      (v + 1) := by
  refine ⟨hv, e₀, ?_, he⟩
  rw [phase_lweEncrypt]
  set step := q / (2 * B)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

private theorem encryptsLimb_update_shift {n q B B_err k : ℕ} (hk : k ≠ 0)
    {s_in : Fin n → Bool} {a_A : Fin k → Fin n → ZMod q} {e₀ : Fin k → ℤ} {a : Fin k → ℕ}
    (ha_lt : ∀ i, a i < B) (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (he₀ : ∀ i, |e₀ i| ≤ (B_err : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    ∀ i, EncryptsLimb (2 * B) s_in B_err
      (lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) +
          (Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ)) i : ZMod q)))
      (Function.update a i0 (a i0 + 1) i) := by
  intro i0 i
  by_cases hi : i = i0
  · subst hi
    simp only [Function.update_self]
    exact encryptsLimb_of_lweEncrypt_shift
      (lt_two_mul_of_lt (by simpa only [i0] using ha0)) (he₀ i0)
  · simp only [Function.update_of_ne hi]
    exact encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (ha_lt i)) (he₀ i)

private theorem succProbability_radixPairErrorGame_shift_eq_one {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero q] (hk : k ≠ 0) (B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ)
    (fail : (Fin n → Bool) → (Fin k → LWECiphertext n q) → (Fin k → LWECiphertext n q) →
      CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → Bool)
    (ha_lt : ∀ i, a i < B) (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ))
    (hgood :
      let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      let a' : Fin k → ℕ := Function.update a i0 (a i0 + 1)
      ∀ s_in S a_A e₀ a_B e_B cbk ksk,
        1 ≤ B → (∀ i, a' i < B) →
        BitString.weight s_in ≤ W → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
        (∀ i, |e_B i| ≤ (B_in : ℤ)) →
        (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
          (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
          IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
          (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
          (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
          (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
        (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
          IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
          ∀ j r, |e_ksk j r| ≤ B_ks) →
        let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :=
          fun i => lweEncrypt (binarySecret q s_in) (av i)
            (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
        (∀ i, EncryptsLimb (2 * B) s_in B_in
          (mk a_A (Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ))) a i) (a' i)) →
        fail s_in (mk a_A (Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ))) a)
          (mk a_B e_B b) cbk ksk = true) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    Game.succProbability (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))
      let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_B ← bErrLaw
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
          Fin k → LWECiphertext n q := fun i =>
        lweEncrypt (binarySecret q s_in) (av i)
          (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
      pure (fail s_in (mk a_A e_A a) (mk a_B e_B b) cbk ksk)) = 1 := by
  intro i0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  set a' : Fin k → ℕ := Function.update a i0 (a i0 + 1)
  have hbound := toOuterMeasure_radixPairNoCin_le (q := q) (k := k) B b_br b_ks b_pf W B_S
    B_br B_pf B_ks sInLaw sRLWELaw
    (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))) bErrLaw
    bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b
    {e | ¬ ∃ e₀, (∀ i, |e₀ i| ≤ (B_in : ℤ)) ∧
      e = Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ))}
    {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
    0 0 0 0 0 0 0 0 {false} fail
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsIn_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact ⟨e₀, hA_supp e₀ he₀, rfl⟩)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hB_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hbk_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpm_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpb_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hks_supp) (by
      intro s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B hcbk hksk
      obtain ⟨e₀, he₀_bd, rfl⟩ := not_not.mp he_A
      have hB : 1 ≤ B := Nat.zero_lt_of_lt (ha_lt i0)
      have hA_enc := encryptsLimb_update_shift hk ha_lt ha0 he₀_bd
        (s_in := s_in) (a_A := a_A) (q := q)
      have ha'_lt : ∀ i, a' i < B := fun i => by
        by_cases hi : i = i0
        · subst hi
          simpa only [a', Function.update_self] using ha0
        · simpa only [a', Function.update_of_ne hi] using ha_lt i
      have htrue := hgood s_in S a_A e₀ a_B e_B cbk ksk hB ha'_lt hW hS' (not_not.mp he_B)
        hcbk hksk hA_enc
      dsimp only [i0] at htrue ⊢
      simp only [Set.mem_singleton_iff, htrue, Bool.true_eq_false, not_false_eq_true])
  simpa only [add_zero, ENNReal.coe_zero] using hbound

/-! ### 3. Addition: Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift -/

/-- Tail union bound on `tfheRadixAddDecodeErrorGame`: every key, secret, operand, divisibility,
carry-in bit, and margin hypothesis is guarded by `k ≠ 0 →`, while `hcin` and `hbudget` stay
active at `k = 0` (and `1 ≤ B` is derived at `k ≠ 0` from `ha_lt`). -/
theorem succProbability_tfheRadixAddDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in B_c b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ)) (cinErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (cin : ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B) (hcin_lt : k ≠ 0 → cin < 2)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in + max B_c
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hbudget : k = 0 → 2 * (2 * B * B_c + cin * (q % (2 * B))) < q)
    (δ_sIn δ_S δ_A δ_B δ_c δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hcin : cinErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_c : ℤ)} ≤ δ_c)
    (hbk : k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheRadixAddDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      cinErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b cin).succProbability ≤
      δ_c + (if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk) := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hk : k = 0
  · subst hk
    simp only [tfheRadixAddDecodeErrorGame, ↓reduceIte, add_zero, pmf_norm]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s_in =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_c => ?_
    refine (ThresholdFHE.toOuterMeasure_bind_tail_le (err := 0) cinErrLaw _
      (fun e => |e| ≤ (B_c : ℤ)) {true} hcin fun e_c he_c => ?_).trans_eq (by simp)
    have hdec := modulusSwitch_of_lweEncrypt (s_in := s_in) (a := a_c) (B := B) (B_err := B_c)
      (v := cin) he_c (hbudget rfl)
    change (PMF.pure _).toOuterMeasure {true} ≤ 0
    rw [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      ite_eq_right (not_not.mpr hdec)]
  · simp only [hk, tfheRadixAddDecodeErrorGame, ↓reduceIte]
    let ctCinLaw (s_in : Fin n → Bool) : PMF (LWECiphertext n q) := do
      let a_c ← PMF.uniformOfFintype (Fin n → ZMod q)
      let e_c ← cinErrLaw
      pure (lweEncrypt (binarySecret q s_in) a_c
        (((cin * (q / (2 * B)) : ℕ) : ZMod q) + (e_c : ZMod q)))
    let N := Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b) + cin
    let fail s_in (A B_ct : Fin k → LWECiphertext n q) ct_cin
        (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks) :=
      radixPairDecodeBad B N s_in
        (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin)
    refine (toOuterMeasure_radixPairErrorGame_le (q := q) (k := k) B b_br b_ks b_pf W B_S
      B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw ctCinLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw a b
      {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
      (fun s_in => {ct | ¬ EncryptsLimb (2 * B) s_in B_c ct cin})
      δ_sIn δ_S δ_A δ_B δ_c δ_bk δ_pm δ_pb δ_ksk {true} fail
      (hsIn hk) (hS hk) (hA hk) (hB_err hk)
      (fun s_in _ => by
        simpa only [ctCinLaw, PMF.map_id, id_eq] using
          toOuterMeasure_ctCinLaw_le B B_c cin cin s_in cinErrLaw id δ_c hcin
            fun _ _ he_c => encryptsLimb_of_lweEncrypt
              (Nat.lt_of_lt_of_le (hcin_lt hk) (Nat.le_mul_of_pos_right 2
                (Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩)))) he_c)
      (hbk hk) (hpm hk) (hpb hk) (hks hk) ?_).trans_eq (by
        simp only [ENNReal.coe_add]
        ring)
    intro s_in S a_A e_A a_B e_B ct_cin cbk ksk hW hS' he_A he_B hct_cin hcbk hksk
    have hbd : 2 * (2 * B) * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
        b_pf ℓ_pf B_pf b_out ℓ_out + 2 * (2 * B - 1) * (q % (2 * B)) < q :=
      budget_of_flat_margin (by omega) (hflat_margin hk)
    obtain ⟨s, cout, hs_lt, _, hs_dec, hcout_dec, hval⟩ :=
      tfheRadixAdd_decode_correct B B_in B_c b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun _ => hBd hk) s_in cbk ksk
        (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
          hW hS' hcbk hksk (hmargin hk))
        (fun _ => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
          (Nat.add_le_add_left hW 1)) _) (hflat_margin hk))
        (by simpa only [hk, ↓reduceIte] using hbd) _ _ ct_cin a b cin ha_lt hb_lt (hcin_lt hk)
        (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (ha_lt i)) (not_not.mp he_A i))
        (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (hb_lt i)) (not_not.mp he_B i))
        (not_not.mp hct_cin)
    obtain ⟨hs_eq, hc_eq⟩ := eq_div_mod_of_ofDigits_add hs_lt hval
    simp only [fail, radixPairDecodeBad, Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact ⟨fun i => (hs_dec i).trans (by rw [hs_eq i]), hcout_dec.trans (by rw [hc_eq])⟩

/-- Independent sub-Gaussian specialization of `succProbability_tfheRadixAddDecodeErrorGame_le`
with zero-proxy `σ_* : ℝ≥0`. -/
theorem succProbability_tfheRadixAddDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in B_c b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0) (cinErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a b : Fin k → ℕ) (cin : ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B) (hcin_lt : k ≠ 0 → cin < 2)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in + max B_c
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hbudget : k = 0 → 2 * (2 * B * B_c + cin * (q % (2 * B))) < q)
    (δ_sIn δ_S δ_c : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hcin : cinErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_c : ℤ)} ≤ δ_c) :
    (tfheRadixAddDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      cinErrLaw (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b cin).succProbability ≤
      δ_c + (if k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))) := by
  obtain ⟨hA', hB', hbk', hpm', hpb', hks'⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
    val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks
  refine (succProbability_tfheRadixAddDecodeErrorGame_le
    (n := n) (d := d) (q := q) (ℓ_br := ℓ_br) (ℓ_ks := ℓ_ks) (ℓ_pf := ℓ_pf) (k := k)
    B B_in B_c b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks
    sInLaw sRLWELaw _ _ cinErrLaw _ _ _ _ a b cin
    ha_lt hb_lt hcin_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hmargin hflat_margin hbudget
    δ_sIn δ_S _ _ δ_c _ _ _ _
    hsIn hS hA' hB' hcin hbk' hpm' hpb' hks').trans_eq ?_
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
  ring

/-- Exact `= 1` failure of `tfheRadixAddDecodeErrorGame` under a unit-limb carry-in shift
`q / (2 * B)` at `cin = 0` (including `k = 0`, where only `hcin_supp` and the carry-in budget
remain active). -/
theorem succProbability_tfheRadixAddDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    (B B_in B_c b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ)) (cinErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in + max B_c
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hbudget : k = 0 → 2 * (2 * B * B_c + q % (2 * B)) < q)
    (hsIn_supp : k ≠ 0 → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : k ≠ 0 → ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : k ≠ 0 → ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : k ≠ 0 → ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hcin_supp : ∀ e ∈ cinErrLaw.support, |e| ≤ (B_c : ℤ))
    (hbk_supp : k ≠ 0 → ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : k ≠ 0 → ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : k ≠ 0 → ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : k ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    (tfheRadixAddDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      (cinErrLaw.map (· + ((q / (2 * B) : ℕ) : ℤ)))
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b 0).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  by_cases hk : k = 0
  · subst hk
    have hbd0 := hbudget rfl
    have hB := (Nat.eq_zero_or_pos B).resolve_left fun h0 =>
      absurd (by simpa only [h0, mul_zero, zero_mul, Nat.mod_zero, zero_add] using hbd0) (by omega)
    simp only [tfheRadixAddDecodeErrorGame, ↓reduceIte, pmf_norm]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s_in => PMF.toOuterMeasure_bind_le _ _ _ fun a_c =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le (δ := 0) (err := 0) cinErrLaw _
        (fun e₀ => |e₀| ≤ B_c) {false}
        (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hcin_supp) fun e₀ he₀ => ?_).trans_eq
        (by simp)
    have hcast : (((0 * (q / (2 * B)) : ℕ) : ZMod q) + ((e₀ + ↑(q / (2 * B)) : ℤ) : ZMod q)) =
        (((1 * (q / (2 * B)) : ℕ) : ZMod q) + (e₀ : ZMod q)) := by
      rw [zero_mul, Nat.cast_zero, zero_add, one_mul, Int.cast_add, Int.cast_natCast, add_comm]
    have hdec := modulusSwitch_of_lweEncrypt (s_in := s_in) (a := a_c) (B := B) (B_err := B_c)
      (v := 1) he₀ (by simpa only [one_mul] using hbd0)
    change (PMF.pure _).toOuterMeasure {false} ≤ 0
    rw [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not, not_not,
      hcast, hdec, ite_eq_right (zmod_natCast_ne_of_lt (by omega) (by omega) (by decide))]
  · have hB : 1 ≤ B := Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩)
    have hbd := budget_of_flat_margin (le_add_of_le_right (le_max_right B_c _)) (hflat_margin hk)
    simp only [tfheRadixAddDecodeErrorGame, hk, ↓reduceIte]
    let ctCinLaw (s_in : Fin n → Bool) : PMF (LWECiphertext n q) :=
      (PMF.uniformOfFintype _).bind fun a_c =>
        (cinErrLaw.map fun e : ℤ => e + ((q / (2 * B) : ℕ) : ℤ)).bind fun e_c =>
          pure (lweEncrypt (binarySecret q s_in) a_c (((0 * (q / (2 * B)) : ℕ) : ZMod q) + ↑e_c))
    let fail s_in (A B_ct : Fin k → LWECiphertext n q) ct_cin
        (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks) :=
      radixPairDecodeBad B (Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b) + 0) s_in
        (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin)
    let z {α} {μ : PMF α} {p : α → Prop} := @ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp α μ p
    refine (toOuterMeasure_radixPairErrorGame_le (q := q) (k := k) B b_br b_ks b_pf W B_S
      B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw ctCinLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw a b
      {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
      (fun s_in => {ct | ¬ EncryptsLimb (2 * B) s_in B_c ct 1}) 0 0 0 0 0 0 0 0 0 {false} fail
      (z (hsIn_supp hk)) (z (hS_supp hk)) (z (hA_supp hk)) (z (hB_supp hk))
      (fun s_in _ => toOuterMeasure_ctCinLaw_le B B_c 0 1 s_in cinErrLaw _ 0 (z hcin_supp)
        fun _ _ he₀ => encryptsLimb_of_lweEncrypt_shift (v := 0) (by omega) he₀)
      (z (hbk_supp hk)) (z (hpm_supp hk)) (z (hpb_supp hk)) (z (hks_supp hk)) ?_).trans_eq (by simp)
    intro s_in S a_A e_A a_B e_B ct_cin cbk ksk hW hS' he_A he_B hct_cin hcbk hksk
    obtain ⟨s', cout', hs'_lt, hcout'_lt, hs'_dec, hcout'_dec, hval'⟩ :=
      tfheRadixAdd_decode_correct B B_in B_c b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun _ => hBd hk) s_in cbk ksk
        (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
          hW hS' hcbk hksk (hmargin hk))
        (fun _ => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
          (Nat.add_le_add_left hW 1)) _) (hflat_margin hk))
        (by simpa only [hk, ↓reduceIte] using hbd) _ _ ct_cin a b 1 ha_lt hb_lt (by decide)
        (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (ha_lt i)) (not_not.mp he_A i))
        (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (hb_lt i)) (not_not.mp he_B i))
        (not_not.mp hct_cin)
    have hN_lt := (Nat.div_lt_of_lt_mul ((Nat.mul_two (B ^ k)).symm ▸ Nat.add_lt_add
      (Nat.ofDigits_ofFn_lt a ha_lt) (Nat.ofDigits_ofFn_lt b hb_lt))).trans_le
      (Nat.le_mul_of_pos_right 2 hB)
    simp only [fail, radixPairDecodeBad, Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
    exact fun ⟨hs, hc⟩ => not_radixDecode_of_ne_lt hs'_lt hcout'_lt hval'
      (by simpa only [add_zero] using hN_lt) (by omega) hB
      ⟨fun i => (hs'_dec i).symm.trans (hs i), hcout'_dec.symm.trans hc⟩

/-! ### 4. Subtraction: Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift -/

/-- Tail union bound on `tfheRadixSubDecodeErrorGame`: every key, secret, operand, divisibility,
and margin hypothesis is guarded by `k ≠ 0 →`, while `hB` and `hbudget` are guarded by `k = 0 →`
(and `1 ≤ B` is derived at `k ≠ 0` from `ha_lt`). -/
theorem succProbability_tfheRadixSubDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ)
    (hB : k = 0 → 1 ≤ B) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hbudget : k = 0 → 2 * B ≤ q)
    (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hbk : k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheRadixSubDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hk : k = 0
  · subst hk
    simp only [tfheRadixSubDecodeErrorGame, ↓reduceIte]
    have hB0 : 1 ≤ B := hB rfl
    have hq_ge : 2 * B ≤ q := hbudget rfl
    have hnoise : 2 * (2 * B * 0 + (q % (2 * B)) * 1) < q := by
      have hdiv : q = (2 * B) * (q / (2 * B)) + q % (2 * B) := (Nat.div_add_mod q (2 * B)).symm
      have hq_div : 1 ≤ q / (2 * B) := Nat.div_pos hq_ge (by omega)
      have hmod_lt : q % (2 * B) < 2 * B := Nat.mod_lt q (by omega)
      have hle_mul : 2 * B ≤ (2 * B) * (q / (2 * B)) := Nat.le_mul_of_pos_right (2 * B) hq_div
      omega
    have hdec : ZMod.modulusSwitch (2 * B) ((1 * (q / (2 * B)) : ℕ) : ZMod q) =
        (1 : ZMod (2 * B)) := by
      have hcast : ((1 * (q / (2 * B)) : ℕ) : ZMod q) =
          ((((q / (2 * B) : ℕ) : ℤ) * (1 : ℤ) + (0 : ℤ) : ℤ) : ZMod q) := by
        simp only [one_mul, mul_one, add_zero, Int.cast_natCast]
      rw [hcast]
      simpa only [Int.cast_one] using ZMod.modulusSwitch_scale_add_eq
        (Q := q) (q := 2 * B) (B_M := 1) (B_e := 0) (M := 1) (e := 0)
        (by decide) (by decide) hnoise
    rw [hdec]
    change (PMF.pure (decide ((1 : ZMod (2 * B)) ≠ 1))).toOuterMeasure {true} ≤ 0
    simp
  · simp only [hk, tfheRadixSubDecodeErrorGame, ↓reduceIte]
    refine (toOuterMeasure_radixPairNoCin_le (q := q) (k := k) B b_br b_ks b_pf W B_S
      B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      kskErrLaw a b {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
      δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk {true}
      (tfheRadixSubFail B b_br b_ks b_pf b_out ℓ_out a b)
      (hsIn hk) (hS hk) (hA hk) (hB_err hk)
      (hbk hk) (hpm hk) (hpb hk) (hks hk) ?_).trans_eq (by
        simp only [ENNReal.coe_add])
    intro s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B hcbk hksk
    obtain ⟨diff, cout, hdiff_lt, _, hdiff_enc, hcout_enc, hrel, _, _⟩ :=
      tfheRadixSub_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩))
        (fun _ => hBd hk) s_in cbk ksk
        (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
          hW hS' hcbk hksk (hmargin hk))
        (fun _ => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
          (Nat.add_le_add_left hW 1)) _) (hflat_margin hk))
        _ _ a b ha_lt hb_lt
        (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (ha_lt i)) (not_not.mp he_A i))
        (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (hb_lt i)) (not_not.mp he_B i))
    have hbd' : 2 * (2 * B) * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
        b_pf ℓ_pf B_pf b_out ℓ_out + 2 * (2 * B - 1) * (q % (2 * B)) < q :=
      budget_of_flat_margin (Nat.le_add_left _ _) (hflat_margin hk)
    obtain ⟨hd_eq, hc_eq⟩ := eq_div_mod_of_ofDigits_add hdiff_lt (by omega :
      Nat.ofDigits B (List.ofFn diff) + cout * B ^ k =
        Nat.ofDigits B (List.ofFn a) + B ^ k - Nat.ofDigits B (List.ofFn b))
    simp only [tfheRadixSubFail, radixPairDecodeBad, Set.mem_singleton_iff, decide_eq_true_eq,
      not_not]
    exact ⟨fun i => (encryptsLimb_decode (hdiff_enc i) hbd').trans (by rw [hd_eq i]),
      (encryptsLimb_decode (by simpa only [hk, ↓reduceIte] using hcout_enc) hbd').trans
        (by rw [hc_eq])⟩

/-- Independent sub-Gaussian specialization of `succProbability_tfheRadixSubDecodeErrorGame_le`
with zero-proxy `σ_* : ℝ≥0`. -/
theorem succProbability_tfheRadixSubDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a b : Fin k → ℕ)
    (hB : k = 0 → 1 ≤ B) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hbudget : k = 0 → 2 * B ≤ q)
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheRadixSubDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  obtain ⟨hA', hB', hbk', hpm', hpb', hks'⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
    val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks
  refine (succProbability_tfheRadixSubDecodeErrorGame_le
    (n := n) (d := d) (q := q) (ℓ_br := ℓ_br) (ℓ_ks := ℓ_ks) (ℓ_pf := ℓ_pf) (k := k)
    B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks
    sInLaw sRLWELaw _ _ _ _ _ _ a b
    hB ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hmargin hflat_margin hbudget
    δ_sIn δ_S _ _ _ _ _ _
    hsIn hS hA' hB' hbk' hpm' hpb' hks').trans_eq ?_
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
  ring

/-- Exact `= 1` failure of `tfheRadixSubDecodeErrorGame` under a unit-limb shift `q / (2 * B)` on
limb `0` of `aErrLaw` (`k ≠ 0`, `a 0 + 1 < B`). -/
theorem succProbability_tfheRadixSubDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheRadixSubDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 := by
  intro i0
  have hmargin := margin_of_flat_margin
    (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 1 _) ha0)) hq_odd hBd hflat_margin
  have hbudget := budget_of_flat_margin (Nat.le_add_left _ _) hflat_margin
  simp only [tfheRadixSubDecodeErrorGame, hk, ↓reduceIte]
  refine succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk B B_in b_br b_ks
    b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b (tfheRadixSubFail B b_br b_ks b_pf b_out ℓ_out a b)
    ha_lt ha0 hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ a_B e_B cbk ksk hB ha'_lt hW hS' he_B hcbk hksk _ hA_enc
  obtain ⟨diff', cout', hdiff'_lt, hcout'_lt, hdiff'_enc, hcout'_enc, hrel', _, _⟩ :=
    tfheRadixSub_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hB
      (fun _ => hBd) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
      (fun _ => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
        (Nat.add_le_add_left hW 1)) _) hflat_margin)
      _ _ a' b ha'_lt hb_lt hA_enc
      (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (hb_lt i)) (he_B i))
  have ha'_val : Nat.ofDigits B (List.ofFn a') = Nat.ofDigits B (List.ofFn a) + 1 :=
    ofDigits_update_zero_succ hk a
  have hb_pow : Nat.ofDigits B (List.ofFn b) < B ^ k := Nat.ofDigits_ofFn_lt b hb_lt
  have ha_pow : Nat.ofDigits B (List.ofFn a) < B ^ k := Nat.ofDigits_ofFn_lt a ha_lt
  have hN_lt : (Nat.ofDigits B (List.ofFn a) + B ^ k - Nat.ofDigits B (List.ofFn b)) / B ^ k <
      2 * B :=
    (Nat.div_lt_of_lt_mul (by omega : _ < B ^ k * 2)).trans_le (by omega)
  simp only [tfheRadixSubFail, radixPairDecodeBad, decide_eq_true_eq]
  intro ⟨hs, hc⟩
  exact not_radixDecode_of_ne_lt hdiff'_lt hcout'_lt (by omega :
      Nat.ofDigits B (List.ofFn diff') + cout' * B ^ k =
        Nat.ofDigits B (List.ofFn a) + B ^ k - Nat.ofDigits B (List.ofFn b) + 1)
    hN_lt (by omega) hB
    ⟨fun i => (encryptsLimb_decode (hdiff'_enc i) hbudget).symm.trans (hs i),
      (encryptsLimb_decode (by simpa only [hk, ↓reduceIte] using hcout'_enc) hbudget).symm.trans hc⟩

/-! ### 5. Comparison: Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift -/

/-- Tail union bound on `tfheRadixLtDecodeErrorGame`: at `k = 0`, every hypothesis drops and the
failure probability is `≤ 0`. -/
theorem succProbability_tfheRadixLtDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hbk : k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheRadixLtDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hk : k = 0
  · subst hk
    simp [tfheRadixLtDecodeErrorGame]
  · simp only [hk, ↓reduceIte]
    unfold tfheRadixLtDecodeErrorGame
    dsimp only
    rw [ite_eq_right hk]
    let fail s_in (A B_ct : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
        (ksk : LWEKeySwitchKey d n q ℓ_ks) :=
      tfheRadixLtBad B a b s_in (tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct)
    refine (toOuterMeasure_radixPairNoCin_le (q := q) (k := k) B b_br b_ks b_pf W B_S
      B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      kskErrLaw a b {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
      δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk {true} fail
      (hsIn hk) (hS hk) (hA hk) (hB_err hk)
      (hbk hk) (hpm hk) (hpb hk) (hks hk) ?_).trans_eq (by
        simp only [ENNReal.coe_add])
    intro s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B hcbk hksk
    have hB : 1 ≤ B := Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩)
    have hbudget := budget_of_flat_margin (Nat.le_add_left _ _) (hflat_margin hk)
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :=
      fun i => lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    have hdec := (tfheRadixLt_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      hB (fun _ => hBd hk) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
        hW hS' hcbk hksk (hmargin hk))
      (fun _ => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
        (Nat.add_le_add_left hW 1)) _) (hflat_margin hk))
      (fun _ => hbudget) (mk a_A e_A a) (mk a_B e_B b) a b ha_lt hb_lt
      (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (ha_lt i)) (not_not.mp he_A i))
      (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (hb_lt i)) (not_not.mp he_B i))).2
    simp only [fail, tfheRadixLtBad, Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hdec

/-- Independent sub-Gaussian specialization of `succProbability_tfheRadixLtDecodeErrorGame_le`
with zero-proxy `σ_* : ℝ≥0`. -/
theorem succProbability_tfheRadixLtDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheRadixLtDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  obtain ⟨hA', hB', hbk', hpm', hpb', hks'⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
    val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks
  refine (succProbability_tfheRadixLtDecodeErrorGame_le
    (n := n) (d := d) (q := q) (ℓ_br := ℓ_br) (ℓ_ks := ℓ_ks) (ℓ_pf := ℓ_pf) (k := k)
    B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks
    sInLaw sRLWELaw _ _ _ _ _ _ a b
    ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hmargin hflat_margin
    δ_sIn δ_S _ _ _ _ _ _
    hsIn hS hA' hB' hbk' hpm' hpb' hks').trans_eq ?_
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
  ring

/-- Exact `= 1` failure of `tfheRadixLtDecodeErrorGame` under a unit-limb shift `q / (2 * B)` on
limb `0` of `aErrLaw` when `a 0 + 1 < B` and `ofDigits a + 1 = ofDigits b`, flipping `<` from `1`
to `0` (`k ≠ 0`). -/
theorem succProbability_tfheRadixLtDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (hab : Nat.ofDigits B (List.ofFn a) + 1 = Nat.ofDigits B (List.ofFn b))
    (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheRadixLtDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 := by
  intro i0
  have hmargin := margin_of_flat_margin
    (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 1 _) ha0)) hq_odd hBd hflat_margin
  have hbudget := budget_of_flat_margin (Nat.le_add_left _ _) hflat_margin
  unfold tfheRadixLtDecodeErrorGame
  dsimp only
  rw [ite_eq_right hk]
  let fail s_in (A B_ct : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
      (ksk : LWEKeySwitchKey d n q ℓ_ks) :=
    tfheRadixLtBad B a b s_in (tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct)
  refine succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk B B_in b_br b_ks
    b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b fail ha_lt ha0 hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp
    hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ a_B e_B cbk ksk hB ha'_lt hW hS' he_B hcbk hksk mk hA_enc
  have hdec := (tfheRadixLt_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hB (fun _ => hBd) s_in cbk ksk
    (fun _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
    (fun _ => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
      (Nat.add_le_add_left hW 1)) _) hflat_margin)
    (fun _ => hbudget) (mk a_A (Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ))) a)
    (mk a_B e_B b) a' b ha'_lt hb_lt hA_enc
    (fun i => encryptsLimb_of_lweEncrypt (lt_two_mul_of_lt (hb_lt i)) (he_B i))).2
  have ha'_val : Nat.ofDigits B (List.ofFn a') = Nat.ofDigits B (List.ofFn b) := by
    rw [ofDigits_update_zero_succ hk a, hab]
  simp only [fail, tfheRadixLtBad, decide_eq_true_eq]
  have hlt : Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn b) := by
    rw [← hab]
    exact Nat.lt_succ_self _
  rw [hdec, ha'_val, ite_eq_right (lt_irrefl _), ite_eq_left hlt, Nat.cast_zero]
  simpa only [Nat.cast_zero, Nat.cast_one] using
    zmod_natCast_ne_of_lt (M := 2 * B) (x := 0) (y := 1) (by omega) (by omega) (by decide)

/-! ### 6. Concrete Non-Degenerate Witnesses (`n = 2, d = 8, B = 2, k = 2, q = 2 ^ 31 - 1`) -/

private def witRadixSign (b : Bool) : ℤ := if b then 1 else -1

private theorem abs_witRadixSign_le (b : Bool) : |witRadixSign b| ≤ (5 : ℤ) := by
  cases b <;> decide

private noncomputable def witRadixSInLaw : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private noncomputable def witRadixSRLWELaw : PMF (Negacyclic ℤ 8) :=
  (PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => witRadixSign (ω r)

private noncomputable def witRadixVecErrLaw : PMF (Fin 2 → ℤ) :=
  (PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω i => witRadixSign (ω i)

private noncomputable def witRadixCinErrLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witRadixSign

private noncomputable def witRadixBKLaw :=
  bkErrLawOfCoeff (n := 2) (d := 8) (ℓ := 31) witRadixSign (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def witRadixPFKSLaw :=
  pfksErrLawOfCoeff (n := 8) (d := 8) (ℓ := 31) witRadixSign (fun _ => PMF.uniformOfFintype Bool)

private noncomputable def witRadixKSKLaw : PMF (Fin 8 → Fin 31 → ℤ) :=
  (PMF.pi fun _ : Fin 8 × Fin 31 => PMF.uniformOfFintype Bool).map fun ω j r =>
    witRadixSign (ω (j, r))

private theorem witRadixSIn_supp {s : Fin 2 → Bool} (h : s ∈ witRadixSInLaw.support) :
    BitString.weight s ≤ 1 := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  cases b <;> decide

private theorem witRadixSRLWE_supp {S : Negacyclic ℤ 8} (h : S ∈ witRadixSRLWELaw.support) :
    ∀ r, |S.coeffs r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  intro r
  change |witRadixSign (ω r)| ≤ (1 : ℤ)
  cases ω r <;> decide

private theorem witRadixVecErr_supp {e : Fin 2 → ℤ} (h : e ∈ witRadixVecErrLaw.support) :
    ∀ i, |e i| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact fun i => abs_witRadixSign_le (ω i)

private theorem witRadixCinErr_supp {e : ℤ} (h : e ∈ witRadixCinErrLaw.support) :
    |e| ≤ (5 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witRadixSign_le b

private theorem witRadixBK_supp
    {err : (Fin 2 → Fin 31 → Negacyclic ℤ 8) × (Fin 2 → Fin 31 → Negacyclic ℤ 8)}
    (h : err ∈ witRadixBKLaw.support) :
    ∀ i j r, |(err.1 i j).coeffs r| ≤ (5 : ℤ) ∧ |(err.2 i j).coeffs r| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact fun i j r => ⟨abs_witRadixSign_le _, abs_witRadixSign_le _⟩

private theorem witRadixPFKS_supp
    {err : (Fin 8 → Fin 31 → Negacyclic ℤ 8) × (Fin 31 → Negacyclic ℤ 8)}
    (h : err ∈ witRadixPFKSLaw.support) :
    (∀ i j r, |(err.1 i j).coeffs r| ≤ (5 : ℤ)) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨fun _ _ _ => abs_witRadixSign_le _, fun _ _ => abs_witRadixSign_le _⟩

private theorem witRadixKSK_supp {err : Fin 8 → Fin 31 → ℤ} (h : err ∈ witRadixKSKLaw.support) :
    ∀ j r, |err j r| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact fun _ _ => abs_witRadixSign_le _

private theorem witRadix_subgaussian_lt_one :
    let t := Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    2 * Real.toNNReal ((2 : ℝ) * (2 * t)) +
      Real.toNNReal ((2 * 2 * 31 * 8 : ℝ) * (2 * t)) +
      Real.toNNReal (((8 + 1) * 31 * 8 : ℝ) * (2 * t)) +
      Real.toNNReal (((8 + 1) * 31 * 8 : ℝ) * (2 * t)) +
      Real.toNNReal ((8 * 31 : ℝ) * (2 * t)) < 1 := by
  intro t
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hpow : (2 : ℝ) ^ 18 < Real.exp 18 := by
    have h1 := pow_lt_pow_left₀ h2_lt_e (by norm_num) (by decide : 18 ≠ 0)
    rwa [← Real.exp_natCast_mul, mul_one] at h1
  have hexp : t < (2 ^ 18 : ℝ)⁻¹ := by
    dsimp only [t]
    rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -(18 : ℝ) by norm_num, Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) hpow
  rw [← NNReal.coe_lt_coe]
  have ht : (0 : ℝ) ≤ t := (Real.exp_pos _).le
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) * (2 * t)),
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (2 * 2 * 31 * 8 : ℝ) * (2 * t)),
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ ((8 + 1) * 31 * 8 : ℝ) * (2 * t)),
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (8 * 31 : ℝ) * (2 * t))]
  have hsum : 2 * ((2 : ℝ) * (2 * t)) + (2 * 2 * 31 * 8 : ℝ) * (2 * t) +
      ((8 + 1) * 31 * 8 : ℝ) * (2 * t) + ((8 + 1) * 31 * 8 : ℝ) * (2 * t) +
      (8 * 31 : ℝ) * (2 * t) = (5708 : ℝ) * (2 * t) := by ring
  linarith [show (5708 : ℝ) * (2 * (2 ^ 18 : ℝ)⁻¹) < 1 by norm_num]

private theorem witRadixSIn_tail_zero :
    witRadixSInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ 1} ≤ (0 : ℝ≥0) :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (fun _ => witRadixSIn_supp)

private theorem witRadixSRLWE_tail_zero :
    witRadixSRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (fun _ => witRadixSRLWE_supp)

private theorem witRadixCin_tail_zero :
    witRadixCinErrLaw.toOuterMeasure {e | ¬ |e| ≤ (5 : ℤ)} ≤ (0 : ℝ≥0) :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (fun _ => witRadixCinErr_supp)

private theorem witRadix_hsub1 :
    HasSubgaussianMGF (fun x => (witRadixSign x : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure :=
  Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private theorem witRadix_odd : Odd 2147483647 := ⟨1073741823, by decide⟩

-- W1a: Non-degenerate `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1` witness for `tfheRadixAdd`
-- with carry (`a = 3 = ![1, 1]`, `b = 3 = ![1, 1]`) and Rademacher `±1` secrets and errors
-- (`B_err = 5, σ = 1`), giving both a `< 1` sub-Gaussian bound and an exact `= 1` shift failure.
private example :
    let q := 2147483647
    (tfheRadixAddDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixCinErrLaw witRadixBKLaw witRadixPFKSLaw
        witRadixPFKSLaw witRadixKSKLaw ![1, 1] ![1, 1] 0).succProbability < 1 ∧
    (tfheRadixAddDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw (witRadixCinErrLaw.map (· + ((q / 4 : ℕ) : ℤ)))
        witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![1, 1] ![1, 1] 0).succProbability = 1 := by
  have hlt := succProbability_tfheRadixAddDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw witRadixSign
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1 witRadixCinErrLaw
    witRadixSign (fun _ _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub1) (fun _ _ => witRadix_hsub1) (fun _ _ _ => witRadix_hsub1)
    (fun _ _ => witRadix_hsub1) (fun _ _ => witRadix_hsub1) (fun _ _ => witRadix_hsub1)
    ![1, 1] ![1, 1] 0 (by decide) (by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun h => absurd h (by decide)) 0 0 0 (fun _ => witRadixSIn_tail_zero)
    (fun _ => witRadixSRLWE_tail_zero) witRadixCin_tail_zero
  have heq := succProbability_tfheRadixAddDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixCinErrLaw witRadixBKLaw witRadixPFKSLaw
    witRadixPFKSLaw witRadixKSKLaw ![1, 1] ![1, 1] (by decide) (by decide)
    (fun _ => by decide) (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun h => absurd h (by decide)) (fun _ _ => witRadixSIn_supp)
    (fun _ _ => witRadixSRLWE_supp) (fun _ _ => witRadixVecErr_supp)
    (fun _ _ => witRadixVecErr_supp) (fun _ => witRadixCinErr_supp)
    (fun _ _ => witRadixBK_supp) (fun _ _ => witRadixPFKS_supp) (fun _ _ => witRadixPFKS_supp)
    (fun _ _ => witRadixKSK_supp)
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W1b: Non-degenerate `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1` witness for `tfheRadixSub`
-- with borrow (`a = 2 = ![0, 1]`, `b = 1 = ![1, 0]`) and Rademacher `±1` secrets and errors
-- (`B_err = 5, σ = 1`), giving both a `< 1` sub-Gaussian bound and an exact `= 1` shift failure.
private example :
    let q := 2147483647
    (tfheRadixSubDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
        witRadixKSKLaw ![0, 1] ![1, 0]).succProbability < 1 ∧
    (tfheRadixSubDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        (witRadixVecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 4 : ℕ) : ℤ)))
        witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![0, 1] ![1, 0]).succProbability = 1 := by
  have hlt := succProbability_tfheRadixSubDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw witRadixSign
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub1) (fun _ _ => witRadix_hsub1) (fun _ _ _ => witRadix_hsub1)
    (fun _ _ => witRadix_hsub1) (fun _ _ => witRadix_hsub1) (fun _ _ => witRadix_hsub1)
    ![0, 1] ![1, 0] (fun h => absurd h (by decide)) (by decide) (by decide)
    (fun _ => by decide) (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun h => absurd h (by decide)) 0 0 (fun _ => witRadixSIn_tail_zero)
    (fun _ => witRadixSRLWE_tail_zero)
  have heq := succProbability_tfheRadixSubDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    (by decide) 2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
    witRadixKSKLaw ![0, 1] ![1, 0] (by decide) (by decide) (by decide) (by decide)
    witRadix_odd (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => witRadixSIn_supp) (fun _ => witRadixSRLWE_supp)
    (fun _ => witRadixVecErr_supp) (fun _ => witRadixVecErr_supp)
    (fun _ => witRadixBK_supp) (fun _ => witRadixPFKS_supp) (fun _ => witRadixPFKS_supp)
    (fun _ => witRadixKSK_supp)
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W1c: Non-degenerate `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1` witness for `tfheRadixLt`
-- with comparison flip (`a = 2 = ![0, 1]`, `b = 3 = ![1, 1]`) and Rademacher `±1` secrets and
-- errors (`B_err = 5, σ = 1`), giving both a `< 1` sub-Gaussian bound and an exact `= 1` shift
-- failure.
private example :
    let q := 2147483647
    (tfheRadixLtDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
        witRadixKSKLaw ![0, 1] ![1, 1]).succProbability < 1 ∧
    (tfheRadixLtDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        (witRadixVecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 4 : ℕ) : ℤ)))
        witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![0, 1] ![1, 1]).succProbability = 1 := by
  have hlt := succProbability_tfheRadixLtDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw witRadixSign
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ => PMF.uniformOfFintype Bool) 1
    witRadixSign (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub1) (fun _ _ => witRadix_hsub1) (fun _ _ _ => witRadix_hsub1)
    (fun _ _ => witRadix_hsub1) (fun _ _ => witRadix_hsub1) (fun _ _ => witRadix_hsub1)
    ![0, 1] ![1, 1] (by decide) (by decide)
    (fun _ => by decide) (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    0 0 (fun _ => witRadixSIn_tail_zero) (fun _ => witRadixSRLWE_tail_zero)
  have heq := succProbability_tfheRadixLtDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    (by decide) 2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
    witRadixKSKLaw ![0, 1] ![1, 1] (by decide) (by decide) (by decide)
    (by simp [Nat.ofDigits]) (by decide) witRadix_odd (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun _ => witRadixSIn_supp) (fun _ => witRadixSRLWE_supp)
    (fun _ => witRadixVecErr_supp) (fun _ => witRadixVecErr_supp)
    (fun _ => witRadixBK_supp) (fun _ => witRadixPFKS_supp) (fun _ => witRadixPFKS_supp)
    (fun _ => witRadixKSK_supp)
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W2: Boundary `k = 0` witness at even modulus `q = 100`, odd `q = 5`, non-divisible `d = 3`,
-- and arbitrary unbounded secret/error/key laws over inhabited `Fin 2 → Bool` and
-- `Negacyclic ℤ 3`: `tfheRadixAdd` needs only `cinErrLaw` (`cin = 2`, `≤ 0`, and `= 1` under
-- carry-in shift), `tfheRadixSub` needs only `2 * B ≤ q` (`q = 5, B = 2`, `≤ 0`), and `tfheRadixLt`
-- drops every premise even at `B = 0` (`≤ 0`).
private example (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic ℤ 3))
    (aErrLaw bErrLaw : PMF (Fin 0 → ℤ))
    (bkErrLaw : PMF ((Fin 2 → Fin 1 → Negacyclic ℤ 3) × (Fin 2 → Fin 1 → Negacyclic ℤ 3)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin 3 → Fin 1 → Negacyclic ℤ 3) × (Fin 1 → Negacyclic ℤ 3)))
    (kskErrLaw : PMF (Fin 3 → Fin 1 → ℤ)) :
    (tfheRadixAddDecodeErrorGame 100 2 0 0 0 1 1 sInLaw sRLWELaw aErrLaw bErrLaw witRadixCinErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0 2).succProbability ≤
      0 ∧
    (tfheRadixAddDecodeErrorGame 100 2 0 0 0 1 1 sInLaw sRLWELaw aErrLaw bErrLaw
        (witRadixCinErrLaw.map (· + ((100 / 4 : ℕ) : ℤ)))
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0 0).succProbability =
      1 ∧
    (tfheRadixSubDecodeErrorGame 5 2 0 0 0 1 1 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0).succProbability ≤
      0 ∧
    (tfheRadixLtDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0).succProbability ≤
      0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [↓reduceIte, add_zero] using
      succProbability_tfheRadixAddDecodeErrorGame_le (k := 0) (d := 3) (q := 100)
        2 0 5 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw bErrLaw witRadixCinErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0 2
        (fun i => i.elim0) (fun i => i.elim0) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => by decide)
        100 100 100 100 0 100 100 100 100
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) witRadixCin_tail_zero
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h)
  · exact succProbability_tfheRadixAddDecodeErrorGame_shift_eq_one (k := 0) (d := 3) (q := 100)
      2 0 5 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw bErrLaw witRadixCinErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => by decide)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun _ => witRadixCinErr_supp)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h)
  · simpa only [↓reduceIte] using
      succProbability_tfheRadixSubDecodeErrorGame_le (k := 0) (d := 3) (q := 5)
        2 0 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0
        (fun _ => by decide) (fun i => i.elim0) (fun i => i.elim0)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => by decide)
        100 100 100 100 100 100 100 100
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h)
  · simpa only [↓reduceIte] using
      succProbability_tfheRadixLtDecodeErrorGame_le (k := 0) (d := 3) (q := 4)
        0 0 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0
        (fun i => i.elim0) (fun i => i.elim0)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h)
        100 100 100 100 100 100 100 100
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h)

end Cslib.Crypto.RLWE.TFHE
