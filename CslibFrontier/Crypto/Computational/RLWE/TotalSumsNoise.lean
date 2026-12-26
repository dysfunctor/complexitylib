/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TotalSums
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games for Total Sums and Packed Inner Products

Extends `CslibFrontier/Crypto/Computational/RLWE/TotalSums.lean` with probabilistic
decoding-error games, general-law tail union bounds, independent sub-Gaussian specializations, and
exact `= 1` noise-shift sharpness for CKKS slot total sums (`totalSumsCt`), CKKS packed inner
products (`ckksInnerProduct`), and BGV packed inner products (`bgvInnerProduct`) (background:
[BrakerskiGentryVaikuntanathan2014], [CheonKimKimSong2017], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [Hoeffding1963], [SmartVercauteren2014], [Vershynin2018]):

1. **CKKS slot total-sum game** (`ckksTotalSumsDecodeErrorGame`,
   `succProbability_ckksTotalSumsDecodeErrorGame_le`,
   `succProbability_ckksTotalSumsDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksTotalSumsDecodeErrorGame_shift_eq_one`): short-circuits `m = 0` to
   `pure false` and skips rotation-key sampling at `m = 1` (`k = m - 1 = 0`).
2. **CKKS packed inner-product game** (`ckksInnerProductDecodeErrorGame`,
   `succProbability_ckksInnerProductDecodeErrorGame_le`,
   `succProbability_ckksInnerProductDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksInnerProductDecodeErrorGame_shift_eq_one`): short-circuits `m = 0` to
   `pure false`, skips rotation-key sampling at `m = 1` while still sampling the relinearization
   key used by `mulRelin`, and bounds all error sources against `decrypt_ckksInnerProduct_error_le`.
3. **BGV packed inner-product game** (`bgvInnerProductDecodeErrorGame`,
   `succProbability_bgvInnerProductDecodeErrorGame_le`,
   `succProbability_bgvInnerProductDecodeErrorGame_le_of_subgaussian`,
   `succProbability_bgvInnerProductDecodeErrorGame_shift_eq_one`): samples `t`-scaled
   relinearization, active rotation (`Fin (m - 1)`, skipped at `m = 1`), and row-swap keys via
   `kskLaw`, encrypts both inputs via `BGV.encrypt`, and proves exact `= 1` failure under a
   `⌊q / t⌋ • u` error shift via `BGV.phase_encrypt_add_shift`.

## Scope

* All tail bounds reuse `KeySwitch.Noise` (`toOuterMeasure_kskLaw_bind_le`,
  `toOuterMeasure_scaledKskLaw_bind_le`, `toOuterMeasure_pi_kskLaw_bind_le`,
  `toOuterMeasure_pi_scaledKskLaw_bind_le`), `CKKS.RelinWindowNoise`
  (`toOuterMeasure_shift_embed_bind_le`, `toOuterMeasure_polyOfCoeffLaw_mul_le`,
  `toOuterMeasure_embed_poly_le`), and `ThresholdFHE.Noise` (`toOuterMeasure_bind_tail_le`,
  `toOuterMeasure_bad_le_zero_of_supp`, `toOuterMeasure_shift_le_zero`).
* At `m = 0`, both CKKS games return `pure false` without sampling any secret, key, mask, or error;
  `hrot`/`hsub_rot` and `hM₁`/`hM₂` are vacuously quantified over empty `Fin` types, while the
  remaining premises are guarded on `m ≠ 0 →` (and the two CKKS `_shift_eq_one` theorems require
  `hm : 1 ≤ m`). At `m = 1`, `Fin (m - 1)` is empty so `Probability.PMF.pi` has trivial singleton
  support; the two CKKS games guard rotation-key modulus coverage on `1 < m →`, while BGV keeps
  `hq : q ≤ 2 ^ (ℓ * b)` unguarded because `rlk` and `swapKey` share modulus `q`.
* Sub-Gaussian variance proxies `σ_* : ℝ≥0` impose no positivity guard; at `σ = 0`, Lean's
  division yields `2 * exp 0 = 2`.
* Variance-based error propagation, computational RLWE / circular security, and runtime bounds are
  out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ckksTotalSumsDecodeErrorGame`: approximate decoding-error game for
  `totalSumsCt` under `CKKS.decrypt`.
* `Cslib.Crypto.RLWE.ckksInnerProductDecodeErrorGame`: approximate decoding-error game for
  `ckksInnerProduct` under `CKKS.decrypt`.
* `Cslib.Crypto.RLWE.bgvInnerProductDecodeErrorGame`: exact all-slot decoding-error game for
  `bgvInnerProduct` under `BGV.decrypt` and `SlotBatching.batchEquiv`.

## Main results

* `Cslib.Crypto.RLWE.succProbability_ckksTotalSumsDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_ckksTotalSumsDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_ckksTotalSumsDecodeErrorGame_shift_eq_one`: general-law tail
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for CKKS slot total
  sums.
* `Cslib.Crypto.RLWE.succProbability_ckksInnerProductDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_ckksInnerProductDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_ckksInnerProductDecodeErrorGame_shift_eq_one`: general-law
  tail bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for CKKS packed
  inner products.
* `Cslib.Crypto.RLWE.succProbability_bgvInnerProductDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_bgvInnerProductDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_bgvInnerProductDecodeErrorGame_shift_eq_one`: general-law tail
  bound, sub-Gaussian specialization, and exact `= 1` `⌊q / t⌋ • u` error-shift sharpness for BGV
  packed inner products.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1--36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409--437.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465--482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850--867.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57--81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. CKKS Slot Total-Sums Decoding-Error Game -/

/-- Approximate decoding-error game for `totalSumsCt` under `CKKS.decrypt`: returns `pure false`
at `m = 0`, and otherwise samples secret `s`, power-of-5 rotation keys (`Fin (m - 1)`, empty at
`m = 1`), uniform mask `a`, and error `e ← inErrLaw`, returning `true` iff some slot decrypts
further than `ε_out` from `∑ r, z r`. -/
@[expose] noncomputable def ckksTotalSumsDecodeErrorGame {m q : ℕ} [NeZero q]
    (b ℓ : ℕ) (Δ : ℝ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (z : Fin (2 ^ m / 2) → ℂ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then
    pure false
  else
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    do
      let s ← secretLaw
      let sk : Negacyclic (ZMod q) (2 ^ m) := castPoly s
      let rotKeys ← Probability.PMF.pi fun r : Fin (m - 1) =>
        kskLaw ℓ b ((rotErrLaw r).map (castPoly (q := q))) sk
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
            (odd_powMod_five m (2 ^ r.val)) sk)
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let e ← inErrLaw
      let ct := CKKS.encrypt sk a (CKKS.encode hm Δ z) e
      let out := totalSumsCt b ℓ rotKeys ct
      pure (@decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ sk out j -
          ∑ r : Fin (2 ^ m / 2), z r‖)
        (Classical.propDecidable _))

/-- General tail union bound for `ckksTotalSumsDecodeErrorGame`: collapses to `0` at `m = 0`, skips
rotation-key charges at `m = 1`, and guards modulus coverage for `rotKeys` on `1 < m →`. -/
theorem succProbability_ckksTotalSumsDecodeErrorGame_le {m q : ℕ} [NeZero q]
    (b ℓ B_ksk : ℕ) {Δ E_in : ℝ} (hΔ : m ≠ 0 → 0 < Δ) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (z : Fin (2 ^ m / 2) → ℂ) (ε_out : ℝ)
    (δ_in : ℝ≥0) (δ_rot : Fin (m - 1) → ℝ≥0)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤
      δ_in)
    (hrot : ∀ r, (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot r)
    (hnowrap : m ≠ 0 → Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
      ckksTotalSumsErr m (m - 1) b ℓ B_ksk (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (q : ℝ) / 2)
    (hbudget : m ≠ 0 →
      ckksTotalSumsErr m (m - 1) b ℓ B_ksk (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / Δ ≤ ε_out) :
    (ckksTotalSumsDecodeErrorGame (q := q) b ℓ Δ secretLaw inErrLaw rotErrLaw z
      ε_out).succProbability ≤
      if m = 0 then 0 else δ_in + ∑ r : Fin (m - 1), (ℓ : ℝ≥0) * δ_rot r := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hm0 : m = 0
  · simp [ckksTotalSumsDecodeErrorGame, hm0, pmf_norm]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [ite_eq_right hm0]
    unfold ckksTotalSumsDecodeErrorGame
    rw [dite_eq_right hm0]
    simp only [pmf_norm]
    refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s => ?_
    refine (toOuterMeasure_pi_kskLaw_bind_le b B_ksk rotErrLaw (fun _ => castPoly s)
      (fun r => galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
        (odd_powMod_five m (2 ^ r.val)) (castPoly s))
      δ_rot hrot {true} _ (errRest := δ_in) fun rotKeys hks => ?_).trans_eq
        (congrArg (fun x : ℝ≥0 => (x : ENNReal)) (add_comm _ _))
    choose e_rot hrot_ksk hrot_bd using hks
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    refine (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _
      (fun e => ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
      {true} (hin hm0) (err := 0) fun e he => ?_).trans_eq (by simp only [add_zero])
    have hE := CKKS.embedInt_encode_shift_sub_le hm (hΔ hm0).ne' z e 0 he
    simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hE
    have hno : ¬ ∃ j : Fin (2 ^ m / 2),
        ε_out < ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly s)
          (totalSumsCt b ℓ rotKeys (CKKS.encrypt (castPoly s) a (CKKS.encode hm Δ z) e)) j -
          ∑ r : Fin (2 ^ m / 2), z r‖ := by
      rintro ⟨j, hj⟩
      have hdec := decrypt_ckksTotalSums_error_le b ℓ B_ksk (hΔ hm0) hq (castPoly s) rotKeys
        e_rot hrot_ksk hrot_bd _ _ z
        (CKKS.phase_encrypt (castPoly s) a (CKKS.encode hm Δ z) e) hE (hnowrap hm0) j
      linarith [hbudget hm0]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (ite_eq_right hno).le

/-- Sub-Gaussian specialization for `ckksTotalSumsDecodeErrorGame` across independent input-error
and rotation-key error coefficients (zero-proxy convention on `σ_* : ℝ≥0`). -/
theorem succProbability_ckksTotalSumsDecodeErrorGame_le_of_subgaussian {m q B_in B_ksk : ℕ}
    [NeZero q] {Ω_in Ω_rot : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rot] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    (b ℓ : ℕ) {Δ : ℝ} (hΔ : m ≠ 0 → 0 < Δ) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rot : Ω_rot → ℤ) (μ_rot : Fin (m - 1) → Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (z : Fin (2 ^ m / 2) → ℂ) (ε_out : ℝ)
    (hsub_in : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rot :
      ∀ r i, HasSubgaussianMGF (fun y => (val_rot y : ℝ)) (σ_rot ^ 2) (μ_rot r i).toMeasure)
    (hnowrap : m ≠ 0 → Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
      ckksTotalSumsErr m (m - 1) b ℓ B_ksk
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (q : ℝ) / 2)
    (hbudget : m ≠ 0 →
      ckksTotalSumsErr m (m - 1) b ℓ B_ksk
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / Δ ≤ ε_out) :
    (ckksTotalSumsDecodeErrorGame (q := q) b ℓ Δ secretLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun r => (Probability.PMF.pi (μ_rot r)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rot (ω i))
      z ε_out).succProbability ≤
      if m = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((m - 1) * ℓ * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))) := by
  refine (succProbability_ckksTotalSumsDecodeErrorGame_le b ℓ B_ksk hΔ hq secretLaw _ _ z ε_out
    _ _ (fun h => CKKS.toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in h))
    (fun r => CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_rot (μ_rot r) σ_rot B_ksk
      (hsub_rot r))
    hnowrap hbudget).trans_eq ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksTotalSumsDecodeErrorGame`: shifting
`inErrLaw` by `shift` replaces `z` with `z' j = z j + Δ⁻¹ * embedInt shift j`, forcing failure
probability `1` whenever the slot sum separates beyond `ε_out + ckksTotalSumsErr ... / Δ`. -/
theorem succProbability_ckksTotalSumsDecodeErrorGame_shift_eq_one {m q : ℕ} [NeZero q]
    (hm : 1 ≤ m) (b ℓ B_ksk : ℕ) {Δ E_in : ℝ} (hΔ : 0 < Δ) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (z : Fin (2 ^ m / 2) → ℂ) (shift : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ)
    (hnowrap :
      let z' j := z j + (Δ : ℂ)⁻¹ * CKKS.embedInt (pow_ne_zero m two_ne_zero) shift j
      Δ * ‖∑ r : Fin (2 ^ m / 2), z' r‖ +
        ckksTotalSumsErr m (m - 1) b ℓ B_ksk (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (q : ℝ) / 2)
    (hdev :
      let z' j := z j + (Δ : ℂ)⁻¹ * CKKS.embedInt (pow_ne_zero m two_ne_zero) shift j
      ε_out + ckksTotalSumsErr m (m - 1) b ℓ B_ksk (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / Δ <
        ‖∑ r : Fin (2 ^ m / 2), z' r - ∑ r : Fin (2 ^ m / 2), z r‖)
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrot : ∀ r, ∀ e ∈ (rotErrLaw r).support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    (ckksTotalSumsDecodeErrorGame (q := q) b ℓ Δ secretLaw (inErrLaw.map (· + shift)) rotErrLaw z
      ε_out).succProbability = 1 := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  let j₀ : Fin (2 ^ m / 2) := ⟨0, halfDim_pos hm⟩
  let z' j := z j + (Δ : ℂ)⁻¹ * CKKS.embedInt (pow_ne_zero m two_ne_zero) shift j
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksTotalSumsDecodeErrorGame
  rw [dite_eq_right hm0]
  simp only [pmf_norm]
  refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s => ?_
  refine (toOuterMeasure_pi_kskLaw_bind_le b B_ksk rotErrLaw (fun _ => castPoly s)
    (fun r => galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
      (odd_powMod_five m (2 ^ r.val)) (castPoly s))
    (fun _ => 0)
    (fun r => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrot r)) {false} _
    (errRest := 0) fun rotKeys hks => ?_).trans_eq (by
      simp only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero])
  choose e_rot hrot_ksk hrot_bd using hks
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  rw [ENNReal.coe_zero]
  simpa only [_root_.PMF.bind_map, Function.comp_def] using
    CKKS.toOuterMeasure_shift_embed_bind_le hm hΔ.ne' inErrLaw shift z hin
      (fun e => PMF.pure (@decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly s)
          (totalSumsCt b ℓ rotKeys (CKKS.encrypt (castPoly s) a (CKKS.encode hm Δ z) e)) j -
          ∑ r : Fin (2 ^ m / 2), z r‖) (Classical.propDecidable _)))
      fun e hE => by
        have hdec := decrypt_ckksTotalSums_error_le b ℓ B_ksk hΔ hq (castPoly s) rotKeys e_rot
          hrot_ksk hrot_bd _ _ z' (CKKS.phase_encrypt (castPoly s) a (CKKS.encode hm Δ z) e) hE
          hnowrap j₀
        have hex : ∃ j, ε_out < ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly s)
            (totalSumsCt b ℓ rotKeys (CKKS.encrypt (castPoly s) a (CKKS.encode hm Δ z) e)) j -
            ∑ r, z r‖ := ⟨j₀, CKKS.norm_sub_triangle_of_lt hdec hdev⟩
        simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
          decide_eq_false_iff_not]
        exact (ite_eq_right (not_not.mpr hex)).le

/-! ### 3. CKKS Packed Inner-Product Decoding-Error Game -/

/-- Approximate decoding-error game for `ckksInnerProduct` under `CKKS.decrypt`: returns
`pure false` at `m = 0`, skips rotation-key sampling at `m = 1` (still sampling `rlk` for
`mulRelin`), and returns `true` iff some slot decrypts further than `ε_out` from `∑ r, z₁ r * z₂ r`.
-/
@[expose] noncomputable def ckksInnerProductDecodeErrorGame {m q q' : ℕ} [NeZero q] [NeZero q']
    (b ℓ : ℕ) (Δ₁ Δ' : ℝ)
    (secretLaw aErrLaw bErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then
    pure false
  else
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    do
      let s ← secretLaw
      let sk : Negacyclic (ZMod q) (2 ^ m) := castPoly s
      let sk' : Negacyclic (ZMod q') (2 ^ m) := castPoly s
      let rlk ← kskLaw ℓ b (rlkErrLaw.map (castPoly (q := q))) sk (sk ^ 2)
      let rotKeys ← Probability.PMF.pi fun r : Fin (m - 1) =>
        kskLaw ℓ b ((rotErrLaw r).map (castPoly (q := q'))) sk'
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
            (odd_powMod_five m (2 ^ r.val)) sk')
      let a₁ ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let e₁ ← aErrLaw
      let a₂ ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let e₂ ← bErrLaw
      let ct₁ := CKKS.encrypt sk a₁ (CKKS.encode hm Δ₁ z₁) e₁
      let ct₂ := CKKS.encrypt sk a₂ (CKKS.encode hm Δ₁ z₂) e₂
      let out := ckksInnerProduct b ℓ rlk rotKeys ct₁ ct₂
      pure (@decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ' sk' out j -
          ∑ r : Fin (2 ^ m / 2), z₁ r * z₂ r‖)
        (Classical.propDecidable _))

private theorem toOuterMeasure_ckksInnerProductKeys_bind_le {m q q' : ℕ} [NeZero q] [NeZero q']
    (b ℓ B_s B_ksk : ℕ)
    (secretLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → KeySwitchKey (2 ^ m) q ℓ →
      (Fin (m - 1) → KeySwitchKey (2 ^ m) q' ℓ) → PMF Bool)
    (δ_s δ_rlk errRest : ℝ≥0) (δ_rot : Fin (m - 1) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk)
    (hrot : ∀ r, (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot r)
    (hgood : ∀ s rlk rotKeys,
      (∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (∃ e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly (q := q) s) ((castPoly (q := q) s) ^ 2) rlk e_rlk ∧
        ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      (∀ r : Fin (m - 1), ∃ e_rot : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly (q := q') s)
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
            (odd_powMod_five m (2 ^ r.val)) (castPoly (q := q') s))
          (rotKeys r) e_rot ∧ ∀ j i, |(e_rot j).coeffs i| ≤ (B_ksk : ℤ)) →
      (cont s rlk rotKeys).toOuterMeasure ev ≤ errRest) :
    (secretLaw.bind fun s =>
      (kskLaw ℓ b (rlkErrLaw.map (castPoly (q := q))) (castPoly s) ((castPoly s) ^ 2)).bind
        fun rlk =>
          (Probability.PMF.pi fun r : Fin (m - 1) =>
            kskLaw ℓ b ((rotErrLaw r).map (castPoly (q := q'))) (castPoly s)
              (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
                (odd_powMod_five m (2 ^ r.val)) (castPoly s))).bind
            fun rotKeys => cont s rlk rotKeys).toOuterMeasure ev ≤
      (δ_s + (ℓ : ℝ≥0) * δ_rlk + (∑ r : Fin (m - 1), (ℓ : ℝ≥0) * δ_rot r) + errRest : ℝ≥0) := by
  let S_rot : ℝ≥0 := ∑ r : Fin (m - 1), (ℓ : ℝ≥0) * δ_rot r
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le secretLaw _ _ ev hs
    (err := (ℓ : ℝ≥0) * δ_rlk + (S_rot + errRest)) fun s hs' => ?_).trans_eq
    (congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by
      dsimp only [S_rot]
      ac_rfl))
  refine toOuterMeasure_kskLaw_bind_le rlkErrLaw _ _ hrlk ev _
    (errRest := S_rot + errRest) fun rlk hrlk' => ?_
  exact toOuterMeasure_pi_kskLaw_bind_le b B_ksk rotErrLaw (fun _ => castPoly s)
    (fun r => galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
      (odd_powMod_five m (2 ^ r.val)) (castPoly s))
    δ_rot hrot ev (fun rotKeys => cont s rlk rotKeys) (errRest := errRest)
    fun rotKeys hks => hgood s rlk rotKeys hs' hrlk' hks

/-- General tail union bound for `ckksInnerProductDecodeErrorGame`: collapses to `0` at `m = 0`,
skips rotation-key charges at `m = 1`, and guards `q'` coverage on `1 < m →`. -/
theorem succProbability_ckksInnerProductDecodeErrorGame_le {m q q' : ℕ} [NeZero q] [NeZero q']
    (b ℓ B_ksk B_s : ℕ) {Δ₁ Δ' M₁ M₂ E₁ E₂ : ℝ}
    (hΔ₁ : m ≠ 0 → 0 < Δ₁) (hstep : m ≠ 0 → Δ' = ((q' : ℝ) / (q : ℝ)) * Δ₁ ^ 2)
    (hq : m ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq' : 1 < m → q' ≤ 2 ^ (ℓ * b))
    (secretLaw aErrLaw bErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (ε_out : ℝ)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hnowrap : m ≠ 0 →
      let dR : ℝ := ((2 ^ m : ℕ) : ℝ)
      let B_ksR : ℝ := ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)
      let E_mul : ℝ :=
        ((q' : ℝ) / (q : ℝ)) *
          (Δ₁ * M₁ * (dR / 2 + E₂) + Δ₁ * M₂ * (dR / 2 + E₁) +
            (dR / 2 + E₁) * (dR / 2 + E₂) + dR * B_ksR) +
          (dR / 2) * (1 + dR * (B_s : ℝ))
      Δ' * ‖∑ r : Fin (2 ^ m / 2), z₁ r * z₂ r‖ +
        ckksTotalSumsErr m (m - 1) b ℓ B_ksk E_mul < (q' : ℝ) / 2)
    (hbudget : m ≠ 0 →
      let dR : ℝ := ((2 ^ m : ℕ) : ℝ)
      let B_ksR : ℝ := ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)
      let E_mul : ℝ :=
        ((q' : ℝ) / (q : ℝ)) *
          (Δ₁ * M₁ * (dR / 2 + E₂) + Δ₁ * M₂ * (dR / 2 + E₁) +
            (dR / 2 + E₁) * (dR / 2 + E₂) + dR * B_ksR) +
          (dR / 2) * (1 + dR * (B_s : ℝ))
      ckksTotalSumsErr m (m - 1) b ℓ B_ksk E_mul / Δ' ≤ ε_out)
    (δ_s δ_1 δ_2 δ_rlk : ℝ≥0) (δ_rot : Fin (m - 1) → ℝ≥0)
    (hs : m ≠ 0 → secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hE₁ : m ≠ 0 → aErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E₁} ≤ δ_1)
    (hE₂ : m ≠ 0 → bErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E₂} ≤ δ_2)
    (hrlk : m ≠ 0 → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk)
    (hrot : ∀ r, (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot r) :
    (ckksInnerProductDecodeErrorGame (q := q) (q' := q') b ℓ Δ₁ Δ' secretLaw aErrLaw bErrLaw
      rlkErrLaw rotErrLaw z₁ z₂ ε_out).succProbability ≤
      if m = 0 then 0
      else δ_s + δ_1 + δ_2 + (ℓ : ℝ≥0) * δ_rlk + ∑ r : Fin (m - 1), (ℓ : ℝ≥0) * δ_rot r := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hm0 : m = 0
  · simp [ckksInnerProductDecodeErrorGame, hm0, pmf_norm]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [ite_eq_right hm0]
    unfold ckksInnerProductDecodeErrorGame
    rw [dite_eq_right hm0]
    simp only [pmf_norm]
    refine (toOuterMeasure_ckksInnerProductKeys_bind_le (q := q) (q' := q') b ℓ B_s B_ksk
      secretLaw rlkErrLaw rotErrLaw {true} _ δ_s δ_rlk (δ_1 + δ_2) δ_rot
      (hs hm0) (hrlk hm0) hrot fun s rlk rotKeys hs' hrlk' hrot' => ?_).trans_eq (by
        push_cast
        ac_rfl)
    obtain ⟨e_rlk, hrlk_ksk, hrlk_bd⟩ := hrlk'
    choose e_rot hrot_ksk hrot_bd using hrot'
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      ThresholdFHE.toOuterMeasure_bind_tail_le aErrLaw _ _ {true} (hE₁ hm0) fun e₁ he₁ => ?_
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₂ => ?_
    refine (ThresholdFHE.toOuterMeasure_bind_tail_le bErrLaw _
      (fun e => ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E₂)
      {true} (hE₂ hm0) (err := 0) fun e₂ he₂ => ?_).trans_eq (by simp only [add_zero])
    have h1 := CKKS.embedInt_encode_shift_sub_le hm (hΔ₁ hm0).ne' z₁ e₁ 0 he₁
    have h2 := CKKS.embedInt_encode_shift_sub_le hm (hΔ₁ hm0).ne' z₂ e₂ 0 he₂
    simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at h1 h2
    have hno : ¬ ∃ j : Fin (2 ^ m / 2),
        ε_out < ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ' (castPoly s)
          (ckksInnerProduct b ℓ rlk rotKeys (CKKS.encrypt (castPoly s) a₁ (CKKS.encode hm Δ₁ z₁) e₁)
            (CKKS.encrypt (castPoly s) a₂ (CKKS.encode hm Δ₁ z₂) e₂)) j -
          ∑ r : Fin (2 ^ m / 2), z₁ r * z₂ r‖ := by
      rintro ⟨j, hj⟩
      have hdec := decrypt_ckksInnerProduct_error_le b ℓ B_ksk B_s (hΔ₁ hm0) (hstep hm0) (hq hm0)
        hq' s hs' rlk e_rlk hrlk_ksk hrlk_bd rotKeys e_rot hrot_ksk hrot_bd _ _ _ _ z₁ z₂
        (CKKS.phase_encrypt (castPoly s) a₁ (CKKS.encode hm Δ₁ z₁) e₁)
        (CKKS.phase_encrypt (castPoly s) a₂ (CKKS.encode hm Δ₁ z₂) e₂) hM₁ hM₂ h1 h2
        (hnowrap hm0) j
      linarith [hbudget hm0]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (ite_eq_right hno).le

/-- Sub-Gaussian specialization for `ckksInnerProductDecodeErrorGame` across secret, both input
errors, relinearization key, and active rotation keys (zero-proxy convention on `σ_* : ℝ≥0`). -/
theorem succProbability_ckksInnerProductDecodeErrorGame_le_of_subgaussian
    {m q q' B_s B_1 B_2 B_ksk : ℕ} [NeZero q] [NeZero q']
    {Ω_s Ω_1 Ω_2 Ω_rlk Ω_rot : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_1] [MeasurableSpace Ω_1] [MeasurableSingletonClass Ω_1]
    [Finite Ω_2] [MeasurableSpace Ω_2] [MeasurableSingletonClass Ω_2]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [Finite Ω_rot] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    (b ℓ : ℕ) {Δ₁ Δ' M₁ M₂ : ℝ}
    (hΔ₁ : m ≠ 0 → 0 < Δ₁) (hstep : m ≠ 0 → Δ' = ((q' : ℝ) / (q : ℝ)) * Δ₁ ^ 2)
    (hq : m ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq' : 1 < m → q' ≤ 2 ^ (ℓ * b))
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_1 : Ω_1 → ℤ) (μ_1 : Fin (2 ^ m) → PMF Ω_1) (σ_1 : ℝ≥0)
    (val_2 : Ω_2 → ℤ) (μ_2 : Fin (2 ^ m) → PMF Ω_2) (σ_2 : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (val_rot : Ω_rot → ℤ) (μ_rot : Fin (m - 1) → Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (ε_out : ℝ)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hnowrap : m ≠ 0 →
      let dR : ℝ := ((2 ^ m : ℕ) : ℝ)
      let B_ksR : ℝ := ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)
      let E_mul : ℝ :=
        ((q' : ℝ) / (q : ℝ)) *
          (Δ₁ * M₁ * (dR / 2 + dR * (B_2 : ℝ)) + Δ₁ * M₂ * (dR / 2 + dR * (B_1 : ℝ)) +
            (dR / 2 + dR * (B_1 : ℝ)) * (dR / 2 + dR * (B_2 : ℝ)) + dR * B_ksR) +
          (dR / 2) * (1 + dR * (B_s : ℝ))
      Δ' * ‖∑ r : Fin (2 ^ m / 2), z₁ r * z₂ r‖ +
        ckksTotalSumsErr m (m - 1) b ℓ B_ksk E_mul < (q' : ℝ) / 2)
    (hbudget : m ≠ 0 →
      let dR : ℝ := ((2 ^ m : ℕ) : ℝ)
      let B_ksR : ℝ := ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)
      let E_mul : ℝ :=
        ((q' : ℝ) / (q : ℝ)) *
          (Δ₁ * M₁ * (dR / 2 + dR * (B_2 : ℝ)) + Δ₁ * M₂ * (dR / 2 + dR * (B_1 : ℝ)) +
            (dR / 2 + dR * (B_1 : ℝ)) * (dR / 2 + dR * (B_2 : ℝ)) + dR * B_ksR) +
          (dR / 2) * (1 + dR * (B_s : ℝ))
      ckksTotalSumsErr m (m - 1) b ℓ B_ksk E_mul / Δ' ≤ ε_out)
    (hsub_s : m ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_1 : m ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_1 y : ℝ)) (σ_1 ^ 2) (μ_1 i).toMeasure)
    (hsub_2 : m ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_2 y : ℝ)) (σ_2 ^ 2) (μ_2 i).toMeasure)
    (hsub_rlk : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk i).toMeasure)
    (hsub_rot :
      ∀ r i, HasSubgaussianMGF (fun y => (val_rot y : ℝ)) (σ_rot ^ 2) (μ_rot r i).toMeasure) :
    (ckksInnerProductDecodeErrorGame (q := q) (q' := q') b ℓ Δ₁ Δ'
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_1).map fun ω => Negacyclic.ofCoeffs fun i => val_1 (ω i))
      ((Probability.PMF.pi μ_2).map fun ω => Negacyclic.ofCoeffs fun i => val_2 (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      (fun r => (Probability.PMF.pi (μ_rot r)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rot (ω i))
      z₁ z₂ ε_out).succProbability ≤
      if m = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_1 : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_2 : ℝ) ^ 2))) +
        (ℓ * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
        ((m - 1) * ℓ * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))) := by
  refine (succProbability_ckksInnerProductDecodeErrorGame_le b ℓ B_ksk B_s hΔ₁ hstep hq hq'
    _ _ _ _ _ z₁ z₂ ε_out hM₁ hM₂ hnowrap hbudget _ _ _ _ _
    (fun h => CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s B_s (hsub_s h))
    (fun h => CKKS.toOuterMeasure_embed_poly_le μ_1 val_1 σ_1 (hsub_1 h))
    (fun h => CKKS.toOuterMeasure_embed_poly_le μ_2 val_2 σ_2 (hsub_2 h))
    (fun h => CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk μ_rlk σ_rlk B_ksk (hsub_rlk h))
    (fun r => CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_rot (μ_rot r) σ_rot B_ksk
      (hsub_rot r))).trans_eq ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksInnerProductDecodeErrorGame`: shifting
`aErrLaw` by `shift` replaces `z₁` with `z₁' j = z₁ j + Δ₁⁻¹ * embedInt shift j`, forcing failure
probability `1` whenever `∑ r, z₁' r * z₂ r` separates from `∑ r, z₁ r * z₂ r` beyond
`ε_out + ckksTotalSumsErr ... / Δ'`. -/
theorem succProbability_ckksInnerProductDecodeErrorGame_shift_eq_one {m q q' : ℕ}
    [NeZero q] [NeZero q'] (hm : 1 ≤ m) (b ℓ B_ksk B_s : ℕ) {Δ₁ Δ' M₁ M₂ E₁ E₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hstep : Δ' = ((q' : ℝ) / (q : ℝ)) * Δ₁ ^ 2)
    (hq : q ≤ 2 ^ (ℓ * b)) (hq' : 1 < m → q' ≤ 2 ^ (ℓ * b))
    (secretLaw aErrLaw bErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (shift : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ)
    (hM₁ : ∀ j, ‖z₁ j + (Δ₁ : ℂ)⁻¹ * CKKS.embedInt (pow_ne_zero m two_ne_zero) shift j‖ ≤ M₁)
    (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hnowrap :
      let z₁' j := z₁ j + (Δ₁ : ℂ)⁻¹ * CKKS.embedInt (pow_ne_zero m two_ne_zero) shift j
      let dR : ℝ := ((2 ^ m : ℕ) : ℝ)
      let B_ksR : ℝ := ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)
      let E_mul : ℝ :=
        ((q' : ℝ) / (q : ℝ)) *
          (Δ₁ * M₁ * (dR / 2 + E₂) + Δ₁ * M₂ * (dR / 2 + E₁) +
            (dR / 2 + E₁) * (dR / 2 + E₂) + dR * B_ksR) +
          (dR / 2) * (1 + dR * (B_s : ℝ))
      Δ' * ‖∑ r : Fin (2 ^ m / 2), z₁' r * z₂ r‖ +
        ckksTotalSumsErr m (m - 1) b ℓ B_ksk E_mul < (q' : ℝ) / 2)
    (hdev :
      let z₁' j := z₁ j + (Δ₁ : ℂ)⁻¹ * CKKS.embedInt (pow_ne_zero m two_ne_zero) shift j
      let dR : ℝ := ((2 ^ m : ℕ) : ℝ)
      let B_ksR : ℝ := ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℝ)
      let E_mul : ℝ :=
        ((q' : ℝ) / (q : ℝ)) *
          (Δ₁ * M₁ * (dR / 2 + E₂) + Δ₁ * M₂ * (dR / 2 + E₁) +
            (dR / 2 + E₁) * (dR / 2 + E₂) + dR * B_ksR) +
          (dR / 2) * (1 + dR * (B_s : ℝ))
      ε_out + ckksTotalSumsErr m (m - 1) b ℓ B_ksk E_mul / Δ' <
        ‖∑ r : Fin (2 ^ m / 2), z₁' r * z₂ r - ∑ r : Fin (2 ^ m / 2), z₁ r * z₂ r‖)
    (hs : ∀ s ∈ secretLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hE₁ : ∀ e ∈ aErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E₁)
    (hE₂ : ∀ e ∈ bErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E₂)
    (hrlk : ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ))
    (hrot : ∀ r, ∀ e ∈ (rotErrLaw r).support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    (ckksInnerProductDecodeErrorGame (q := q) (q' := q') b ℓ Δ₁ Δ' secretLaw
      (aErrLaw.map (· + shift)) bErrLaw rlkErrLaw rotErrLaw z₁ z₂ ε_out).succProbability = 1 := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  let j₀ : Fin (2 ^ m / 2) := ⟨0, halfDim_pos hm⟩
  let z₁' j := z₁ j + (Δ₁ : ℂ)⁻¹ * CKKS.embedInt (pow_ne_zero m two_ne_zero) shift j
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksInnerProductDecodeErrorGame
  rw [dite_eq_right hm0]
  simp only [pmf_norm]
  refine (toOuterMeasure_ckksInnerProductKeys_bind_le (q := q) (q' := q') b ℓ B_s B_ksk
    secretLaw rlkErrLaw rotErrLaw {false} _ 0 0 0 (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hrlk)
    (fun r => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrot r))
    fun s rlk rotKeys hs' hrlk' hrot' => ?_).trans_eq (by simp)
  obtain ⟨e_rlk, hrlk_ksk, hrlk_bd⟩ := hrlk'
  choose e_rot hrot_ksk hrot_bd using hrot'
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₁ => ?_
  rw [ENNReal.coe_zero]
  simpa only [_root_.PMF.bind_map, Function.comp_def] using
    CKKS.toOuterMeasure_shift_embed_bind_le hm hΔ₁.ne' aErrLaw shift z₁ hE₁
      (fun e₁ => (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a₂ =>
        bErrLaw.bind fun e₂ =>
          PMF.pure (@decide (∃ j : Fin (2 ^ m / 2),
            ε_out < ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ' (castPoly s)
              (ckksInnerProduct b ℓ rlk rotKeys
                (CKKS.encrypt (castPoly s) a₁ (CKKS.encode hm Δ₁ z₁) e₁)
                (CKKS.encrypt (castPoly s) a₂ (CKKS.encode hm Δ₁ z₂) e₂)) j -
              ∑ r : Fin (2 ^ m / 2), z₁ r * z₂ r‖) (Classical.propDecidable _)))
      fun e₁ h1 => by
        refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₂ => ?_
        refine (ThresholdFHE.toOuterMeasure_bind_tail_le bErrLaw _
          (fun e => ∀ j : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E₂)
          {false} (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hE₂) (err := 0)
          fun e₂ he₂ => ?_).trans_eq (by simp only [add_zero, ENNReal.coe_zero])
        have h2 := CKKS.embedInt_encode_shift_sub_le hm hΔ₁.ne' z₂ e₂ 0 he₂
        simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at h2
        have hdec := decrypt_ckksInnerProduct_error_le b ℓ B_ksk B_s hΔ₁ hstep hq hq' s hs'
          rlk e_rlk hrlk_ksk hrlk_bd rotKeys e_rot hrot_ksk hrot_bd _ _ _ _ z₁' z₂
          (CKKS.phase_encrypt (castPoly s) a₁ (CKKS.encode hm Δ₁ z₁) e₁)
          (CKKS.phase_encrypt (castPoly s) a₂ (CKKS.encode hm Δ₁ z₂) e₂) hM₁ hM₂ h1 h2 hnowrap j₀
        have hex : ∃ j, ε_out < ‖CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ' (castPoly s)
            (ckksInnerProduct b ℓ rlk rotKeys
              (CKKS.encrypt (castPoly s) a₁ (CKKS.encode hm Δ₁ z₁) e₁)
              (CKKS.encrypt (castPoly s) a₂ (CKKS.encode hm Δ₁ z₂) e₂)) j -
            ∑ r, z₁ r * z₂ r‖ := ⟨j₀, CKKS.norm_sub_triangle_of_lt hdec hdev⟩
        simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
          decide_eq_false_iff_not]
        exact (ite_eq_right (not_not.mpr hex)).le

/-! ### 4. BGV Packed Inner-Product Decoding-Error Game -/

/-- Exact all-slot decoding-error game for `bgvInnerProduct` under `BGV.decrypt` and
`SlotBatching.batchEquiv`: samples secret `s`, `t`-scaled relinearization key, active rotation keys
(`Fin (m - 1)`, skipped at `m = 1`), row-swap key, uniform masks, and integer errors `e₁, e₂`;
encrypts via `BGV.encrypt` and returns `true` iff some slot differs from
`∑ r, ∑ c, A r c * B r c`. -/
@[expose] noncomputable def bgvInnerProductDecodeErrorGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ)
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errLaw₁ errLaw₂ rlkErrLaw swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (A B : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sLaw
  let rlk ← kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
  let rotKeys ← Probability.PMF.pi fun r : Fin (m - 1) =>
    kskLaw ℓ b ((rotErrLaw r).map fun e => castPoly (q := q) ((t : ℤ) • e)) s
      (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s)
  let swapKey ← kskLaw ℓ b (swapErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
  let a₁ ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e₁ ← errLaw₁
  let a₂ ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e₂ ← errLaw₂
  let ct₁ := BGV.encrypt t s a₁ e₁ ((SlotBatching.batchEquiv hm ζ hprim).symm A)
  let ct₂ := BGV.encrypt t s a₂ e₂ ((SlotBatching.batchEquiv hm ζ hprim).symm B)
  let out := bgvInnerProduct b ℓ rlk rotKeys swapKey ct₁ ct₂
  pure (decide (∃ (row : Fin 2) (col : Fin (2 ^ m / 2)),
    SlotBatching.batchEquiv hm ζ hprim (BGV.decrypt t s out) row col ≠
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), A r c * B r c))

private theorem bgv_toOuterMeasure_core {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B_e2 B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errLaw₁ errLaw₂ rlkErrLaw swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (A B : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (m₁ m₂ : Negacyclic (ZMod t) (2 ^ m)) (goodE₁ : Negacyclic ℤ (2 ^ m) → Prop) (ev : Set Bool)
    (δ_1 δ_2 δ_rlk δ_swap : ℝ≥0) (δ_rot : Fin (m - 1) → ℝ≥0)
    (hph_ok : ∀ (s a₁ a₂ : Negacyclic (ZMod q) (2 ^ m)) (e₁ e₂ : Negacyclic ℤ (2 ^ m)),
      goodE₁ e₁ → (∀ i, |e₂.coeffs i| ≤ (B_e2 : ℤ)) →
      ∃ v₁ v₂,
        (BGV.encrypt t s a₁ e₁ ((SlotBatching.batchEquiv hm ζ hprim).symm A)).phase s =
          castPoly v₁ ∧
        (BGV.encrypt t s a₂ e₂ ((SlotBatching.batchEquiv hm ζ hprim).symm B)).phase s =
          castPoly v₂ ∧
        castPoly (q := t) v₁ = m₁ ∧ castPoly (q := t) v₂ = m₂ ∧
        (∀ i, |v₁.coeffs i| ≤ (B₁ : ℤ)) ∧ (∀ i, |v₂.coeffs i| ≤ (B₂ : ℤ)))
    (hdec :
      let B_ks := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
      let B_mul := 2 ^ m * B₁ * B₂ + t * B_ks
      2 * (2 ^ m * B_mul + (2 ^ m - 1) * B_ks * t) < q)
    (he₁ : errLaw₁.toOuterMeasure {e | ¬ goodE₁ e} ≤ δ_1)
    (he₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e2 : ℤ)} ≤ δ_2)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk)
    (hrot : ∀ r, (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot r)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_swap)
    (hev : decide (∃ (_ : Fin 2) (_ : Fin (2 ^ m / 2)),
      (∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2),
        SlotBatching.batchEquiv hm ζ hprim m₁ r c * SlotBatching.batchEquiv hm ζ hprim m₂ r c) ≠
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), A r c * B r c) ∉ ev) :
    (bgvInnerProductDecodeErrorGame hm ζ hprim b ℓ sLaw errLaw₁ errLaw₂ rlkErrLaw swapErrLaw
      rotErrLaw A B).toOuterMeasure ev ≤
      ((δ_1 + δ_2 + (ℓ : ℝ≥0) * δ_rlk + (∑ r : Fin (m - 1), (ℓ : ℝ≥0) * δ_rot r) +
        (ℓ : ℝ≥0) * δ_swap : ℝ≥0) : ENNReal) := by
  let S_rot : ℝ≥0 := ∑ r : Fin (m - 1), (ℓ : ℝ≥0) * δ_rot r
  rw [bgvInnerProductDecodeErrorGame]
  simp only [pmf_norm]
  refine Probability.PMF.toOuterMeasure_bind_le sLaw _ _ fun s => ?_
  refine (toOuterMeasure_scaledKskLaw_bind_le (q := q) (ℓ := ℓ) (b := b) (B := B_ksk) t rlkErrLaw
    s (s ^ 2) hrlk ev _ (errRest := S_rot + ((ℓ : ℝ≥0) * δ_swap + (δ_1 + δ_2)))
    fun rlk hrlk' => ?_).trans_eq (congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by
      dsimp only [S_rot]
      ac_rfl))
  refine toOuterMeasure_pi_scaledKskLaw_bind_le (fun _ => b) t B_ksk rotErrLaw (fun _ => s)
    (fun r => galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) δ_rot hrot ev _
    (errRest := (ℓ : ℝ≥0) * δ_swap + (δ_1 + δ_2)) fun rotKeys hrot' => ?_
  refine toOuterMeasure_scaledKskLaw_bind_le (q := q) (ℓ := ℓ) (b := b) (B := B_ksk) t swapErrLaw
    s _ hswap ev _ (errRest := δ_1 + δ_2) fun swapKey hswap' => ?_
  obtain ⟨e_rlk, hrlk_ksk, hrlk_bd⟩ := hrlk'
  choose e_rot hrot_ksk hrot_bd using hrot'
  obtain ⟨e_swap, hswap_ksk, hswap_bd⟩ := hswap'
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
    ThresholdFHE.toOuterMeasure_bind_tail_le errLaw₁ _ _ ev he₁ fun e₁ h1 => ?_
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₂ => ?_
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le errLaw₂ _
    (fun e => ∀ i, |e.coeffs i| ≤ (B_e2 : ℤ)) ev he₂ (err := 0) fun e₂ h2 => ?_).trans_eq
    (by simp only [add_zero])
  obtain ⟨v₁, v₂, hph₁, hph₂, hm₁, hm₂, hv₁, hv₂⟩ := hph_ok s a₁ a₂ e₁ e₂ h1 h2
  have heq (row : Fin 2) (col : Fin (2 ^ m / 2)) :=
    batchEquiv_decrypt_bgvInnerProduct hm ζ hprim b ℓ B_ksk B₁ B₂ hq s rlk e_rlk hrlk_ksk
      hrlk_bd rotKeys e_rot hrot_ksk hrot_bd swapKey e_swap hswap_ksk hswap_bd _ _ v₁ v₂ m₁ m₂
      hph₁ hph₂ hm₁ hm₂ hv₁ hv₂ hdec row col
  rw [PMF.toOuterMeasure_pure_apply]
  refine (ite_eq_right ?_).le
  have hdp : decide (∃ (row : Fin 2) (col : Fin (2 ^ m / 2)),
      (SlotBatching.batchEquiv hm ζ hprim)
        (BGV.decrypt t s (bgvInnerProduct b ℓ rlk rotKeys swapKey
          (BGV.encrypt t s a₁ e₁ ((SlotBatching.batchEquiv hm ζ hprim).symm A))
          (BGV.encrypt t s a₂ e₂ ((SlotBatching.batchEquiv hm ζ hprim).symm B))))
        row col ≠ ∑ r, ∑ c, A r c * B r c) =
      decide (∃ (row : Fin 2) (col : Fin (2 ^ m / 2)),
        ∑ r, ∑ c, (SlotBatching.batchEquiv hm ζ hprim) m₁ r c *
          (SlotBatching.batchEquiv hm ζ hprim) m₂ r c ≠ ∑ r, ∑ c, A r c * B r c) := by
    simp only [heq]
  rw [hdp]
  exact hev

/-- General five-source tail bound for `bgvInnerProductDecodeErrorGame`. -/
theorem succProbability_bgvInnerProductDecodeErrorGame_le {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B_e1 B_e2 : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errLaw₁ errLaw₂ rlkErrLaw swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (A B : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec :
      let B_ks := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
      let B_mul := 2 ^ m * (t / 2 + t * B_e1) * (t / 2 + t * B_e2) + t * B_ks
      2 * (2 ^ m * B_mul + (2 ^ m - 1) * B_ks * t) < q)
    (δ_1 δ_2 δ_rlk δ_swap : ℝ≥0) (δ_rot : Fin (m - 1) → ℝ≥0)
    (he₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e1 : ℤ)} ≤ δ_1)
    (he₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e2 : ℤ)} ≤ δ_2)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk)
    (hrot : ∀ r, (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot r)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_swap) :
    (bgvInnerProductDecodeErrorGame hm ζ hprim b ℓ sLaw errLaw₁ errLaw₂ rlkErrLaw swapErrLaw
      rotErrLaw A B).succProbability ≤
      δ_1 + δ_2 + (ℓ : ℝ≥0) * δ_rlk + (∑ r : Fin (m - 1), (ℓ : ℝ≥0) * δ_rot r) +
        (ℓ : ℝ≥0) * δ_swap :=
  Game.succProbability_le_of_toOuterMeasure_true_le <|
    bgv_toOuterMeasure_core hm ζ hprim b ℓ B_ksk B_e2 (t / 2 + t * B_e1) (t / 2 + t * B_e2)
      hq sLaw errLaw₁ errLaw₂ rlkErrLaw swapErrLaw rotErrLaw A B
      ((SlotBatching.batchEquiv hm ζ hprim).symm A) ((SlotBatching.batchEquiv hm ζ hprim).symm B)
      (fun e => ∀ i, |e.coeffs i| ≤ (B_e1 : ℤ))
      {true} δ_1 δ_2 δ_rlk δ_swap δ_rot
      (fun s a₁ a₂ e₁ e₂ h1 h2 =>
        ⟨_, _, BGV.phase_encrypt .., BGV.phase_encrypt ..,
          by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
          by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
          BGV.abs_encrypt_phase_le _ h1, BGV.abs_encrypt_phase_le _ h2⟩)
      hdec he₁ he₂ hrlk hrot hswap (by
        simp only [Set.mem_singleton_iff, decide_eq_true_eq, RingEquiv.apply_symm_apply, ne_eq,
          not_true_eq_false, exists_false, not_false_eq_true])

/-- Sub-Gaussian specialization for `bgvInnerProductDecodeErrorGame` across both input errors and
relinearization, rotation, and row-swap key-switching errors (zero-proxy convention on `σ_*`). -/
theorem succProbability_bgvInnerProductDecodeErrorGame_le_of_subgaussian
    {m t q B_ksk B_e1 B_e2 : ℕ} [Fact t.Prime] [NeZero q]
    {Ω_1 Ω_2 Ω_rlk Ω_rot Ω_swap : Type*}
    [Finite Ω_1] [MeasurableSpace Ω_1] [MeasurableSingletonClass Ω_1]
    [Finite Ω_2] [MeasurableSpace Ω_2] [MeasurableSingletonClass Ω_2]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [Finite Ω_rot] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [Finite Ω_swap] [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (val_1 : Ω_1 → ℤ) (μ_1 : Fin (2 ^ m) → PMF Ω_1) (σ_1 : ℝ≥0)
    (val_2 : Ω_2 → ℤ) (μ_2 : Fin (2 ^ m) → PMF Ω_2) (σ_2 : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (val_rot : Ω_rot → ℤ) (μ_rot : Fin (m - 1) → Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (val_swap : Ω_swap → ℤ) (μ_swap : Fin (2 ^ m) → PMF Ω_swap) (σ_swap : ℝ≥0)
    (A B : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec :
      let B_ks := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
      let B_mul := 2 ^ m * (t / 2 + t * B_e1) * (t / 2 + t * B_e2) + t * B_ks
      2 * (2 ^ m * B_mul + (2 ^ m - 1) * B_ks * t) < q)
    (hsub_1 : ∀ i, HasSubgaussianMGF (fun y => (val_1 y : ℝ)) (σ_1 ^ 2) (μ_1 i).toMeasure)
    (hsub_2 : ∀ i, HasSubgaussianMGF (fun y => (val_2 y : ℝ)) (σ_2 ^ 2) (μ_2 i).toMeasure)
    (hsub_rlk : ∀ i, HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk i).toMeasure)
    (hsub_rot :
      ∀ r i, HasSubgaussianMGF (fun y => (val_rot y : ℝ)) (σ_rot ^ 2) (μ_rot r i).toMeasure)
    (hsub_swap :
      ∀ i, HasSubgaussianMGF (fun y => (val_swap y : ℝ)) (σ_swap ^ 2) (μ_swap i).toMeasure) :
    (bgvInnerProductDecodeErrorGame hm ζ hprim b ℓ sLaw
      ((Probability.PMF.pi μ_1).map fun ω => Negacyclic.ofCoeffs fun i => val_1 (ω i))
      ((Probability.PMF.pi μ_2).map fun ω => Negacyclic.ofCoeffs fun i => val_2 (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      ((Probability.PMF.pi μ_swap).map fun ω => Negacyclic.ofCoeffs fun i => val_swap (ω i))
      (fun r => (Probability.PMF.pi (μ_rot r)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rot (ω i))
      A B).succProbability ≤
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_1 : ℝ) ^ 2))) +
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_2 : ℝ) ^ 2))) +
      (ℓ * 2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
      ((m - 1) * ℓ * 2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))) +
      (ℓ * 2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2))) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    mul_assoc] using
    succProbability_bgvInnerProductDecodeErrorGame_le hm ζ hprim b ℓ B_ksk B_e1 B_e2 hq sLaw
      _ _ _ _ _ A B hdec _ _ _ _ _
      (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_1 μ_1 σ_1 B_e1 hsub_1)
      (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_2 μ_2 σ_2 B_e2 hsub_2)
      (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk μ_rlk σ_rlk B_ksk hsub_rlk)
      (fun r => CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_rot (μ_rot r) σ_rot B_ksk
        (hsub_rot r))
      (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_swap μ_swap σ_swap B_ksk hsub_swap)

/-- Exact `= 1` `⌊q / t⌋ • u` error-shift sharpness for `bgvInnerProductDecodeErrorGame`: shifting
`errLaw₁` by `⌊q / t⌋ • u` (with `‖u‖_∞ ≤ 1`) shifts the plaintext polynomial (before
`SlotBatching.batchEquiv`) to `m₁ - (q : ZMod t) • castPoly u` via `BGV.phase_encrypt_add_shift`,
forcing decoding failure with probability `1` whenever the shifted inner product differs from
`∑ r, ∑ c, A r c * B r c`. -/
theorem succProbability_bgvInnerProductDecodeErrorGame_shift_eq_one {m t q : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B_e1 B_e2 : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errLaw₁ errLaw₂ rlkErrLaw swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (A B : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (u : Negacyclic ℤ (2 ^ m))
    (hu : ∀ i, |u.coeffs i| ≤ 1)
    (hne :
      let m₁' := (SlotBatching.batchEquiv hm ζ hprim).symm A - (q : ZMod t) • castPoly u
      (∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2),
        SlotBatching.batchEquiv hm ζ hprim m₁' r c * B r c) ≠
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), A r c * B r c)
    (hdec :
      let B_ks := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
      let B_mul := 2 ^ m * (t / 2 + t * B_e1 + q % t) * (t / 2 + t * B_e2) + t * B_ks
      2 * (2 ^ m * B_mul + (2 ^ m - 1) * B_ks * t) < q)
    (he₁ : ∀ e ∈ errLaw₁.support, ∀ i, |e.coeffs i| ≤ (B_e1 : ℤ))
    (he₂ : ∀ e ∈ errLaw₂.support, ∀ i, |e.coeffs i| ≤ (B_e2 : ℤ))
    (hrlk : ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ))
    (hrot : ∀ r, ∀ e ∈ (rotErrLaw r).support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ))
    (hswap : ∀ e ∈ swapErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    (bgvInnerProductDecodeErrorGame hm ζ hprim b ℓ sLaw
      (errLaw₁.map (· + ((q / t : ℕ) : ℤ) • u)) errLaw₂ rlkErrLaw swapErrLaw
      rotErrLaw A B).succProbability = 1 := by
  let m₁' := (SlotBatching.batchEquiv hm ζ hprim).symm A - (q : ZMod t) • castPoly u
  let m₂ := (SlotBatching.batchEquiv hm ζ hprim).symm B
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero] using
    bgv_toOuterMeasure_core hm ζ hprim b ℓ B_ksk B_e2
      (t / 2 + t * B_e1 + q % t) (t / 2 + t * B_e2) hq sLaw
      (errLaw₁.map (· + ((q / t : ℕ) : ℤ) • u)) errLaw₂ rlkErrLaw swapErrLaw rotErrLaw A B
      m₁' m₂ (fun e => ∀ i, |(e - ((q / t : ℕ) : ℤ) • u).coeffs i| ≤ (B_e1 : ℤ))
      {false} 0 0 0 0 (fun _ => 0)
      (fun s a₁ a₂ e₁ e₂ h1 h2 => by
        obtain ⟨hp1, hm1, hv1⟩ := BGV.phase_encrypt_add_shift s a₁
          (e₁ - ((q / t : ℕ) : ℤ) • u) u h1 hu ((SlotBatching.batchEquiv hm ζ hprim).symm A)
        exact ⟨_, _, by simpa only [sub_add_cancel] using hp1, BGV.phase_encrypt .., hm1,
          by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
          hv1, BGV.abs_encrypt_phase_le _ h2⟩)
      hdec (ThresholdFHE.toOuterMeasure_shift_le_zero errLaw₁ (((q / t : ℕ) : ℤ) • u) he₁)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp he₂)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hrlk)
      (fun r => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrot r))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hswap)
      (by
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, m₂, RingEquiv.apply_symm_apply]
        exact not_not.mpr ⟨0, ⟨0, halfDim_pos hm⟩, hne⟩)

/-! ### 5. Closed Non-Degenerate and Boundary Witnesses -/

private def witTSCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witTSCoinLaw (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin d => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witTSCoinVal (ω i)

private theorem witTSCoinLaw_supp {d : ℕ} (e : Negacyclic ℤ d)
    (he : e ∈ (witTSCoinLaw d).support) (i : Fin d) : |e.coeffs i| ≤ (7 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
  simp only [witTSCoinVal]
  cases ω i <;> decide

private theorem witTSCoinLaw_embed_supp {m : ℕ} (e : Negacyclic ℤ (2 ^ m))
    (he : e ∈ (witTSCoinLaw (2 ^ m)).support) (j : Fin (2 ^ m / 2)) :
    ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ ((2 ^ m : ℕ) : ℝ) * (7 : ℕ) :=
  CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) e
    (fun i => by exact_mod_cast witTSCoinLaw_supp e he i) j

private theorem witTS_weighted_lt_one (C : ℕ) (hC : C < 2 ^ 31) :
    (C : ℝ≥0) *
      Real.toNNReal (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) < 1 := by
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal',
    max_eq_left (by positivity : (0 : ℝ) ≤ 2 * Real.exp _)]
  have hC' : (C : ℝ) < (2 : ℝ) ^ 31 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hC
  have ht : Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 32 :=
    Real.exp_le_half_pow 32 (by norm_num)
  nlinarith

private theorem witTS_embedInt_zsmul {m : ℕ} (c : ℤ) (j : Fin (2 ^ m / 2)) :
    CKKS.embedInt (pow_ne_zero m two_ne_zero) (c • (1 : Negacyclic ℤ (2 ^ m))) j = (c : ℂ) := by
  rw [map_zsmul, map_one]
  simp

-- Closed CKKS slot total sums at `m = 2, k = 1, d = 4, N = 2` (`q = 2 ^ 40, b = 1, ℓ = 40,
-- Δ = 2 ^ 22`) on non-constant `z = ![1, 3]` (sum `= 4`), fair `±1` coin errors (`σ = 1, B = 7`):
-- sub-Gaussian `< 1`, exact `= 1` under `shift = (2 ^ 22 : ℤ) • 1`, and `m = 0` boundary `= 0`.
private example :
    let q : ℕ := 2 ^ 40
    let Δ : ℝ := 2 ^ 22
    let z : Fin (2 ^ 2 / 2) → ℂ := ![1, 3]
    let law := witTSCoinLaw (2 ^ 2)
    let rot : Fin (2 - 1) → PMF (Negacyclic ℤ (2 ^ 2)) := fun _ => law
    let shift : Negacyclic ℤ (2 ^ 2) := (2 ^ 22 : ℤ) • 1
    z ⟨0, by decide⟩ ≠ z ⟨1, by decide⟩ ∧
      (ckksTotalSumsDecodeErrorGame (q := q) 1 40 Δ law law rot z (1 / 100)).succProbability <
        1 ∧
      (ckksTotalSumsDecodeErrorGame (q := q) 1 40 Δ law (law.map (· + shift)) rot z
        (1 / 100)).succProbability = 1 ∧
      (ckksTotalSumsDecodeErrorGame (m := 0) (q := 1) 0 0 0 (PMF.pure 0) (PMF.pure 0)
        Fin.elim0 Fin.elim0 (-1)).succProbability = 0 := by
  intro q Δ z law rot shift
  have hsum : (∑ r : Fin (2 ^ 2 / 2), z r) = 4 := by
    change (∑ r : Fin 2, (![1, 3] : Fin 2 → ℂ) r) = 4
    norm_num [Fin.sum_univ_two]
  have hlt : (ckksTotalSumsDecodeErrorGame (q := q) 1 40 Δ law law rot z
      (1 / 100)).succProbability < 1 := by
    refine lt_of_le_of_lt (succProbability_ckksTotalSumsDecodeErrorGame_le_of_subgaussian
      (B_in := 7) (B_ksk := 7) 1 40 (fun _ => by norm_num) (fun _ => by decide) law witTSCoinVal _
      1 witTSCoinVal _ 1 z (1 / 100) (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ => by
        rw [hsum]
        norm_num [ckksTotalSumsErr])
      (fun _ => by norm_num [ckksTotalSumsErr])) ?_
    simp only [(by decide : (2 : ℕ) ≠ 0), ↓reduceIte]
    simpa only [← add_mul, ← Nat.cast_add] using
      witTS_weighted_lt_one (2 ^ 2 + (2 - 1) * 40 * 2 ^ 2) (by decide)
  have heq : (ckksTotalSumsDecodeErrorGame (q := q) 1 40 Δ law (law.map (· + shift)) rot z
      (1 / 100)).succProbability = 1 :=
    succProbability_ckksTotalSumsDecodeErrorGame_shift_eq_one (B_ksk := 7) (E_in := 4 * 7)
      (by decide) 1 40 (by norm_num) (fun _ => by decide) law law rot z shift (1 / 100)
      (by
        simp only [shift, witTS_embedInt_zsmul, Δ, ckksTotalSumsErr]
        have h6 : (∑ r : Fin (2 ^ 2 / 2), (z r + ((2 ^ 22 : ℝ) : ℂ)⁻¹ * ((2 ^ 22 : ℤ) : ℂ))) =
            ((6 : ℝ) : ℂ) := by
          change (∑ r : Fin 2,
            ((![1, 3] : Fin 2 → ℂ) r + ((2 ^ 22 : ℝ) : ℂ)⁻¹ * ((2 ^ 22 : ℤ) : ℂ))) =
            ((6 : ℝ) : ℂ)
          norm_num [Fin.sum_univ_two]
        rw [h6, Complex.norm_real]
        norm_num)
      (by
        simp only [shift, witTS_embedInt_zsmul, Δ, ckksTotalSumsErr]
        have h2 : (∑ r : Fin (2 ^ 2 / 2), (z r + ((2 ^ 22 : ℝ) : ℂ)⁻¹ * ((2 ^ 22 : ℤ) : ℂ))) -
            (∑ r : Fin (2 ^ 2 / 2), z r) = ((2 : ℝ) : ℂ) := by
          change (∑ r : Fin 2,
            ((![1, 3] : Fin 2 → ℂ) r + ((2 ^ 22 : ℝ) : ℂ)⁻¹ * ((2 ^ 22 : ℤ) : ℂ))) -
            (∑ r : Fin 2, (![1, 3] : Fin 2 → ℂ) r) = ((2 : ℝ) : ℂ)
          norm_num [Fin.sum_univ_two]
        rw [h2, Complex.norm_real]
        norm_num)
      (fun e he j => (witTSCoinLaw_embed_supp e he j).trans_eq (by norm_num))
      (fun _ => witTSCoinLaw_supp)
  have h0 : (ckksTotalSumsDecodeErrorGame (m := 0) (q := 1) 0 0 0 (PMF.pure 0) (PMF.pure 0)
      Fin.elim0 Fin.elim0 (-1)).succProbability = 0 := by
    rw [ckksTotalSumsDecodeErrorGame, dite_eq_left rfl]
    exact Game.succProbability_pure_false
  exact ⟨by
    change (![1, 3] : Fin 2 → ℂ) 0 ≠ (![1, 3] : Fin 2 → ℂ) 1
    norm_num, hlt, heq, h0⟩

-- Closed CKKS packed inner product at `m = 2, k = 1, d = 4, N = 2` (`q = 2 ^ 52, q' = 2 ^ 30,
-- Δ₁ = Δ' = 2 ^ 22, b = 1, ℓ = 52`) on non-constant `z₁ = ![1, 3]`, `z₂ = ![2, -1]` (inner product
-- `= -1 ≠ 0`), fair `±1` coin laws (`σ = 1, B = 7`): sub-Gaussian `< 1`, exact `= 1` under
-- `shift = (2 ^ 22 : ℤ) • 1` on `aErrLaw`, and `m = 0` boundary `= 0`.
private example :
    let q : ℕ := 2 ^ 52
    let q' : ℕ := 2 ^ 30
    let Δ₁ : ℝ := 2 ^ 22
    let Δ' : ℝ := 2 ^ 22
    let z₁ : Fin (2 ^ 2 / 2) → ℂ := ![1, 3]
    let z₂ : Fin (2 ^ 2 / 2) → ℂ := ![2, -1]
    let law := witTSCoinLaw (2 ^ 2)
    let rot : Fin (2 - 1) → PMF (Negacyclic ℤ (2 ^ 2)) := fun _ => law
    let shift : Negacyclic ℤ (2 ^ 2) := (2 ^ 22 : ℤ) • 1
    z₁ ⟨0, by decide⟩ ≠ z₁ ⟨1, by decide⟩ ∧
      (∑ r : Fin (2 ^ 2 / 2), z₁ r * z₂ r) = -1 ∧
      (ckksInnerProductDecodeErrorGame (q := q) (q' := q') 1 52 Δ₁ Δ' law law law law rot z₁ z₂
        (1 / 100)).succProbability < 1 ∧
      (ckksInnerProductDecodeErrorGame (q := q) (q' := q') 1 52 Δ₁ Δ' law (law.map (· + shift)) law
        law rot z₁ z₂ (1 / 100)).succProbability = 1 ∧
      (ckksInnerProductDecodeErrorGame (m := 0) (q := 1) (q' := 1) 0 0 0 0 (PMF.pure 0)
        (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) Fin.elim0 Fin.elim0 Fin.elim0
        (-1)).succProbability = 0 := by
  intro q q' Δ₁ Δ' z₁ z₂ law rot shift
  have hsum : (∑ r : Fin (2 ^ 2 / 2), z₁ r * z₂ r) = -1 := by
    change (∑ r : Fin 2, (![1, 3] : Fin 2 → ℂ) r * (![2, -1] : Fin 2 → ℂ) r) = -1
    norm_num [Fin.sum_univ_two]
  have h0c : (∑ r : Fin (2 ^ 2 / 2),
      (z₁ r + ((2 ^ 22 : ℝ) : ℂ)⁻¹ * ((2 ^ 22 : ℤ) : ℂ)) * z₂ r) = 0 := by
    change (∑ r : Fin 2, ((![1, 3] : Fin 2 → ℂ) r +
      ((2 ^ 22 : ℝ) : ℂ)⁻¹ * ((2 ^ 22 : ℤ) : ℂ)) * (![2, -1] : Fin 2 → ℂ) r) = 0
    norm_num [Fin.sum_univ_two]
  have hz₂ : ∀ j : Fin (2 ^ 2 / 2), ‖z₂ j‖ ≤ 2 := fun j =>
    (show ∀ i : Fin 2, ‖(![2, -1] : Fin 2 → ℂ) i‖ ≤ 2 from
      Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩) j
  have hsub : ∀ i : Fin (2 ^ 2),
      HasSubgaussianMGF (fun x => (witTSCoinVal x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure :=
    fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hemb : ∀ e ∈ law.support,
      ∀ j : Fin (2 ^ 2 / 2), ‖CKKS.embedInt (pow_ne_zero 2 two_ne_zero) e j‖ ≤ 4 * 7 :=
    fun e he j => (witTSCoinLaw_embed_supp e he j).trans_eq (by norm_num)
  refine ⟨by
    change (![1, 3] : Fin 2 → ℂ) 0 ≠ (![1, 3] : Fin 2 → ℂ) 1
    norm_num, hsum, ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt (succProbability_ckksInnerProductDecodeErrorGame_le_of_subgaussian
      (B_s := 7) (B_1 := 7) (B_2 := 7) (B_ksk := 7) 1 52 (M₁ := 3) (M₂ := 2)
      (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by decide) (fun _ => by decide)
      witTSCoinVal _ 1 witTSCoinVal _ 1 witTSCoinVal _ 1 witTSCoinVal _ 1 witTSCoinVal _ 1
      z₁ z₂ (1 / 100)
      (fun j => (show ∀ i : Fin 2, ‖(![1, 3] : Fin 2 → ℂ) i‖ ≤ 3 from
        Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩) j)
      hz₂
      (fun _ => by
        rw [hsum]
        norm_num [ckksTotalSumsErr])
      (fun _ => by norm_num [ckksTotalSumsErr])
      (fun _ => hsub) (fun _ => hsub) (fun _ => hsub) (fun _ => hsub) (fun _ => hsub)) ?_
    simp only [(by decide : (2 : ℕ) ≠ 0), ↓reduceIte]
    simpa only [← add_mul, ← Nat.cast_add] using
      witTS_weighted_lt_one (2 ^ 2 + 2 ^ 2 + 2 ^ 2 + 52 * 2 ^ 2 + (2 - 1) * 52 * 2 ^ 2)
        (by decide)
  · exact succProbability_ckksInnerProductDecodeErrorGame_shift_eq_one
      (B_ksk := 7) (B_s := 7) (M₁ := 4) (M₂ := 2) (E₁ := 4 * 7) (E₂ := 4 * 7) (by decide) 1 52
      (by norm_num) (by norm_num) (by decide) (fun _ => by decide) law law law law rot z₁ z₂ shift
      (1 / 100)
      (fun j => by
        simp only [shift, witTS_embedInt_zsmul, Δ₁]
        exact (show ∀ i : Fin 2,
          ‖(![1, 3] : Fin 2 → ℂ) i + ((2 ^ 22 : ℝ) : ℂ)⁻¹ * ((2 ^ 22 : ℤ) : ℂ)‖ ≤ 4 from
          Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩) j)
      hz₂
      (by
        simp only [shift, witTS_embedInt_zsmul, Δ₁, Δ', ckksTotalSumsErr, h0c, norm_zero]
        norm_num)
      (by
        simp only [shift, witTS_embedInt_zsmul, Δ₁, Δ', ckksTotalSumsErr, h0c, hsum]
        norm_num)
      witTSCoinLaw_supp hemb hemb witTSCoinLaw_supp (fun _ => witTSCoinLaw_supp)
  · rw [ckksInnerProductDecodeErrorGame, dite_eq_left rfl]
    exact Game.succProbability_pure_false

-- Closed exact BGV `2 × 2` CRT packed inner product at `m = 2, d = 4, t = 17, ζ = 2`
-- (`q = 2 ^ 24, b = 1, ℓ = 24`) on non-constant `A = ![![1, 2], ![3, 0]]`,
-- `B = ![![2, 1], ![1, 4]]`
-- (distinct row sums `4, 3`, grand inner product `7 ≠ 0`): sub-Gaussian `< 1`, exact `= 1` under
-- `⌊q / 17⌋ • 1` error shift (`q % 17 = 1`), and `m = 1, t = 5, k = 0` rotation-free boundary.
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim17 : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let hprim5 : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let A : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 2], ![3, 0]]
    let B : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![2, 1], ![1, 4]]
    let A₁ : Fin 2 → Fin (2 ^ 1 / 2) → ZMod 5 := ![![1], ![2]]
    let B₁ : Fin 2 → Fin (2 ^ 1 / 2) → ZMod 5 := ![![2], ![1]]
    let law := witTSCoinLaw (2 ^ 2)
    let rot : Fin (2 - 1) → PMF (Negacyclic ℤ (2 ^ 2)) := fun _ => law
    let sLaw : PMF (Negacyclic (ZMod (2 ^ 24)) (2 ^ 2)) := law.map castPoly
    let sLaw1 : PMF (Negacyclic (ZMod (2 ^ 20)) (2 ^ 1)) :=
      PMF.pure (castPoly (Negacyclic.ofCoeffs ![0, 1]))
    (∑ c : Fin (2 ^ 2 / 2), A 0 c * B 0 c) ≠ (∑ c : Fin (2 ^ 2 / 2), A 1 c * B 1 c) ∧
      (bgvInnerProductDecodeErrorGame (q := 2 ^ 24) (by decide) 2 hprim17 1 24 sLaw law law law
        law rot A B).succProbability < 1 ∧
      (bgvInnerProductDecodeErrorGame (q := 2 ^ 24) (by decide) 2 hprim17 1 24 sLaw
        (law.map (· + ((2 ^ 24 / 17 : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ 2)))) law law law rot
        A B).succProbability = 1 ∧
      (bgvInnerProductDecodeErrorGame (q := 2 ^ 20) (by decide) 2 hprim5 1 20 sLaw1
        (PMF.pure 1) (PMF.pure 1) (PMF.pure 1) (PMF.pure 1) Fin.elim0 A₁ B₁).succProbability =
        0 := by
  intro _ _ hprim17 hprim5 A B A₁ B₁ law rot sLaw sLaw1
  have hsub : ∀ i : Fin (2 ^ 2),
      HasSubgaussianMGF (fun x => (witTSCoinVal x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure :=
    fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hlt : (bgvInnerProductDecodeErrorGame (q := 2 ^ 24) (by decide) 2 hprim17 1 24 sLaw law law
      law law rot A B).succProbability < 1 := by
    refine lt_of_le_of_lt (succProbability_bgvInnerProductDecodeErrorGame_le_of_subgaussian
      (B_ksk := 7) (B_e1 := 7) (B_e2 := 7) (by decide) 2 hprim17 1 24 (by decide) sLaw
      witTSCoinVal _ 1 witTSCoinVal _ 1 witTSCoinVal _ 1 witTSCoinVal _ 1 witTSCoinVal _ 1 A B
      (by norm_num) hsub hsub hsub (fun _ => hsub) hsub) ?_
    simpa only [← add_mul, ← Nat.cast_add] using
      witTS_weighted_lt_one (2 ^ 2 + 2 ^ 2 + 24 * 2 ^ 2 + (2 - 1) * 24 * 2 ^ 2 + 24 * 2 ^ 2)
        (by decide)
  have heq : (bgvInnerProductDecodeErrorGame (q := 2 ^ 24) (by decide) 2 hprim17 1 24 sLaw
      (law.map (· + ((2 ^ 24 / 17 : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ 2)))) law law law rot
      A B).succProbability = 1 :=
    succProbability_bgvInnerProductDecodeErrorGame_shift_eq_one
      (B_ksk := 7) (B_e1 := 7) (B_e2 := 7) (by decide) 2 hprim17 1 24 (by decide) sLaw
      law law law law rot A B 1 Negacyclic.abs_one_coeffs_le
      (by
        dsimp only
        rw [map_sub, RingEquiv.apply_symm_apply, show castPoly (q := 17) (1 : Negacyclic ℤ 4) = 1
          from map_one _, show ((2 ^ 24 : ℕ) : ZMod 17) = 1 by decide, one_smul]
        simp only [Pi.sub_apply, map_one, Pi.one_apply, A, B]
        decide)
      (by norm_num) witTSCoinLaw_supp witTSCoinLaw_supp witTSCoinLaw_supp
      (fun _ => witTSCoinLaw_supp) witTSCoinLaw_supp
  have hp : (PMF.pure (1 : Negacyclic ℤ 2)).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (1 : ℤ)} ≤
      (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ h =>
      (PMF.mem_support_pure_iff _ _).mp h ▸ Negacyclic.abs_one_coeffs_le
  have h0 : (bgvInnerProductDecodeErrorGame (q := 2 ^ 20) (by decide) 2 hprim5 1 20 sLaw1
      (PMF.pure 1) (PMF.pure 1) (PMF.pure 1) (PMF.pure 1) Fin.elim0 A₁ B₁).succProbability = 0 :=
    le_antisymm
      (by
        simpa only [mul_zero, Finset.sum_eq_zero (fun (r : Fin (1 - 1)) _ => r.elim0),
          add_zero] using
          succProbability_bgvInnerProductDecodeErrorGame_le
            (B_ksk := 1) (B_e1 := 1) (B_e2 := 1) (by decide) 2 hprim5 1 20 (by decide) sLaw1
            (PMF.pure 1) (PMF.pure 1) (PMF.pure 1) (PMF.pure 1) Fin.elim0 A₁ B₁ (by norm_num)
            0 0 0 0 Fin.elim0 hp hp hp (fun r => r.elim0) hp)
      (by simp)
  exact ⟨by decide, hlt, heq, h0⟩

end Cslib.Crypto.RLWE
