/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHEGates
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHEKeyLaw
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Algebra.FiniteMagnitude
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Key TFHE Full-PBS, Binary-Gate, and Boolean-Circuit Failure Games

Probabilistic decoding-error bounds, independent sub-Gaussian key-error specializations, and exact
`= 1` half-modulus shift sharpness for the chainable `k`-party multi-key TFHE bootstrapping loop
of `CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHEGates`, reusing `mkTFHEEvalKeyLaw`,
`toOuterMeasure_mkTFHEEvalKey_bind_le`, `toOuterMeasure_ebErr_subgaussian_le`, and
`toOuterMeasure_bkErr_subgaussian_le` from
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHEKeyLaw`, and tail-peel helpers from
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise` (background:
[ChenChillottiSong2019], [ChillottiGamaGeorgievaIzabachene2016],
[AsharovJainLopezAltTromerVaikuntanathanWichs2012], [GentrySahaiWaters2013], [Hoeffding1963],
[Vershynin2018]):

1. **Full evaluation-key law (`MKTFHEFullEvalKey`, `mkTFHEFullEvalKeyLaw`):** extends
   `MKTFHEEvalKey` and `mkTFHEEvalKeyLaw` with per-party `TFHE.LWEKeySwitchKey` samples encrypted
   under `TFHE.binarySecret q (s_in i)` from caller-supplied error laws `kskErrLaw`.
2. **Full-PBS failure game (`mkFullPBSDecodeErrorGame`,
   `succProbability_mkFullPBSDecodeErrorGame_le`,
   `succProbability_mkFullPBSDecodeErrorGame_le_of_subgaussian`,
   `succProbability_mkFullPBSDecodeErrorGame_halfModulus_eq_one`,
   `succProbability_mkFullPBSDecodeErrorGame_mod_zero_eq_one`):** nine-tail union bound over
   LWE-secret Hamming weight, RLWE secrets, input error, uni-encryption randomness, PK/BK/KSK
   errors, and scalar smudging noise (with all premises and tails guarded on `p ≠ 1 →` and the
   bound collapsing to `0` at `p = 1`); sub-Gaussian specialization with zero-proxy convention;
   exact `= 1` failure under an input error shift by `q / 2` when `[NeZero p]`, `2 * d ∣ q`, and
   `outMsg ≠ -outMsg`; and a zero-hypothesis `= 1` failure theorem at `p = 0` for `outMsg ≠ 0`.
3. **Bootstrapped binary-gate failure game (`mkBootBinGateErrorGame`,
   `succProbability_mkBootBinGateErrorGame_le`,
   `succProbability_mkBootBinGateErrorGame_le_of_subgaussian`):** covers all three
   `TFHE.BootBinGate` operations (`.and`, `.or`, `.xor`) using one shared evaluation key.
4. **Shared-key Boolean-circuit failure game (`mkBootCircuitErrorGame`,
   `succProbability_mkBootCircuitErrorGame_le`,
   `succProbability_mkBootCircuitErrorGame_le_of_subgaussian`):** depth-independent nine-tail and
   sub-Gaussian bounds for arbitrary De Morgan circuits evaluated under `mkBootInterpretation` with
   one reused key tuple (making no false independence assumption across gates) and per-output
   smudging noise `e_sm : Fin n_out → Fin k → ℤ`. Empty-output circuits (`n_out = 0`) collapse
   vacuously to `0` with all premises and tail charges gated on `0 < n_out →`.

## Scope

* All bounds feed the deterministic worst-case `ℓ_∞` budgets of `mkFullPBS_correct`,
  `encryptsBool_mkBootBinGate`, and `mkDecodeBool_circuit_eval`; no variance-based blind-rotation
  bound is proved here.
* **Zero-proxy convention:** the sub-Gaussian specializations require no positivity assumption on
  `(σ_b, σ_d, σ_f, σ_ks) : ℝ≥0`; at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, yielding the
  trivial per-coordinate factor `2 * exp 0 = 2`.
* **Circuit boundary:** `mkBootCircuitErrorGame` gates all premises and tail charges on
  `0 < n_out →`; circuits with `0 < n_out` that contain only `.const` and `.not` gates also do not
  internally require `8 ∣ q` or bootstrapping keys, though the circuit theorem keeps the uniform
  `0 < n_out →` guard for simplicity.
* `succProbability_mkFullPBSDecodeErrorGame_le` and `_le_of_subgaussian` assume `[NeZero p]`
  because at `p = 0`, `ZMod.modulusSwitch 0` is identically `0` (handled unconditionally by
  `succProbability_mkFullPBSDecodeErrorGame_mod_zero_eq_one` for `outMsg ≠ 0`). At `p = 1`,
  `ZMod 1` is a subsingleton so decoding never fails; all hypotheses and tail charges are guarded
  on `p ≠ 1 →` and the bound collapses to `0`.
* `succProbability_mkFullPBSDecodeErrorGame_halfModulus_eq_one` also assumes `[NeZero p]` so that
  the budget term `2 * (p - 1) * (q % p)` never underflows at `p = 0`.
* Gadget completeness hypotheses `hq_g` and `hq_ks` are guarded on `k ≠ 0 →`, matching
  `ValidMKEvalKeys`.
* Probabilistic input-distribution modeling, RNS/NTT execution, distributed key generation, and
  computational or circular security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKTFHEFullEvalKey`: extends `MKTFHEEvalKey` with per-party LWE
  key-switching keys.
* `Cslib.Crypto.RLWE.MultiKey.mkTFHEFullEvalKeyLaw`: joint sampling law extending
  `mkTFHEEvalKeyLaw` with uniform LWE key-switching masks and caller-supplied `kskErrLaw`.
* `Cslib.Crypto.RLWE.MultiKey.mkFullPBSDecodeErrorGame`: decoding-failure game for `mkFullPBS`
  with 1-round smudged scalar LWE partial decryption.
* `Cslib.Crypto.RLWE.MultiKey.mkBootBinGateErrorGame`: decoding-failure game for `mkBootBinGate`
  (`.and`, `.or`, `.xor`).
* `Cslib.Crypto.RLWE.MultiKey.mkBootCircuitErrorGame`: shared-key decoding-failure game for
  arbitrary-depth De Morgan circuits evaluated under `mkBootInterpretation`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkFullPBSDecodeErrorGame_le`: nine-tail union bound
  on `mkFullPBSDecodeErrorGame` (guarded on `p ≠ 1`).
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkFullPBSDecodeErrorGame_le_of_subgaussian`:
  exponential `ℓ_∞` bound on `mkFullPBSDecodeErrorGame` under independent sub-Gaussian key errors
  (guarded on `p ≠ 1`).
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkFullPBSDecodeErrorGame_halfModulus_eq_one`: exact
  `= 1` failure of `mkFullPBSDecodeErrorGame` under an odd-free `2 * d ∣ q` half-modulus shift
  (`[NeZero p]`).
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkFullPBSDecodeErrorGame_mod_zero_eq_one`: exact
  `= 1` failure of `mkFullPBSDecodeErrorGame` at `p = 0` for any `outMsg ≠ 0` with no noise or key
  hypotheses.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBootBinGateErrorGame_le`: nine-tail union bound on
  `mkBootBinGateErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBootBinGateErrorGame_le_of_subgaussian`:
  exponential `ℓ_∞` bound on `mkBootBinGateErrorGame` under independent sub-Gaussian key errors.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBootCircuitErrorGame_le`: depth-independent
  nine-tail union bound on `mkBootCircuitErrorGame` (guarded on `0 < n_out`).
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBootCircuitErrorGame_le_of_subgaussian`:
  depth-independent exponential `ℓ_∞` bound on `mkBootCircuitErrorGame` under independent
  sub-Gaussian key errors (guarded on `0 < n_out`).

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
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13--30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Full Multi-Key Evaluation Key Law and Shared Tail Peel -/

/-- Full `k`-party multi-key TFHE evaluation key bundle: pairs `MKTFHEEvalKey` with per-party LWE
key-switching keys returning from `(s i).coeffs` back to `TFHE.binarySecret q (s_in i)`. -/
structure MKTFHEFullEvalKey (k d q ℓ n ℓ_ks : ℕ) where
  /-- Shared CRS vectors, public keys, and uni-encryption bootstrapping keys. -/
  base : MKTFHEEvalKey k d q ℓ n
  /-- Per-party LWE key-switching keys. -/
  ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks

/-- Joint sampling law for `MKTFHEFullEvalKey`: delegates `(crsA, crsA', pk, bk)` to
`mkTFHEEvalKeyLaw`, then samples uniform LWE key-switching masks and `e_ksk ← kskErrLaw` to build
each party's `TFHE.LWEKeySwitchKey`. -/
@[expose] noncomputable def mkTFHEFullEvalKeyLaw {k d q ℓ n ℓ_ks : ℕ} [NeZero q] (b b_ks : ℕ)
    (s : Fin k → Negacyclic ℤ d) (s_in : Fin k → Fin n → Bool)
    (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ)) :
    PMF (MKTFHEFullEvalKey k d q ℓ n ℓ_ks) := do
  let base ← mkTFHEEvalKeyLaw b s s_in rLaw ebLaw edLaw efLaw
  let a_ks ← PMF.uniformOfFintype (Fin k → Fin d → Fin ℓ_ks → Fin n → ZMod q)
  let e_ksk ← kskErrLaw
  pure
    { base := base
      ksk := fun i =>
        ⟨fun j t =>
          TFHE.lweEncrypt (TFHE.binarySecret q (s_in i)) (a_ks i j t)
            ((2 ^ (t.val * b_ks) : ZMod q) * (castPoly (q := q) (s i)).coeffs j +
              (e_ksk i j t : ZMod q))⟩ }

private theorem toOuterMeasure_mkTFHEFull_bind_le {k d q ℓ n ℓ_ks : ℕ} [NeZero q] {Sm : Type}
    (b b_ks B_s B_r B_b B_d B_f B_ks : ℕ)
    (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ))
    (smLaw : PMF Sm) (goodSm : Sm → Prop)
    (badSIn : Set (Fin k → Fin n → Bool))
    (δ_sIn δ_s δ_r δ_b δ_d δ_f δ_ks δ_sm δ_rest : ℝ≥0)
    (ev : Set Bool)
    (cont : (Fin k → Fin n → Bool) → (Fin k → Negacyclic ℤ d) →
      MKTFHEFullEvalKey k d q ℓ n ℓ_ks → Sm → PMF Bool)
    (hsIn : sInLaw.toOuterMeasure badSIn ≤ δ_sIn)
    (hs : sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hr : rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (heb : ebLaw.toOuterMeasure {eb | ¬ ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hed : edLaw.toOuterMeasure {ed | ¬ ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hef : efLaw.toOuterMeasure {ef | ¬ ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f)
    (hks : kskErrLaw.toOuterMeasure {ek | ¬ ∀ i j t, |ek i j t| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hsm : smLaw.toOuterMeasure {e_sm | ¬ goodSm e_sm} ≤ δ_sm)
    (hgood : ∀ s_in s ek e_sm, s_in ∉ badSIn →
      ValidMKEvalKeys b b_ks B_s B_r B_b B_d B_f B_ks
        ek.base.crsA ek.base.crsA' s s_in ek.base.pk ek.base.bk ek.ksk →
      goodSm e_sm →
      (cont s_in s ek e_sm).toOuterMeasure ev ≤ δ_rest) :
    ((do
      let s_in ← sInLaw
      let s ← sLaw
      let ek ← mkTFHEFullEvalKeyLaw b b_ks s s_in rLaw ebLaw edLaw efLaw kskErrLaw
      let e_sm ← smLaw
      cont s_in s ek e_sm).toOuterMeasure ev).toNNReal ≤
      δ_sIn + δ_s + δ_r + δ_b + δ_d + δ_f + δ_ks + δ_sm + δ_rest := by
  have houter :
      (do
        let s_in ← sInLaw
        let s ← sLaw
        let ek ← mkTFHEFullEvalKeyLaw b b_ks s s_in rLaw ebLaw edLaw efLaw kskErrLaw
        let e_sm ← smLaw
        cont s_in s ek e_sm).toOuterMeasure ev ≤
      ((δ_sIn + (δ_s + (δ_r + (δ_b + (δ_d + (δ_f + (δ_ks + (δ_sm + δ_rest))))))) : ℝ≥0) :
        ℝ≥0∞) := by
    simp only [mkTFHEFullEvalKeyLaw, pmf_norm]
    refine ThresholdFHE.toOuterMeasure_bind_tail_le sInLaw _ (· ∉ badSIn) ev
      (by simpa only [not_not, Set.ofPred_mem_eq] using hsIn) fun s_in hs_in => ?_
    refine ThresholdFHE.toOuterMeasure_bind_tail_le sLaw _
      (fun s => ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)) ev hs fun s hs' => ?_
    rw [← ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    refine (ENNReal.coe_le_coe.mpr <|
      toOuterMeasure_mkTFHEEvalKey_bind_le b B_r B_b B_d B_f s s_in rLaw ebLaw edLaw efLaw
        δ_r δ_b δ_d δ_f (δ_ks + (δ_sm + δ_rest)) ev _ hr heb hed hef
        fun base ⟨eb, r, ed, ef, hpk, heb', hbk, hr', hed', hef'⟩ => ?_).trans_eq
      (congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (by ac_rfl))
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_ks => ?_
    refine ThresholdFHE.toOuterMeasure_bind_tail_le kskErrLaw _
      (fun ek => ∀ i j t, |ek i j t| ≤ (B_ks : ℤ)) ev hks fun e_ksk hksk' => ?_
    refine ThresholdFHE.toOuterMeasure_bind_tail_le smLaw _ goodSm ev hsm fun e_sm hsm' => ?_
    exact hgood s_in s _ e_sm hs_in
      ⟨hq_g, hq_ks, hs', ⟨eb, hpk, heb'⟩, ⟨r, ed, ef, hbk, hr', hed', hef'⟩,
        ⟨e_ksk, fun _ _ _ => TFHE.phase_lweEncrypt _ _ _, hksk'⟩⟩
      hsm'
  refine (?_ : _ ≤ δ_sIn + (δ_s + (δ_r + (δ_b + (δ_d + (δ_f + (δ_ks + (δ_sm + δ_rest))))))))
    |>.trans_eq (by ac_rfl)
  ennreal_to_nnreal using houter

private theorem toOuterMeasure_kskErr_subgaussian_le {k d ℓ_ks : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin k × Fin d × Fin ℓ_ks → PMF Ω) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ idx).toMeasure) :
    ((PMF.pi μ).map fun ω i j t => val (ω (i, j, t))).toOuterMeasure
        {e | ¬ ∀ i j t, |e i j t| ≤ (B : ℤ)} ≤
      Real.toNNReal ((k * d * ℓ_ks : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  refine (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub _ _
    fun ω hω hall => absurd (fun i j t => hall (i, j, t)) hω).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]

/-! ### 2. Full-PBS Decoding-Error Game, Sub-Gaussian Tails, and Half-Modulus Sharpness -/

/-- Decoding-error game for chainable `k`-party `mkFullPBS`: samples secrets `(s_in, s)`, full
evaluation key `ek` via `mkTFHEFullEvalKeyLaw`, scalar smudging noise `e_sm`, uniform `k`-party
LWE mask `a_lwe`, and input error `e_in`; runs `mkFullPBS`, combines `mkLWEPartial` shares via
`mkLWECombine`, and returns `true` iff `ZMod.modulusSwitch p` disagrees with `outMsg`. -/
@[expose] noncomputable def mkFullPBSDecodeErrorGame {k d q ℓ n ℓ_ks p : ℕ} [NeZero d] [NeZero q]
    (b b_ks : ℕ) (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF ℤ) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ)) (smLaw : PMF (Fin k → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let s ← sLaw
  let ek ← mkTFHEFullEvalKeyLaw b b_ks s s_in rLaw ebLaw edLaw efLaw kskErrLaw
  let e_sm ← smLaw
  let a_lwe ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
  let e_in ← inErrLaw
  let b_lwe : ZMod q := (∑ i, a_lwe i ⬝ᵥ TFHE.binarySecret q (s_in i)) +
    (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
  let ct := mkFullPBS b b_ks ek.base.crsA ek.base.crsA' ek.base.pk ek.base.bk ek.ksk f
    ⟨a_lwe, b_lwe⟩
  pure (decide (ZMod.modulusSwitch p
    (mkLWECombine ct fun i => mkLWEPartial i ct (TFHE.binarySecret q (s_in i)) (e_sm i)) ≠
    outMsg))

/-- Nine-tail union bound on `mkFullPBSDecodeErrorGame`: assumes `[NeZero p]`, and when `p = 1`
`ZMod 1` is a subsingleton so all premises and tails are guarded on `p ≠ 1 →` and the bound
collapses to `0`. -/
theorem succProbability_mkFullPBSDecodeErrorGame_le {k d q ℓ n ℓ_ks p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b b_ks W B_in B_s B_r B_b B_d B_f B_ks B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF ℤ) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ)) (smLaw : PMF (Fin k → ℤ))
    (hq_g : p ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq_ks : p ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : p ≠ 1 → TFHE.IsNegacyclicLUT d q f)
    (m : ZMod (2 * d)) (outMsg : ZMod p)
    (hfm : p ≠ 1 → f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (htol : p ≠ 1 → ∀ δ : ℤ, |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in +
        (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q + (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget : p ≠ 1 → 2 * p * (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks +
      k * B_sm) + 2 * (p - 1) * (q % p) < q)
    (δ_sIn δ_s δ_in δ_r δ_b δ_d δ_f δ_ks δ_sm : ℝ≥0)
    (hsIn : p ≠ 1 → sInLaw.toOuterMeasure {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W} ≤ δ_sIn)
    (hs : p ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : p ≠ 1 → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hr : p ≠ 1 → rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (heb : p ≠ 1 → ebLaw.toOuterMeasure {eb | ¬ ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hed : p ≠ 1 → edLaw.toOuterMeasure {ed | ¬ ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hef : p ≠ 1 → efLaw.toOuterMeasure {ef | ¬ ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f)
    (hks : p ≠ 1 → kskErrLaw.toOuterMeasure {ek | ¬ ∀ i j t, |ek i j t| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hsm : p ≠ 1 → smLaw.toOuterMeasure {e_sm | ¬ ∀ i, |e_sm i| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (mkFullPBSDecodeErrorGame b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw kskErrLaw smLaw
      f m outMsg).succProbability ≤
      if p = 1 then 0 else δ_sIn + δ_s + δ_r + δ_b + δ_d + δ_f + δ_ks + δ_sm + δ_in := by
  by_cases hp1 : p = 1
  · subst hp1
    simp only [↓reduceIte]
    have hgame : mkFullPBSDecodeErrorGame b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw
        kskErrLaw smLaw f m outMsg = PMF.pure false := by
      have heq (x : ZMod 1) : x = outMsg := Subsingleton.elim x outMsg
      simp [mkFullPBSDecodeErrorGame, heq, pmf_norm, _root_.PMF.bind_const]
    rw [hgame, Game.succProbability_pure_false]
  · simp only [hp1, ↓reduceIte]
    change ((mkFullPBSDecodeErrorGame b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw kskErrLaw
      smLaw f m outMsg) true).toNNReal ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton]
    refine toOuterMeasure_mkTFHEFull_bind_le b b_ks B_s B_r B_b B_d B_f B_ks
      (hq_g hp1) (hq_ks hp1) sInLaw sLaw rLaw ebLaw edLaw efLaw kskErrLaw smLaw
      (fun e_sm => ∀ i, |e_sm i| ≤ (B_sm : ℤ)) _
      δ_sIn δ_s δ_r δ_b δ_d δ_f δ_ks δ_sm δ_in {true} _ (hsIn hp1) (hs hp1) (hr hp1) (heb hp1)
      (hed hp1) (hef hp1) (hks hp1) (hsm hp1) fun s_in s ek e_sm hs_in hkeys hsm' => ?_
    have hW : ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ) ≤ W := by exact_mod_cast not_not.mp hs_in
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_lwe =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ (fun e => |e| ≤ (B_in : ℤ)) {true}
        (err := (0 : ℝ≥0)) (hin hp1) fun e_in he_in => ?_).trans (by simp)
    have hE : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast he_in
    let b_lwe : ZMod q := (∑ i, a_lwe i ⬝ᵥ TFHE.binarySecret q (s_in i)) +
      (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
    obtain ⟨e_out, hout_ph, hout_bd⟩ := mkFullPBS_correct hkeys f (hf hp1) ⟨a_lwe, b_lwe⟩ m _ _
      (by simp [b_lwe, MKLWECiphertext.phase, mkLWEPhase])
      (TFHE.exists_abs_scaled_div_sub_le m hE) (fun δ hδ => htol hp1 δ (by linarith))
    have hsm_sum : |∑ i : Fin k, e_sm i| ≤ (k * B_sm : ℕ) := by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul] using
        Cslib.ForMathlib.Finset.abs_sum_le_card_mul Finset.univ fun i _ => hsm' i
    have he_tot : |e_out - ∑ i : Fin k, e_sm i| ≤
        ((mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks + k * B_sm : ℕ) : ℤ) :=
      by
      simpa only [Nat.cast_add] using (abs_sub e_out _).trans (add_le_add hout_bd hsm_sum)
    have hdec : ZMod.modulusSwitch p (mkLWECombine
        (mkFullPBS b b_ks ek.base.crsA ek.base.crsA' ek.base.pk ek.base.bk ek.ksk f ⟨a_lwe, b_lwe⟩)
        fun i => mkLWEPartial i
          (mkFullPBS b b_ks ek.base.crsA ek.base.crsA' ek.base.pk ek.base.bk ek.ksk f
            ⟨a_lwe, b_lwe⟩)
          (TFHE.binarySecret q (s_in i)) (e_sm i)) = outMsg := by
      rw [mkLWECombine_eq, hout_ph, hfm hp1, add_sub_assoc, ← Int.cast_sum, ← Int.cast_sub,
        show (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q) +
            ((e_out - ∑ i, e_sm i : ℤ) : ZMod q) =
          ((((q / p : ℕ) : ℤ) * (outMsg.val : ℤ) + (e_out - ∑ i, e_sm i) : ℤ) : ZMod q) by
          rw [← Int.cast_add, mul_comm]]
      exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq he_tot (hbudget hp1)
    dsimp only [b_lwe] at hdec ⊢
    rw [hdec, show (pure (decide (outMsg ≠ outMsg)) : PMF Bool) = PMF.pure _ from rfl,
      PMF.toOuterMeasure_pure_apply]
    simp

/-- Exponential decoding-failure bound for `mkFullPBSDecodeErrorGame` under independent
sub-Gaussian `(eb, ed, ef, e_ksk)` error coefficients (zero-proxy convention on `σ_* : ℝ≥0`),
guarded on `p ≠ 1 →`. -/
theorem succProbability_mkFullPBSDecodeErrorGame_le_of_subgaussian {k d q ℓ n ℓ_ks p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (b b_ks W B_in B_s B_r B_b B_d B_f B_ks B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF ℤ) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (val : Ω → ℤ) (μ_b : Fin k × Fin ℓ × Fin d → PMF Ω)
    (μ_d μ_f : Fin k × Fin n × Fin ℓ × Fin d → PMF Ω)
    (μ_ks : Fin k × Fin d × Fin ℓ_ks → PMF Ω) (σ_b σ_d σ_f σ_ks : ℝ≥0) (smLaw : PMF (Fin k → ℤ))
    (hsub_b : p ≠ 1 →
      ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_b ^ 2) (μ_b idx).toMeasure)
    (hsub_d : p ≠ 1 →
      ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_d ^ 2) (μ_d idx).toMeasure)
    (hsub_f : p ≠ 1 →
      ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_f ^ 2) (μ_f idx).toMeasure)
    (hsub_ks : p ≠ 1 →
      ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_ks ^ 2) (μ_ks idx).toMeasure)
    (hq_g : p ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq_ks : p ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : p ≠ 1 → TFHE.IsNegacyclicLUT d q f)
    (m : ZMod (2 * d)) (outMsg : ZMod p)
    (hfm : p ≠ 1 → f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (htol : p ≠ 1 → ∀ δ : ℤ, |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in +
        (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q + (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget : p ≠ 1 → 2 * p * (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks +
      k * B_sm) + 2 * (p - 1) * (q % p) < q)
    (δ_sIn δ_s δ_in δ_r δ_sm : ℝ≥0)
    (hsIn : p ≠ 1 → sInLaw.toOuterMeasure {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W} ≤ δ_sIn)
    (hs : p ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : p ≠ 1 → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hr : p ≠ 1 → rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (hsm : p ≠ 1 → smLaw.toOuterMeasure {e_sm | ¬ ∀ i, |e_sm i| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (mkFullPBSDecodeErrorGame b b_ks sInLaw sLaw inErrLaw rLaw
      ((PMF.pi μ_b).map fun ω j t => Negacyclic.ofCoeffs fun l => val (ω (j, t, l)))
      ((PMF.pi μ_d).map fun ω i j t => Negacyclic.ofCoeffs fun l => val (ω (i, j, t, l)))
      ((PMF.pi μ_f).map fun ω i j t => Negacyclic.ofCoeffs fun l => val (ω (i, j, t, l)))
      ((PMF.pi μ_ks).map fun ω i j t => val (ω (i, j, t))) smLaw f m outMsg).succProbability ≤
      if p = 1 then 0 else
        δ_sIn + δ_s + δ_r +
          Real.toNNReal ((k * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
          Real.toNNReal ((k * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_d + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_d : ℝ) ^ 2)))) +
          Real.toNNReal ((k * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_f + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_f : ℝ) ^ 2)))) +
          Real.toNNReal ((k * d * ℓ_ks : ℝ) *
            (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) +
          δ_sm + δ_in :=
  succProbability_mkFullPBSDecodeErrorGame_le b b_ks W B_in B_s B_r B_b B_d B_f B_ks B_sm
    sInLaw sLaw inErrLaw rLaw _ _ _ _ smLaw hq_g hq_ks f hf m outMsg hfm htol hbudget
    δ_sIn δ_s δ_in δ_r _ _ _ _ δ_sm hsIn hs hin hr
    (fun hp => toOuterMeasure_ebErr_subgaussian_le val μ_b σ_b B_b (hsub_b hp))
    (fun hp => toOuterMeasure_bkErr_subgaussian_le val μ_d σ_d B_d (hsub_d hp))
    (fun hp => toOuterMeasure_bkErr_subgaussian_le val μ_f σ_f B_f (hsub_f hp))
    (fun hp => toOuterMeasure_kskErr_subgaussian_le val μ_ks σ_ks B_ks (hsub_ks hp)) hsm

/-- Exact `= 1` failure of `mkFullPBSDecodeErrorGame` under the half-modulus input shift `q / 2`:
when `[NeZero p]`, `2 * d ∣ q`, `outMsg ≠ -outMsg`, and all secret/randomness/key-error/smudging
laws are supported within their thresholds, shifting the input error by `q / 2` forces decoding
failure with probability `1`. (For `p = 0`, see
`succProbability_mkFullPBSDecodeErrorGame_mod_zero_eq_one`.) -/
theorem succProbability_mkFullPBSDecodeErrorGame_halfModulus_eq_one {k d q ℓ n ℓ_ks p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b b_ks W B_s B_r B_b B_d B_f B_ks B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ)) (smLaw : PMF (Fin k → ℤ))
    (hdq : 2 * d ∣ q) (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hsIn_supp : ∀ s_in ∈ sInLaw.support, ∑ i, BitString.weight (s_in i) ≤ W)
    (hs_supp : ∀ s ∈ sLaw.support, ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ))
    (hr_supp : ∀ r ∈ rLaw.support, ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ))
    (heb_supp : ∀ eb ∈ ebLaw.support, ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ))
    (hed_supp : ∀ ed ∈ edLaw.support, ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ))
    (hef_supp : ∀ ef ∈ efLaw.support, ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ))
    (hks_supp : ∀ ek ∈ kskErrLaw.support, ∀ i j t, |ek i j t| ≤ (B_ks : ℤ))
    (hsm_supp : ∀ e_sm ∈ smLaw.support, ∀ i, |e_sm i| ≤ (B_sm : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hbudget : 2 * p * (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks +
      k * B_sm) + 2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 + (W : ℚ)) / 2 → f (m + (δ : ZMod (2 * d))) = f m) :
    (mkFullPBSDecodeErrorGame b b_ks sInLaw sLaw (PMF.pure ((q / 2 : ℕ) : ℤ)) rLaw ebLaw edLaw
      efLaw kskErrLaw smLaw f m outMsg).succProbability = 1 := by
  let g := mkFullPBSDecodeErrorGame b b_ks sInLaw sLaw (PMF.pure ((q / 2 : ℕ) : ℤ)) rLaw ebLaw
    edLaw efLaw kskErrLaw smLaw f m outMsg
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 := by
    refine toOuterMeasure_mkTFHEFull_bind_le b b_ks B_s B_r B_b B_d B_f B_ks hq_g hq_ks
      sInLaw sLaw rLaw ebLaw edLaw efLaw kskErrLaw smLaw (fun e_sm => ∀ i, |e_sm i| ≤ (B_sm : ℤ))
      {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W}
      0 0 0 0 0 0 0 0 0 {false} _
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsIn_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hr_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp heb_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hed_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hef_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hks_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsm_supp)
      fun s_in s ek e_sm hs_in hkeys hsm' => ?_
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_lwe => ?_
    refine (ThresholdFHE.toOuterMeasure_bind_tail_le (PMF.pure ((q / 2 : ℕ) : ℤ)) _
      (fun e => e = ((q / 2 : ℕ) : ℤ)) {false} (err := (0 : ℝ≥0))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (by simp))
      fun e_in he_in => ?_).trans (by simp)
    subst he_in
    have hW : ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ) ≤ W := by
      exact_mod_cast not_not.mp hs_in
    let ct_hm : MKLWECiphertext k n q :=
      ⟨a_lwe, (∑ i, a_lwe i ⬝ᵥ TFHE.binarySecret q (s_in i)) +
        (((m.val : ℤ) * (q / (2 * d) : ℕ) + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q)⟩
    obtain ⟨e_out, hout_ph, hout_bd⟩ := mkFullPBS_correct hkeys f hf ct_hm
      (m + (d : ZMod (2 * d))) _ 0 (by simp [ct_hm, MKLWECiphertext.phase, mkLWEPhase])
      (TFHE.exists_halfModulus_scaled_eq hdq m) fun δ hδ => by
        rw [add_right_comm, hf, hf, htol δ (by linarith)]
    have hsm_sum : |∑ i : Fin k, e_sm i| ≤ (k * B_sm : ℕ) := by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul] using
        Cslib.ForMathlib.Finset.abs_sum_le_card_mul Finset.univ fun i _ => hsm' i
    have he_tot : |e_out - ∑ i : Fin k, e_sm i| ≤
        ((mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks + k * B_sm : ℕ) : ℤ) :=
      by
      simpa only [Nat.cast_add] using (abs_sub e_out _).trans (add_le_add hout_bd hsm_sum)
    dsimp only [ct_hm] at hout_ph ⊢
    rw [mkLWECombine_eq, hout_ph, hf, hfm, add_sub_assoc, ← Int.cast_sum, ← Int.cast_sub,
      TFHE.modulusSwitch_neg_scaled_add_eq outMsg he_tot hbudget]
    simp [hne.symm]
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero <| by
    have htop := g.toOuterMeasure_ne_top {false}
    rw [← ENNReal.coe_toNNReal htop]
    exact ENNReal.coe_le_coe.mpr (hnn.trans (by simp))

/-- Exact `= 1` decoding failure of `mkFullPBSDecodeErrorGame` at `p = 0`: because
`ZMod.modulusSwitch 0` is identically `0`, any nonzero target `outMsg : ZMod 0` disagrees with the
decoded output on every draw, with no key, noise, or budget assumptions. -/
theorem succProbability_mkFullPBSDecodeErrorGame_mod_zero_eq_one {k d q ℓ n ℓ_ks : ℕ}
    [NeZero d] [NeZero q] (b b_ks : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF ℤ) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ)) (smLaw : PMF (Fin k → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod 0) (hne : outMsg ≠ 0) :
    (mkFullPBSDecodeErrorGame b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw kskErrLaw smLaw
      f m outMsg).succProbability = 1 := by
  have hgame : mkFullPBSDecodeErrorGame b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw
      kskErrLaw smLaw f m outMsg = PMF.pure true := by
    simp [mkFullPBSDecodeErrorGame, ZMod.modulusSwitch, hne.symm, pmf_norm, _root_.PMF.bind_const]
  rw [hgame, Game.succProbability_pure_true]

/-! ### 3. Bootstrapped Binary-Gate and Shared-Key Circuit Failure Games -/

/-- Decoding-failure game for a single multi-key bootstrapped binary gate (`and`, `or`, `xor`):
samples secrets, full evaluation key `ek`, scalar smudging noise `e_sm`, and two fresh encrypted
inputs encoding `(b₁, b₂)` with noises `(e₁, e₂)`, applies `mkBootBinGate`, and outputs `true` iff
`mkLWEDecodeBool` disagrees with `op.eval b₁ b₂`. -/
@[expose] noncomputable def mkBootBinGateErrorGame {k d q ℓ n ℓ_ks : ℕ} [NeZero d] [NeZero q]
    (b b_ks : ℕ) (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF (Fin 2 → ℤ)) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ)) (smLaw : PMF (Fin k → ℤ))
    (op : TFHE.BootBinGate) (b₁ b₂ : Bool) : Game := do
  let s_in ← sInLaw
  let s ← sLaw
  let ek ← mkTFHEFullEvalKeyLaw b b_ks s s_in rLaw ebLaw edLaw efLaw kskErrLaw
  let e_sm ← smLaw
  let a_in ← PMF.uniformOfFintype (Fin 2 → Fin k → Fin n → ZMod q)
  let e_in ← inErrLaw
  let ct₁ : MKLWECiphertext k n q :=
    ⟨a_in 0, (∑ j, a_in 0 j ⬝ᵥ TFHE.binarySecret q (s_in j)) +
      ((TFHE.boolPhase q b₁ + e_in 0 : ℤ) : ZMod q)⟩
  let ct₂ : MKLWECiphertext k n q :=
    ⟨a_in 1, (∑ j, a_in 1 j ⬝ᵥ TFHE.binarySecret q (s_in j)) +
      ((TFHE.boolPhase q b₂ + e_in 1 : ℤ) : ZMod q)⟩
  let ct_out := mkBootBinGate b b_ks ek.base.crsA ek.base.crsA' ek.base.pk ek.base.bk ek.ksk op
    ct₁ ct₂
  pure (decide (mkLWEDecodeBool q ct_out
    (fun i => mkLWEPartial i ct_out (TFHE.binarySecret q (s_in i)) (e_sm i)) ≠ op.eval b₁ b₂))

/-- Nine-tail union bound on `mkBootBinGateErrorGame` covering `.and`, `.or`, and `.xor`. -/
theorem succProbability_mkBootBinGateErrorGame_le {k d q ℓ n ℓ_ks : ℕ} [NeZero d] [NeZero q]
    (b b_ks W B_in B_s B_r B_b B_d B_f B_ks B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF (Fin 2 → ℤ)) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ)) (smLaw : PMF (Fin k → ℤ))
    (hq8 : 8 ∣ q) (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (op : TFHE.BootBinGate) (hmargin : op.marginOK d q B_in W)
    (hdec_budget : mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks +
      k * B_sm < q / 8)
    (b₁ b₂ : Bool) (δ_sIn δ_s δ_in δ_r δ_b δ_d δ_f δ_ks δ_sm : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W} ≤ δ_sIn)
    (hs : sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hr : rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (heb : ebLaw.toOuterMeasure {eb | ¬ ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hed : edLaw.toOuterMeasure {ed | ¬ ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hef : efLaw.toOuterMeasure {ef | ¬ ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f)
    (hks : kskErrLaw.toOuterMeasure {ek | ¬ ∀ i j t, |ek i j t| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hsm : smLaw.toOuterMeasure {e_sm | ¬ ∀ i, |e_sm i| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (mkBootBinGateErrorGame (q := q) b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw kskErrLaw
      smLaw op b₁ b₂).succProbability ≤
      δ_sIn + δ_s + δ_r + δ_b + δ_d + δ_f + δ_ks + δ_sm + δ_in := by
  change ((mkBootBinGateErrorGame b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw kskErrLaw
    smLaw op b₁ b₂) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine toOuterMeasure_mkTFHEFull_bind_le b b_ks B_s B_r B_b B_d B_f B_ks hq_g hq_ks
    sInLaw sLaw rLaw ebLaw edLaw efLaw kskErrLaw smLaw (fun e_sm => ∀ i, |e_sm i| ≤ (B_sm : ℤ)) _
    δ_sIn δ_s δ_r δ_b δ_d δ_f δ_ks δ_sm δ_in {true} _ hsIn hs hr heb hed hef hks hsm
    fun s_in s ek e_sm hs_in hkeys hsm' => ?_
  have hW : ∑ i, BitString.weight (s_in i) ≤ W := not_not.mp hs_in
  have hm_s : op.marginOK d q B_in (∑ i, BitString.weight (s_in i)) := by
    cases op <;> unfold TFHE.BootBinGate.marginOK at hmargin ⊢ <;> nlinarith
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
    (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ (fun e => ∀ i, |e i| ≤ (B_in : ℤ)) {true}
      (err := (0 : ℝ≥0)) hin fun e_in he_in => ?_).trans (by simp)
  have hok := mkLWEDecodeBool_of_encryptsBool e_sm hsm' hdec_budget
    (encryptsBool_mkBootBinGate hq8 hkeys op hm_s (b₁ := b₁) (b₂ := b₂)
      (ct₁ := ⟨a_in 0, (∑ j, a_in 0 j ⬝ᵥ TFHE.binarySecret q (s_in j)) +
        ((TFHE.boolPhase q b₁ + e_in 0 : ℤ) : ZMod q)⟩)
      (ct₂ := ⟨a_in 1, (∑ j, a_in 1 j ⬝ᵥ TFHE.binarySecret q (s_in j)) +
        ((TFHE.boolPhase q b₂ + e_in 1 : ℤ) : ZMod q)⟩)
      ⟨e_in 0, by simp [MKLWECiphertext.phase, mkLWEPhase], he_in 0⟩
      ⟨e_in 1, by simp [MKLWECiphertext.phase, mkLWEPhase], he_in 1⟩)
  dsimp only
  rw [hok, show (pure (decide (op.eval b₁ b₂ ≠ op.eval b₁ b₂)) : PMF Bool) = PMF.pure _ from rfl,
    PMF.toOuterMeasure_pure_apply]
  simp

/-- Exponential failure bound on `mkBootBinGateErrorGame` under independent sub-Gaussian
`(eb, ed, ef, e_ksk)` error coefficients (zero-proxy convention on `σ_* : ℝ≥0`). -/
theorem succProbability_mkBootBinGateErrorGame_le_of_subgaussian {k d q ℓ n ℓ_ks : ℕ}
    [NeZero d] [NeZero q] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (b b_ks W B_in B_s B_r B_b B_d B_f B_ks B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF (Fin 2 → ℤ)) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (val : Ω → ℤ) (μ_b : Fin k × Fin ℓ × Fin d → PMF Ω)
    (μ_d μ_f : Fin k × Fin n × Fin ℓ × Fin d → PMF Ω)
    (μ_ks : Fin k × Fin d × Fin ℓ_ks → PMF Ω) (σ_b σ_d σ_f σ_ks : ℝ≥0) (smLaw : PMF (Fin k → ℤ))
    (hsub_b : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_b ^ 2) (μ_b idx).toMeasure)
    (hsub_d : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_d ^ 2) (μ_d idx).toMeasure)
    (hsub_f : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_f ^ 2) (μ_f idx).toMeasure)
    (hsub_ks : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_ks ^ 2) (μ_ks idx).toMeasure)
    (hq8 : 8 ∣ q) (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (op : TFHE.BootBinGate) (hmargin : op.marginOK d q B_in W)
    (hdec_budget : mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks +
      k * B_sm < q / 8)
    (b₁ b₂ : Bool) (δ_sIn δ_s δ_in δ_r δ_sm : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W} ≤ δ_sIn)
    (hs : sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hr : rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (hsm : smLaw.toOuterMeasure {e_sm | ¬ ∀ i, |e_sm i| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (mkBootBinGateErrorGame (q := q) b b_ks sInLaw sLaw inErrLaw rLaw
      ((PMF.pi μ_b).map fun ω j t => Negacyclic.ofCoeffs fun l => val (ω (j, t, l)))
      ((PMF.pi μ_d).map fun ω i j t => Negacyclic.ofCoeffs fun l => val (ω (i, j, t, l)))
      ((PMF.pi μ_f).map fun ω i j t => Negacyclic.ofCoeffs fun l => val (ω (i, j, t, l)))
      ((PMF.pi μ_ks).map fun ω i j t => val (ω (i, j, t))) smLaw op b₁ b₂).succProbability ≤
      δ_sIn + δ_s + δ_r +
        Real.toNNReal ((k * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
        Real.toNNReal ((k * n * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_d + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_d : ℝ) ^ 2)))) +
        Real.toNNReal ((k * n * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_f + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_f : ℝ) ^ 2)))) +
        Real.toNNReal ((k * d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) +
        δ_sm + δ_in :=
  succProbability_mkBootBinGateErrorGame_le b b_ks W B_in B_s B_r B_b B_d B_f B_ks B_sm
    sInLaw sLaw inErrLaw rLaw _ _ _ _ smLaw hq8 hq_g hq_ks op hmargin hdec_budget b₁ b₂
    δ_sIn δ_s δ_in δ_r _ _ _ _ δ_sm hsIn hs hin hr
    (toOuterMeasure_ebErr_subgaussian_le val μ_b σ_b B_b hsub_b)
    (toOuterMeasure_bkErr_subgaussian_le val μ_d σ_d B_d hsub_d)
    (toOuterMeasure_bkErr_subgaussian_le val μ_f σ_f B_f hsub_f)
    (toOuterMeasure_kskErr_subgaussian_le val μ_ks σ_ks B_ks hsub_ks) hsm

/-- Shared-key decoding-failure game for an arbitrary De Morgan Boolean circuit `c`: samples
`(s_in, s)`, one shared full evaluation key `ek` via `mkTFHEFullEvalKeyLaw`, per-output smudging
noise `e_sm : Fin n_out → Fin k → ℤ`, and `n_in` fresh encrypted inputs encoding `inputs`;
evaluates `c` under `mkBootInterpretation` and returns `true` iff some output fails
`mkLWEDecodeBool`. -/
@[expose] noncomputable def mkBootCircuitErrorGame {k d q ℓ n ℓ_ks n_in n_out : ℕ}
    [NeZero d] [NeZero q] (b b_ks : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF (Fin n_in → ℤ)) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ)) (smLaw : PMF (Fin n_out → Fin k → ℤ))
    (inputs : Fin n_in → Bool) (c : Circuit Boolean.signature n_in n_out) : Game := do
  let s_in ← sInLaw
  let s ← sLaw
  let ek ← mkTFHEFullEvalKeyLaw b b_ks s s_in rLaw ebLaw edLaw efLaw kskErrLaw
  let e_sm ← smLaw
  let a_in ← PMF.uniformOfFintype (Fin n_in → Fin k → Fin n → ZMod q)
  let e_in ← inErrLaw
  let cts i : MKLWECiphertext k n q :=
    ⟨a_in i, (∑ j, a_in i j ⬝ᵥ TFHE.binarySecret q (s_in j)) +
      ((TFHE.boolPhase q (inputs i) + e_in i : ℤ) : ZMod q)⟩
  pure (decide (∃ j : Fin n_out,
    let ct_out := c.eval (mkBootInterpretation b b_ks ek.base.crsA ek.base.crsA'
      ek.base.pk ek.base.bk ek.ksk) cts j
    mkLWEDecodeBool q ct_out
      (fun i => mkLWEPartial i ct_out (TFHE.binarySecret q (s_in i)) (e_sm j i)) ≠
      c.eval Boolean.interpretation inputs j))

/-- Depth-independent nine-tail union bound on `mkBootCircuitErrorGame`, valid for a single shared
evaluation key reused across all gates, with per-output smudging noise `e_sm : Fin n_out → Fin k →
ℤ`. When `n_out = 0`, the game returns `false` unconditionally, so all premises and tail charges are
guarded on `0 < n_out →` and the bound collapses to `0`. -/
theorem succProbability_mkBootCircuitErrorGame_le {k d q ℓ n ℓ_ks n_in n_out : ℕ}
    [NeZero d] [NeZero q] (b b_ks W B_init B_s B_r B_b B_d B_f B_ks B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF (Fin n_in → ℤ)) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Fin d → Fin ℓ_ks → ℤ)) (smLaw : PMF (Fin n_out → Fin k → ℤ))
    (hq8 : 0 < n_out → 8 ∣ q)
    (hq_g : 0 < n_out → k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (hq_ks : 0 < n_out → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hmargin : 0 < n_out → TFHE.BootBinGate.and.marginOK d q
      (max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks)) W)
    (hdec_budget : 0 < n_out →
      max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks) +
        k * B_sm < q / 8)
    (inputs : Fin n_in → Bool) (c : Circuit Boolean.signature n_in n_out)
    (δ_sIn δ_s δ_in δ_r δ_b δ_d δ_f δ_ks δ_sm : ℝ≥0)
    (hsIn : 0 < n_out → sInLaw.toOuterMeasure {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W} ≤ δ_sIn)
    (hs : 0 < n_out → sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : 0 < n_out → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_init : ℤ)} ≤ δ_in)
    (hr : 0 < n_out → rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (heb : 0 < n_out →
      ebLaw.toOuterMeasure {eb | ¬ ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hed : 0 < n_out →
      edLaw.toOuterMeasure {ed | ¬ ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hef : 0 < n_out →
      efLaw.toOuterMeasure {ef | ¬ ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f)
    (hks : 0 < n_out →
      kskErrLaw.toOuterMeasure {ek | ¬ ∀ i j t, |ek i j t| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hsm : 0 < n_out → smLaw.toOuterMeasure {e_sm | ¬ ∀ j i, |e_sm j i| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (mkBootCircuitErrorGame (q := q) b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw kskErrLaw
      smLaw inputs c).succProbability ≤
      if 0 < n_out then δ_sIn + δ_s + δ_r + δ_b + δ_d + δ_f + δ_ks + δ_sm + δ_in else 0 := by
  by_cases hn : 0 < n_out
  · simp only [hn, ↓reduceIte]
    change ((mkBootCircuitErrorGame b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw kskErrLaw
      smLaw inputs c) true).toNNReal ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton]
    refine toOuterMeasure_mkTFHEFull_bind_le b b_ks B_s B_r B_b B_d B_f B_ks (hq_g hn)
      (hq_ks hn) sInLaw sLaw rLaw ebLaw edLaw efLaw kskErrLaw smLaw
      (fun e_sm => ∀ j i, |e_sm j i| ≤ (B_sm : ℤ)) _
      δ_sIn δ_s δ_r δ_b δ_d δ_f δ_ks δ_sm δ_in {true} _ (hsIn hn) (hs hn) (hr hn) (heb hn)
      (hed hn) (hef hn) (hks hn) (hsm hn) fun s_in s ek e_sm hs_in hkeys hsm' => ?_
    have hW : ∑ i, BitString.weight (s_in i) ≤ W := not_not.mp hs_in
    have hm_s : TFHE.BootBinGate.and.marginOK d q
        (max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks))
        (∑ i, BitString.weight (s_in i)) := by
      have hm := hmargin hn
      unfold TFHE.BootBinGate.marginOK at hm ⊢
      nlinarith
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ (fun e => ∀ i, |e i| ≤ (B_init : ℤ))
        {true} (err := (0 : ℝ≥0)) (hin hn) fun e_in he_in => ?_).trans (by simp)
    have hok j := mkDecodeBool_circuit_eval (hq8 hn) hkeys hm_s (e_sm j) (hsm' j) (hdec_budget hn)
      c (fun i => ⟨a_in i, (∑ j, a_in i j ⬝ᵥ TFHE.binarySecret q (s_in j)) +
        ((TFHE.boolPhase q (inputs i) + e_in i : ℤ) : ZMod q)⟩) inputs
      (fun i => ⟨e_in i, by simp [MKLWECiphertext.phase, mkLWEPhase], he_in i⟩) j
    dsimp only
    simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      ne_eq, hok, not_true_eq_false, exists_false, ↓reduceIte, ENNReal.coe_zero, le_rfl]
  · have hzero : n_out = 0 := Nat.eq_zero_of_not_pos hn
    subst hzero
    simp only [lt_self_iff_false, ↓reduceIte]
    have hgame : mkBootCircuitErrorGame (q := q) b b_ks sInLaw sLaw inErrLaw rLaw ebLaw edLaw
        efLaw kskErrLaw smLaw inputs c = PMF.pure false := by
      simp [mkBootCircuitErrorGame, pmf_norm, _root_.PMF.bind_const]
    rw [hgame, Game.succProbability_pure_false]

/-- Depth-independent exponential bound on `mkBootCircuitErrorGame` under independent sub-Gaussian
`(eb, ed, ef, e_ksk)` error coefficients (zero-proxy convention on `σ_* : ℝ≥0`), guarded on
`0 < n_out →`. -/
theorem succProbability_mkBootCircuitErrorGame_le_of_subgaussian {k d q ℓ n ℓ_ks n_in n_out : ℕ}
    [NeZero d] [NeZero q] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (b b_ks W B_init B_s B_r B_b B_d B_f B_ks B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF (Fin n_in → ℤ)) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (val : Ω → ℤ) (μ_b : Fin k × Fin ℓ × Fin d → PMF Ω)
    (μ_d μ_f : Fin k × Fin n × Fin ℓ × Fin d → PMF Ω)
    (μ_ks : Fin k × Fin d × Fin ℓ_ks → PMF Ω) (σ_b σ_d σ_f σ_ks : ℝ≥0)
    (smLaw : PMF (Fin n_out → Fin k → ℤ))
    (hsub_b : 0 < n_out →
      ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_b ^ 2) (μ_b idx).toMeasure)
    (hsub_d : 0 < n_out →
      ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_d ^ 2) (μ_d idx).toMeasure)
    (hsub_f : 0 < n_out →
      ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_f ^ 2) (μ_f idx).toMeasure)
    (hsub_ks : 0 < n_out →
      ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_ks ^ 2) (μ_ks idx).toMeasure)
    (hq8 : 0 < n_out → 8 ∣ q)
    (hq_g : 0 < n_out → k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (hq_ks : 0 < n_out → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hmargin : 0 < n_out → TFHE.BootBinGate.and.marginOK d q
      (max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks)) W)
    (hdec_budget : 0 < n_out →
      max B_init (mkFullPBSNoiseBound k n d b ℓ B_s B_r B_b B_d B_f b_ks ℓ_ks B_ks) +
        k * B_sm < q / 8)
    (inputs : Fin n_in → Bool) (c : Circuit Boolean.signature n_in n_out)
    (δ_sIn δ_s δ_in δ_r δ_sm : ℝ≥0)
    (hsIn : 0 < n_out → sInLaw.toOuterMeasure {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W} ≤ δ_sIn)
    (hs : 0 < n_out → sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : 0 < n_out → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_init : ℤ)} ≤ δ_in)
    (hr : 0 < n_out → rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (hsm : 0 < n_out → smLaw.toOuterMeasure {e_sm | ¬ ∀ j i, |e_sm j i| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (mkBootCircuitErrorGame (q := q) b b_ks sInLaw sLaw inErrLaw rLaw
      ((PMF.pi μ_b).map fun ω j t => Negacyclic.ofCoeffs fun l => val (ω (j, t, l)))
      ((PMF.pi μ_d).map fun ω i j t => Negacyclic.ofCoeffs fun l => val (ω (i, j, t, l)))
      ((PMF.pi μ_f).map fun ω i j t => Negacyclic.ofCoeffs fun l => val (ω (i, j, t, l)))
      ((PMF.pi μ_ks).map fun ω i j t => val (ω (i, j, t))) smLaw inputs c).succProbability ≤
      if 0 < n_out then
        δ_sIn + δ_s + δ_r +
          Real.toNNReal ((k * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
          Real.toNNReal ((k * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_d + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_d : ℝ) ^ 2)))) +
          Real.toNNReal ((k * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_f + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_f : ℝ) ^ 2)))) +
          Real.toNNReal ((k * d * ℓ_ks : ℝ) *
            (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) +
          δ_sm + δ_in
      else 0 :=
  succProbability_mkBootCircuitErrorGame_le b b_ks W B_init B_s B_r B_b B_d B_f B_ks B_sm
    sInLaw sLaw inErrLaw rLaw _ _ _ _ smLaw hq8 hq_g hq_ks hmargin hdec_budget inputs c
    δ_sIn δ_s δ_in δ_r _ _ _ _ δ_sm hsIn hs hin hr
    (fun hn => toOuterMeasure_ebErr_subgaussian_le val μ_b σ_b B_b (hsub_b hn))
    (fun hn => toOuterMeasure_bkErr_subgaussian_le val μ_d σ_d B_d (hsub_d hn))
    (fun hn => toOuterMeasure_bkErr_subgaussian_le val μ_f σ_f B_f (hsub_f hn))
    (fun hn => toOuterMeasure_kskErr_subgaussian_le val μ_ks σ_ks B_ks (hsub_ks hn)) hsm

/-! ### 4. Closed Non-Degenerate and Boundary Witnesses -/

private abbrev witQ : ℕ := 268435456

private def witSIn : Fin 2 → Fin 1 → Bool := ![![true], ![false]]

private theorem witWt : ∑ i : Fin 2, BitString.weight (witSIn i) = 1 := by
  simp [Fin.sum_univ_two, witSIn, BitString.weight_eq_sum_toNat]

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private def witLUT (x : ZMod (2 * 8)) : ZMod witQ :=
  if x.val = 0 ∨ x.val = 8 then 0 else if x.val < 8 then 67108864 else -67108864

private theorem isNegacyclicLUT_witLUT : TFHE.IsNegacyclicLUT 8 witQ witLUT := fun x => by
  fin_cases x <;> decide

private theorem witLUT_flat (δ : ℤ) (hδ : |(δ : ℚ)| < 2) :
    witLUT (4 + (δ : ZMod (2 * 8))) = witLUT 4 := by
  have h : |δ| < 2 := by exact_mod_cast hδ
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  interval_cases δ <;> decide

private def witE0 : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, 0, -1, 1, 0, 1, -1, 0]

private theorem witE0_le : ∀ i : Fin 8, |witE0.coeffs i| ≤ (1 : ℤ) := fun i => by
  fin_cases i <;> decide

private theorem mem_support_witPoly {m d : ℕ} {v : Fin m → Negacyclic ℤ d}
    (hv : v ∈ (PMF.piFin fun _ : Fin m => ThresholdFHE.polyUniformPMF d 1).support) :
    ∀ j i, |(v j).coeffs i| ≤ (1 : ℤ) := fun j =>
  (ThresholdFHE.mem_support_polyUniformPMF d 1 (v j)).mp
    ((PMF.mem_support_piFin_iff _ _).mp hv j)

private theorem witPolyTail_zero {m d : ℕ} :
    (PMF.piFin fun _ : Fin m => ThresholdFHE.polyUniformPMF d 1).toOuterMeasure
      {v | ¬ ∀ j i, |(v j).coeffs i| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ => mem_support_witPoly

private theorem witRTail_zero :
    (PMF.piFin fun _ : Fin 2 =>
      PMF.piFin fun _ : Fin 1 => ThresholdFHE.polyUniformPMF 8 1).toOuterMeasure
      {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ hr i =>
    mem_support_witPoly ((PMF.mem_support_piFin_iff _ _).mp hr i)

private theorem witSInTail_zero :
    (PMF.pure witSIn).toOuterMeasure {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ 1} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ hs =>
    (_root_.PMF.mem_support_pure_iff _ _).mp hs ▸ witWt.le

private theorem mem_support_witInErrVec {m : ℕ} {e : Fin m → ℤ}
    (he : e ∈ (PMF.piFin fun _ : Fin m =>
      (ProbComp.eval (sampleBox (Fin 1) 1)).map fun e => e 0).support) :
    ∀ i, |e i| ≤ (1 : ℤ) := fun i => by
  obtain ⟨s, hs, hseq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_piFin_iff _ _).mp he i)
  rw [← hseq]
  exact mem_support_eval_sampleBox_iff.mp hs 0

private theorem witInErrVecTail_zero {m : ℕ} :
    (PMF.piFin fun _ : Fin m =>
      (ProbComp.eval (sampleBox (Fin 1) 1)).map fun e => e 0).toOuterMeasure
      {e | ¬ ∀ i, |e i| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ => mem_support_witInErrVec

private theorem witTailSum_lt_one :
    Real.toNNReal (((2 * 14 * 8 : ℕ) : ℝ) *
        (2 * Real.exp (-((63 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((2 * 1 * 14 * 8 : ℕ) : ℝ) *
        (2 * Real.exp (-((63 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((2 * 1 * 14 * 8 : ℕ) : ℝ) *
        (2 * Real.exp (-((63 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((2 * 8 * 14 : ℕ) : ℝ) *
        (2 * Real.exp (-((63 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have hexp : (2049 : ℝ) < Real.exp 2048 := by
    linarith [Real.add_one_lt_exp (x := 2048) (by norm_num)]
  have hpos := Real.exp_pos 2048
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal']
  norm_num
  rw [Real.exp_neg, max_eq_left (by positivity)]
  field_simp
  nlinarith

-- Witness 1 (2-party non-degenerate sub-Gaussian `< 1` bounds for `mkFullPBSDecodeErrorGame`,
-- `mkBootBinGateErrorGame`, and 2-output depth-2 `mkBootCircuitErrorGame` outputting
-- `(NAND(AND(true, true), true), AND(true, true))` with independent per-output smudging):
-- `k = 2, n = 1, d = 8, b = b_ks = 2, ℓ = ℓ_ks = 14, q = 2 ^ 28`, distinct `witSIn 0 ≠ witSIn 1`,
-- uniform `[-1, 1]^8` RLWE secrets/randomness, uniform `{-1, 0, 1}` input/smudging errors, and
-- independent fair `±1` coin key errors (`σ_* = 1`, `B_* = 63`).
private example :
    let sLaw := PMF.piFin fun _ : Fin 2 => ThresholdFHE.polyUniformPMF 8 1
    let rLaw := PMF.piFin fun _ : Fin 2 =>
      PMF.piFin fun _ : Fin 1 => ThresholdFHE.polyUniformPMF 8 1
    let ebLaw := (PMF.pi fun _ : Fin 2 × Fin 14 × Fin 8 => PMF.uniformOfFintype Bool).map
      fun ω j t => Negacyclic.ofCoeffs fun l => witCoinVal (ω (j, t, l))
    let edfLaw := (PMF.pi fun _ : Fin 2 × Fin 1 × Fin 14 × Fin 8 => PMF.uniformOfFintype Bool).map
      fun ω i j t => Negacyclic.ofCoeffs fun l => witCoinVal (ω (i, j, t, l))
    let kskLaw := (PMF.pi fun _ : Fin 2 × Fin 8 × Fin 14 => PMF.uniformOfFintype Bool).map
      fun ω i j t => witCoinVal (ω (i, j, t))
    let smLaw := PMF.piFin fun _ : Fin 2 =>
      (ProbComp.eval (sampleBox (Fin 1) 1)).map fun e => e 0
    let smLawOut := PMF.piFin fun _ : Fin 2 => smLaw
    let in1 := (ProbComp.eval (sampleBox (Fin 1) 1)).map fun e => e 0
    let in2 := PMF.piFin fun _ : Fin 2 => in1
    let in3 := PMF.piFin fun _ : Fin 3 => in1
    let p0 : Program Boolean.signature 3 0 := .empty
    let p1 := p0.gate ⟨.and, ![.input 0, .input 1]⟩
    let p2 := p1.gate ⟨.and, ![.gate 0, .input 2]⟩
    let c : Circuit Boolean.signature 3 2 := ⟨p2.gate ⟨.not, ![.gate 1]⟩, ![.gate 2, .gate 1]⟩
    witSIn 0 ≠ witSIn 1 ∧
      (mkFullPBSDecodeErrorGame (q := witQ) (ℓ := 14) (ℓ_ks := 14) 2 2 (PMF.pure witSIn) sLaw
        in1 rLaw ebLaw edfLaw edfLaw kskLaw smLaw witLUT 4 (1 : ZMod 4)).succProbability < 1 ∧
      (mkBootBinGateErrorGame (q := witQ) (ℓ := 14) (ℓ_ks := 14) 2 2 (PMF.pure witSIn) sLaw in2
        rLaw ebLaw edfLaw edfLaw kskLaw smLaw .xor true true).succProbability < 1 ∧
      (mkBootCircuitErrorGame (q := witQ) (ℓ := 14) (ℓ_ks := 14) 2 2 (PMF.pure witSIn) sLaw in3
        rLaw ebLaw edfLaw edfLaw kskLaw smLawOut ![true, true, true] c).succProbability < 1 := by
  intro sLaw rLaw ebLaw edfLaw kskLaw smLaw smLawOut in1 in2 in3 p0 p1 p2 c
  have h1 := lt_of_le_of_lt (succProbability_mkFullPBSDecodeErrorGame_le_of_subgaussian
    (q := witQ) (ℓ := 14) (ℓ_ks := 14)
    2 2 1 1 1 1 63 63 63 63 1 (PMF.pure witSIn) sLaw in1 rLaw witCoinVal _ _ _ _ 1 1 1 1 smLaw
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => by norm_num [witQ]) (fun _ _ => by norm_num [witQ]) witLUT
    (fun _ => isNegacyclicLUT_witLUT)
    4 (1 : ZMod 4) (fun _ => by decide)
    (fun _ δ hδ => witLUT_flat δ (hδ.trans_lt (by norm_num [witQ])))
    (fun _ => by decide) 0 0 0 0 0 (fun _ => witSInTail_zero) (fun _ => witPolyTail_zero)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ he => by
      obtain ⟨s, hs, hseq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
      rw [← hseq]
      exact mem_support_eval_sampleBox_iff.mp hs 0)
    (fun _ => witRTail_zero) (fun _ => witInErrVecTail_zero))
    (by simpa only [zero_add, add_zero, (by decide : (4 : ℕ) ≠ 1), ↓reduceIte, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] using witTailSum_lt_one)
  have h2 := lt_of_le_of_lt (succProbability_mkBootBinGateErrorGame_le_of_subgaussian
    (q := witQ) (ℓ := 14) (ℓ_ks := 14)
    2 2 1 1 1 1 63 63 63 63 1 (PMF.pure witSIn) sLaw in2 rLaw witCoinVal _ _ _ _ 1 1 1 1 smLaw
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (by decide) (fun _ => by norm_num [witQ]) (fun _ => by norm_num [witQ]) .xor
    (by
      unfold TFHE.BootBinGate.marginOK
      decide)
    (by decide) true true 0 0 0 0 0 witSInTail_zero witPolyTail_zero witInErrVecTail_zero
    witRTail_zero witInErrVecTail_zero)
    (by simpa only [zero_add, add_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      using witTailSum_lt_one)
  have h3 := lt_of_le_of_lt (succProbability_mkBootCircuitErrorGame_le_of_subgaussian
    (q := witQ) (ℓ := 14) (ℓ_ks := 14)
    2 2 1 1 1 1 63 63 63 63 1 (PMF.pure witSIn) sLaw in3 rLaw witCoinVal _ _ _ _ 1 1 1 1 smLawOut
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => by decide) (fun _ _ => by norm_num [witQ]) (fun _ _ => by norm_num [witQ])
    (fun _ => by
      unfold TFHE.BootBinGate.marginOK
      decide) (fun _ => by decide)
    ![true, true, true] c 0 0 0 0 0
    (fun _ => witSInTail_zero) (fun _ => witPolyTail_zero) (fun _ => witInErrVecTail_zero)
    (fun _ => witRTail_zero)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ he j =>
      mem_support_witInErrVec ((PMF.mem_support_piFin_iff _ _).mp he j)))
    (by simpa only [zero_add, add_zero, (by decide : 0 < 2), ↓reduceIte, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] using witTailSum_lt_one)
  exact ⟨by decide, h1, h2, h3⟩

-- Witness 2 (2-party negative `= 1` half-modulus shift sharpness for `mkFullPBSDecodeErrorGame`):
-- `k = 2, n = 1, d = 8, p = 4, q = 2 ^ 28`, distinct `witSIn`, nonzero `[-1, 1]^8` secrets,
-- randomness, key errors, and smudging noise, shifting `e_in` to `q / 2`.
private example :
    let poly1 := PMF.piFin fun _ : Fin 2 => ThresholdFHE.polyUniformPMF 8 1
    (mkFullPBSDecodeErrorGame (q := witQ) (ℓ := 14) (ℓ_ks := 14) 2 2 (PMF.pure witSIn) poly1
      (PMF.pure ((witQ / 2 : ℕ) : ℤ)) (PMF.pure fun _ _ => witE0) (PMF.pure fun _ _ => witE0)
      (PMF.pure fun _ _ _ => witE0) (PMF.pure fun _ _ _ => witE0) (PMF.pure fun _ _ _ => 1)
      (PMF.pure ![1, -1]) witLUT 4 (1 : ZMod 4)).succProbability = 1 :=
  succProbability_mkFullPBSDecodeErrorGame_halfModulus_eq_one 2 2 1 1 1 1 1 1 1 1
    _ _ _ _ _ _ _ _ (by decide) (fun _ => by norm_num [witQ]) (fun _ => by norm_num [witQ])
    (fun _ hs => (_root_.PMF.mem_support_pure_iff _ _).mp hs ▸ witWt.le)
    (fun _ => mem_support_witPoly)
    (fun _ h => (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun _ _ => witE0_le)
    (fun _ h => (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun _ _ => witE0_le)
    (fun _ h => (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun _ _ _ => witE0_le)
    (fun _ h => (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun _ _ _ => witE0_le)
    (fun _ h => (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun _ _ _ => by simp)
    (fun _ h => (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun i => by fin_cases i <;> decide)
    witLUT isNegacyclicLUT_witLUT 4 (1 : ZMod 4) (by decide) (by decide) (by decide)
    (fun δ hδ => witLUT_flat δ (hδ.trans_lt (by norm_num)))

-- Witness 3 (Closed boundary witnesses over inhabited `Fin 1`):
-- (a) `n_out = 0` on `mkBootCircuitErrorGame` with `q = 9` (`¬ (8 ∣ 9)`), `ℓ = ℓ_ks = 0`,
-- `σ_* = 0`, and garbage input error `10 ^ 9` yields `succProbability = 0`.
-- (b) `p = 0` on `succProbability_mkFullPBSDecodeErrorGame_mod_zero_eq_one` with `outMsg = 1 ≠ 0`
-- yields `succProbability = 1` with no noise/key/budget hypotheses.
-- (c) `p = 1` on `succProbability_mkFullPBSDecodeErrorGame_le_of_subgaussian` with `q = 2`,
-- `ℓ = ℓ_ks = 0`, `σ_* = 0`, and garbage input error `10 ^ 9` yields `succProbability = 0`.
private example :
    let c0 : Circuit Boolean.signature 1 0 := ⟨.empty, Fin.elim0⟩
    let k0 := (PMF.pi fun _ : Fin 1 × Fin 1 × Fin 0 => PMF.uniformOfFintype Bool).map
      fun ω i j t => witCoinVal (ω (i, j, t))
    let b0 := (PMF.pi fun _ : Fin 1 × Fin 0 × Fin 1 => PMF.uniformOfFintype Bool).map
      fun ω j t => Negacyclic.ofCoeffs fun l => witCoinVal (ω (j, t, l))
    let d0 := (PMF.pi fun _ : Fin 1 × Fin 1 × Fin 0 × Fin 1 => PMF.uniformOfFintype Bool).map
      fun ω i j t => Negacyclic.ofCoeffs fun l => witCoinVal (ω (i, j, t, l))
    ¬ (8 ∣ 9) ∧
      (mkBootCircuitErrorGame (k := 1) (d := 1) (q := 9) (ℓ := 0) (n := 1) (ℓ_ks := 0) 0 0
        (PMF.pure fun _ _ => true) (PMF.pure fun _ => 0) (PMF.pure fun _ => 10 ^ 9)
        (PMF.pure fun _ _ => 0) b0 d0 d0 k0 (PMF.pure fun _ _ => 0) ![false] c0).succProbability =
        0 ∧
      (mkFullPBSDecodeErrorGame (k := 1) (d := 1) (q := 2) (ℓ := 1) (n := 1) (ℓ_ks := 1) (p := 0)
        1 1 (PMF.pure fun _ _ => true) (PMF.pure fun _ => 0) (PMF.pure 1)
        (PMF.pure fun _ _ => 0) (PMF.pure fun _ _ => 0) (PMF.pure fun _ _ _ => 0)
        (PMF.pure fun _ _ _ => 0) (PMF.pure fun _ _ _ => 0) (PMF.pure fun _ => 0)
        (fun _ => 0) 0 (1 : ZMod 0)).succProbability = 1 ∧
      (mkFullPBSDecodeErrorGame (k := 1) (d := 1) (q := 2) (ℓ := 0) (n := 1) (ℓ_ks := 0) (p := 1)
        0 0 (PMF.pure fun _ _ => true) (PMF.pure fun _ => 0) (PMF.pure (10 ^ 9))
        (PMF.pure fun _ _ => 0) b0 d0 d0 k0 (PMF.pure fun _ => 0)
        (fun _ => 0) 0 (0 : ZMod 1)).succProbability = 0 := by
  intro c0 k0 b0 d0
  have h0 : (mkBootCircuitErrorGame (k := 1) (d := 1) (q := 9) (ℓ := 0) (n := 1) (ℓ_ks := 0) 0 0
      (PMF.pure fun _ _ => true) (PMF.pure fun _ => 0) (PMF.pure fun _ => 10 ^ 9)
      (PMF.pure fun _ _ => 0) b0 d0 d0 k0 (PMF.pure fun _ _ => 0) ![false] c0).succProbability ≤
        0 :=
    by
    simpa only [lt_self_iff_false, ↓reduceIte] using
      succProbability_mkBootCircuitErrorGame_le_of_subgaussian
        0 0 0 0 0 0 0 0 0 0 0 _ _ _ _ witCoinVal _ _ _ _ 0 0 0 0 _
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) ![false] c0 0 0 0 0 0
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide))
  have h1 := succProbability_mkFullPBSDecodeErrorGame_mod_zero_eq_one
    (k := 1) (d := 1) (q := 2) (ℓ := 1) (n := 1) (ℓ_ks := 1) 1 1
    (PMF.pure fun _ _ => true) (PMF.pure fun _ => 0) (PMF.pure 1)
    (PMF.pure fun _ _ => 0) (PMF.pure fun _ _ => 0) (PMF.pure fun _ _ _ => 0)
    (PMF.pure fun _ _ _ => 0) (PMF.pure fun _ _ _ => 0) (PMF.pure fun _ => 0)
    (fun _ => 0) 0 (1 : ZMod 0) (by decide)
  have h2 : (mkFullPBSDecodeErrorGame (k := 1) (d := 1) (q := 2) (ℓ := 0) (n := 1) (ℓ_ks := 0)
      (p := 1) 0 0 (PMF.pure fun _ _ => true) (PMF.pure fun _ => 0) (PMF.pure (10 ^ 9))
      (PMF.pure fun _ _ => 0) b0 d0 d0 k0 (PMF.pure fun _ => 0)
      (fun _ => 0) 0 (0 : ZMod 1)).succProbability ≤ 0 := by
    simpa only [↓reduceIte] using
      succProbability_mkFullPBSDecodeErrorGame_le_of_subgaussian
        0 0 0 0 0 0 0 0 0 0 0 _ _ _ _ witCoinVal _ _ _ _ 0 0 0 0 _
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun _ => 0) (fun h => absurd rfl h) 0 (0 : ZMod 1) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) 0 0 0 0 0
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h)
  exact ⟨by decide, le_antisymm h0 (by simp), h1, le_antisymm h2 (by simp)⟩

private theorem witAndShift_fail
    (ek : MKTFHEFullEvalKey 2 8 witQ 14 1 14)
    (hkeys : ValidMKEvalKeys 2 2 1 1 1 1 1 1 ek.base.crsA ek.base.crsA'
      ![witE0, -witE0] witSIn ek.base.pk ek.base.bk ek.ksk)
    (a₁ a₂ : Fin 2 → Fin 1 → ZMod witQ) :
    let ct₁ : MKLWECiphertext 2 1 witQ :=
      ⟨a₁, (∑ j, a₁ j ⬝ᵥ TFHE.binarySecret witQ (witSIn j)) +
        ((TFHE.boolPhase witQ true + (witQ / 4 : ℕ) : ℤ) : ZMod witQ)⟩
    let ct₂ : MKLWECiphertext 2 1 witQ :=
      ⟨a₂, (∑ j, a₂ j ⬝ᵥ TFHE.binarySecret witQ (witSIn j)) +
        ((TFHE.boolPhase witQ true + (witQ / 4 : ℕ) : ℤ) : ZMod witQ)⟩
    let ct_out := mkBootBinGate 2 2 ek.base.crsA ek.base.crsA' ek.base.pk ek.base.bk ek.ksk
      .and ct₁ ct₂
    mkLWEDecodeBool witQ ct_out
      (fun i => mkLWEPartial i ct_out (TFHE.binarySecret witQ (witSIn i))
        ((![1, -1] : Fin 2 → ℤ) i))
      ≠ true := by
  intro ct₁ ct₂ ct_out
  obtain ⟨e_out, hout_ph, hout_bd⟩ := mkFullPBS_correct hkeys (TFHE.signLUT 8 witQ)
    TFHE.isNegacyclicLUT_signLUT (mkBootBinGateAffine ct₁ ct₂ .and)
    (10 : ZMod (2 * 8)) (10 * (witQ / 16 : ℕ) : ℕ) 0
    (by
      simp only [ct₁, ct₂, mkBootBinGateAffine, MKLWECiphertext.phase, mkLWEPhase,
        TFHE.boolPhase, ↓reduceIte, add_dotProduct, Finset.sum_add_distrib,
        Nat.cast_mul, Nat.cast_ofNat]
      have hsub : ∀ x y : ZMod witQ, x - y = x + (-y) := fun _ _ => sub_eq_add_neg _ _
      rw [hsub]
      push_cast
      have hlin : ((((witQ / 8 : ℕ) : ℤ) : ZMod witQ) + (((witQ / 4 : ℕ) : ℤ) : ZMod witQ) +
          ((((witQ / 8 : ℕ) : ℤ) : ZMod witQ) + (((witQ / 4 : ℕ) : ℤ) : ZMod witQ)) -
          (((witQ / 8 : ℕ) : ℤ) : ZMod witQ)) =
          ((10 : ZMod witQ) * ((witQ / 16 : ℕ) : ZMod witQ)) := by decide
      linear_combination hlin)
    ⟨0, by norm_num [witQ, show (10 : ZMod (2 * 8)).val = 10 by decide]⟩
    (fun δ hδ => by
      rw [witWt] at hδ
      have hq : |(δ : ℚ)| < ((2 : ℤ) : ℚ) := hδ.trans_lt (by norm_num)
      have hlt : |δ| < 2 := by exact_mod_cast hq
      obtain ⟨h1, h2⟩ := abs_lt.mp hlt
      interval_cases δ <;> decide)
  have hdec : mkLWEDecodeBool witQ ct_out
      (fun i => mkLWEPartial i ct_out (TFHE.binarySecret witQ (witSIn i))
        ((![1, -1] : Fin 2 → ℤ) i)) = false := by
    refine mkLWEDecodeBool_of_encryptsBool (B_sm := 1) ![1, -1]
      (fun i => by fin_cases i <;> decide) (by decide) ⟨e_out, ?_, hout_bd⟩
    have h10 : TFHE.signLUT 8 witQ (10 : ZMod (2 * 8)) = (TFHE.boolPhase witQ false : ZMod witQ) :=
      by decide
    rw [show ct_out = mkFullPBS 2 2 ek.base.crsA ek.base.crsA' ek.base.pk ek.base.bk ek.ksk
      (TFHE.signLUT 8 witQ) (mkBootBinGateAffine ct₁ ct₂ .and) from rfl, hout_ph, h10,
      ← Int.cast_add]
  rw [hdec]
  decide

private theorem witNonDegen_fail_eq_one
    (cont : MKTFHEFullEvalKey 2 8 witQ 14 1 14 → PMF Bool)
    (hgood : ∀ ek,
      ValidMKEvalKeys 2 2 1 1 1 1 1 1 ek.base.crsA ek.base.crsA'
        ![witE0, -witE0] witSIn ek.base.pk ek.base.bk ek.ksk →
      (cont ek).toOuterMeasure {false} ≤ 0) :
    Game.succProbability ((mkTFHEFullEvalKeyLaw (q := witQ) (ℓ := 14) (ℓ_ks := 14) 2 2
      (![witE0, -witE0] : Fin 2 → Negacyclic ℤ 8) witSIn
      (PMF.pure fun _ _ => witE0) (PMF.pure fun _ _ => witE0)
      (PMF.pure fun _ _ _ => witE0) (PMF.pure fun _ _ _ => witE0)
      (PMF.pure fun _ _ _ => 1)).bind cont) = 1 := by
  let g : Game := (mkTFHEFullEvalKeyLaw (q := witQ) (ℓ := 14) (ℓ_ks := 14) 2 2
    (![witE0, -witE0] : Fin 2 → Negacyclic ℤ 8) witSIn
    (PMF.pure fun _ _ => witE0) (PMF.pure fun _ _ => witE0)
    (PMF.pure fun _ _ _ => witE0) (PMF.pure fun _ _ _ => witE0) (PMF.pure fun _ _ _ => 1)).bind cont
  have hle : g.toOuterMeasure {false} ≤ ((0 + 0 + 0 + 0 + 0 : ℝ≥0) : ℝ≥0∞) := by
    change ((mkTFHEFullEvalKeyLaw ..).bind cont).toOuterMeasure {false} ≤ _
    simp only [mkTFHEFullEvalKeyLaw, pmf_norm]
    rw [← ENNReal.coe_toNNReal (PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.coe_le_coe.mpr <|
      toOuterMeasure_mkTFHEEvalKey_bind_le 2 1 1 1 1 ![witE0, -witE0] witSIn _ _ _ _
      0 0 0 0 0 {false} _
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ h =>
        (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun _ _ => witE0_le)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ h =>
        (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun _ _ => witE0_le)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ h =>
        (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun _ _ _ => witE0_le)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ h =>
        (_root_.PMF.mem_support_pure_iff _ _).mp h ▸ fun _ _ _ => witE0_le)
      fun base ⟨eb, r, ed, ef, hpk, heb', hbk, hr', hed', hef'⟩ =>
        PMF.toOuterMeasure_bind_le _ _ _ fun a_ks =>
          hgood _
            ⟨fun _ => by norm_num [witQ], fun _ => by norm_num [witQ],
              fun j i => by
                fin_cases j
                · exact witE0_le i
                · simpa [Matrix.cons_val_one, Negacyclic.coeffs_neg, abs_neg] using witE0_le i,
              ⟨eb, hpk, heb'⟩, ⟨r, ed, ef, hbk, hr', hed', hef'⟩,
              ⟨fun _ _ _ => 1, fun _ _ _ => TFHE.phase_lweEncrypt _ _ _, fun _ _ _ => by simp⟩⟩
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero
    (by simpa only [add_zero, ENNReal.coe_zero] using hle)

-- Witness 4 (Non-degenerate 2-party `= 1` failure witnesses for a 1-gate bootstrapped `.and`
-- circuit and `mkBootBinGateErrorGame`): `k = 2, n = 1, d = 8, q = 2 ^ 28, b = b_ks = 2`,
-- `ℓ = ℓ_ks = 14`, distinct `witSIn 0 ≠ witSIn 1` and `s = ![witE0, -witE0]`, nonzero randomness,
-- key errors, and smudging noise `![1, -1]`. Point-mass input noise `![q / 4, q / 4]` shifts the
-- affine `.and` phase from `q / 8` to `5 * q / 8` (slot `10`), forcing `false ≠ true`.
private example :
    let andCirc : Circuit Boolean.signature 2 1 :=
      ⟨Program.empty.gate ⟨.and, ![.input 0, .input 1]⟩, ![.gate 0]⟩
    let s : Fin 2 → Negacyclic ℤ 8 := ![witE0, -witE0]
    witSIn 0 ≠ witSIn 1 ∧ s 0 ≠ s 1 ∧
      (mkBootCircuitErrorGame (q := witQ) (ℓ := 14) (ℓ_ks := 14) 2 2 (PMF.pure witSIn)
        (PMF.pure s) (PMF.pure ![(witQ / 4 : ℕ), (witQ / 4 : ℕ)]) (PMF.pure fun _ _ => witE0)
        (PMF.pure fun _ _ => witE0) (PMF.pure fun _ _ _ => witE0) (PMF.pure fun _ _ _ => witE0)
        (PMF.pure fun _ _ _ => 1) (PMF.pure fun _ => ![1, -1])
        ![true, true] andCirc).succProbability = 1 ∧
      (mkBootBinGateErrorGame (q := witQ) (ℓ := 14) (ℓ_ks := 14) 2 2 (PMF.pure witSIn)
        (PMF.pure s) (PMF.pure ![(witQ / 4 : ℕ), (witQ / 4 : ℕ)]) (PMF.pure fun _ _ => witE0)
        (PMF.pure fun _ _ => witE0) (PMF.pure fun _ _ _ => witE0) (PMF.pure fun _ _ _ => witE0)
        (PMF.pure fun _ _ _ => 1) (PMF.pure ![1, -1]) .and true true).succProbability = 1 := by
  intro andCirc s
  refine ⟨by decide, fun h => by
      have h0 := congrArg (fun p : Negacyclic ℤ 8 => p.coeffs 0) h
      simp [s, witE0] at h0, ?_, ?_⟩
  · simp only [mkBootCircuitErrorGame, pmf_norm]
    refine witNonDegen_fail_eq_one _ fun ek hkeys =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in => ?_
    have hfail := witAndShift_fail ek hkeys (a_in 0) (a_in 1)
    rw [PMF.toOuterMeasure_pure_apply]
    let ct_out := andCirc.eval (mkBootInterpretation 2 2 ek.base.crsA ek.base.crsA' ek.base.pk
      ek.base.bk ek.ksk)
      (fun i => ⟨a_in i, (∑ j, a_in i j ⬝ᵥ TFHE.binarySecret witQ (witSIn j)) +
        ((TFHE.boolPhase witQ (![true, true] i) +
          (![(witQ / 4 : ℕ), (witQ / 4 : ℕ)] : Fin 2 → ℤ) i : ℤ) : ZMod witQ)⟩) 0
    have ht : (mkLWEDecodeBool witQ ct_out
        (fun i => mkLWEPartial i ct_out (TFHE.binarySecret witQ (witSIn i))
          ((![1, -1] : Fin 2 → ℤ) i)) ≠
        andCirc.eval Boolean.interpretation ![true, true] 0) := by
      have hct : ct_out = mkBootBinGate 2 2 ek.base.crsA ek.base.crsA' ek.base.pk ek.base.bk ek.ksk
          .and
          ⟨a_in 0, (∑ j, a_in 0 j ⬝ᵥ TFHE.binarySecret witQ (witSIn j)) +
            ((TFHE.boolPhase witQ true + (witQ / 4 : ℕ) : ℤ) : ZMod witQ)⟩
          ⟨a_in 1, (∑ j, a_in 1 j ⬝ᵥ TFHE.binarySecret witQ (witSIn j)) +
            ((TFHE.boolPhase witQ true + (witQ / 4 : ℕ) : ℤ) : ZMod witQ)⟩ := by
        dsimp only [ct_out, andCirc, Circuit.eval, Function.comp_apply, Program.trace]
        change (Program.empty.gate _).eval _ _ (Fin.last 0) = _
        rw [Program.eval_gate_last]
        simp only [Line.eval, mkBootInterpretation, Function.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Wire.elim]
      have hbool : andCirc.eval Boolean.interpretation ![true, true] 0 = true := by decide
      rw [hct, hbool]
      exact hfail
    simp only [Set.mem_singleton_iff, Fin.exists_fin_one]
    rw [decide_eq_true ht]
    simp
  · simp only [mkBootBinGateErrorGame, pmf_norm]
    refine witNonDegen_fail_eq_one _ fun ek hkeys =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in => ?_
    have hfail := witAndShift_fail ek hkeys (a_in 0) (a_in 1)
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_singleton_iff, TFHE.BootBinGate.eval, Bool.and_self,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [decide_eq_true hfail]
    simp

end Cslib.Crypto.RLWE.MultiKey
