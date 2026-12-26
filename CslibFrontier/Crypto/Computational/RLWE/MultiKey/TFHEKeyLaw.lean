/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHE
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian

/-!
# Evaluation-Key Sampling Law and Tail Bounds for Multi-Key TFHE

Shared low-fan-out evaluation-key bundle, sampling law, single-stage tail peel, and entrywise
sub-Gaussian `ℓ_∞` bounds for the `k`-party multi-key TFHE bootstrapping keys of
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHE` (background:
[ChillottiGamaGeorgievaIzabachene2016], [ChenChillottiSong2019],
[AsharovJainLopezAltTromerVaikuntanathanWichs2012], [Hoeffding1963], [Vershynin2018]):

1. **Evaluation-key bundle and law** (`MKTFHEEvalKey`, `mkPKOfErr`, `mkUniEncOfErr`,
   `mkTFHEEvalKeyLaw`): builds per-party public keys and `MKUniEnc` bootstrapping keys from
   `kskEncrypt` under uniform shared CRS vectors `(a, a')`, caller-supplied auxiliary randomness
   `rLaw`, and key-error laws `(ebLaw, edLaw, efLaw)`.
2. **Tail peel and sub-Gaussian specializations** (`toOuterMeasure_mkTFHEEvalKey_bind_le`,
   `toOuterMeasure_ebErr_subgaussian_le`, `toOuterMeasure_bkErr_subgaussian_le`): peels the
   `mkTFHEEvalKeyLaw` draw inside any continuation regardless of outer bind order, and bounds
   entrywise `ℓ_∞` tails for independent finite sub-Gaussian public-key and bootstrapping-key error
   tables.

## Scope

* This module sits below `MultiKey.TFHENoise` and `MultiKey.TFHEGatesNoise` so that full-PBS,
  binary-gate, and circuit failure games can reuse the base evaluation-key law, tail peel, and
  sub-Gaussian error bounds without importing coefficient-`0` partial-decryption simulation.
* **Zero-proxy convention:** `toOuterMeasure_ebErr_subgaussian_le` and
  `toOuterMeasure_bkErr_subgaussian_le` require no positivity assumption on `σ : ℝ≥0`; at `σ = 0`,
  Lean's division gives `-t ^ 2 / 0 = 0`, yielding the trivial per-coordinate factor `2 * exp 0`.
* No theorem of a cited paper is claimed.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKTFHEEvalKey`: shared CRS `(crsA, crsA')`, per-party public keys
  `pk`, and per-party uni-encryption bootstrapping keys `bk`.
* `Cslib.Crypto.RLWE.MultiKey.mkPKOfErr`, `Cslib.Crypto.RLWE.MultiKey.mkUniEncOfErr`: `kskEncrypt`
  constructors for per-party public keys and `MKUniEnc` bootstrapping keys.
* `Cslib.Crypto.RLWE.MultiKey.mkTFHEEvalKeyLaw`: joint sampling distribution of `MKTFHEEvalKey`
  over uniform CRS vectors `(a, a')` and caller-supplied randomness and key-error laws.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.toOuterMeasure_mkTFHEEvalKey_bind_le`: four-tail outer-measure peel
  for any continuation bound to `mkTFHEEvalKeyLaw`, delivering `IsKSK` and `IsMKUniEnc` witnesses.
* `Cslib.Crypto.RLWE.MultiKey.toOuterMeasure_ebErr_subgaussian_le`: entrywise `ℓ_∞` tail bound for
  `Fin k × Fin ℓ × Fin d` public-key error tables with independent sub-Gaussian coefficients.
* `Cslib.Crypto.RLWE.MultiKey.toOuterMeasure_bkErr_subgaussian_le`: entrywise `ℓ_∞` tail bound for
  `Fin k × Fin n × Fin ℓ × Fin d` bootstrapping-key error tables with independent sub-Gaussian
  coefficients.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012: multi-key CRS keys.
* [H. Chen, I. Chillotti, and Y. Song, *Multi-Key Homomorphic Encryption from
  TFHE*][ChenChillottiSong2019], ASIACRYPT 2019: multi-key TFHE bootstrapping keys.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016:
  TFHE bootstrapping keys.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 1963: sub-Gaussian bounds for bounded errors.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press 2018: sub-Gaussian tails.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-- Multi-key TFHE evaluation key bundle: shared CRS vectors `(crsA, crsA')`, per-party public keys
`pk`, and per-party uni-encryption bootstrapping keys `bk`. -/
structure MKTFHEEvalKey (k d q ℓ n : ℕ) where
  /-- Shared CRS vector `a` used for public keys and uni-encryption `dVec` components. -/
  crsA : Fin ℓ → Negacyclic (ZMod q) d
  /-- Shared CRS vector `a'` used for uni-encryption `fVec` components. -/
  crsA' : Fin ℓ → Negacyclic (ZMod q) d
  /-- Per-party public-key body vectors `pk j t = crsA t * s j + eb j t`. -/
  pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d
  /-- Per-party uni-encryption bootstrapping keys encrypting each binary LWE secret bit. -/
  bk : Fin k → Fin n → MKUniEnc d q ℓ

/-- Per-party public-key body vector built via `kskEncrypt` under CRS `a`, secret `s_j`, and
integer error vector `eb_j`. -/
@[expose] def mkPKOfErr {d q ℓ : ℕ} (b : ℕ) (a : Fin ℓ → Negacyclic (ZMod q) d)
    (s_j : Negacyclic (ZMod q) d) (eb_j : Fin ℓ → Negacyclic ℤ d) :
    Fin ℓ → Negacyclic (ZMod q) d :=
  fun t => ((kskEncrypt b s_j 0 a eb_j).entries t).body

/-- Multi-key uni-encryption of `μ` under party secret `s_i` and auxiliary randomness `r`, built
from `kskEncrypt` relative to CRS `(a, a')` and integer error vectors `(ed, ef)`. -/
@[expose] def mkUniEncOfErr {d q ℓ : ℕ} (b : ℕ) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s_i r μ : Negacyclic (ZMod q) d) (ed ef : Fin ℓ → Negacyclic ℤ d) : MKUniEnc d q ℓ where
  dVec := fun t => ((kskEncrypt b r μ a ed).entries t).body
  fVec := fun t => ((kskEncrypt b s_i r a' ef).entries t).body

/-- Joint sampling distribution of `MKTFHEEvalKey` given per-party RLWE secrets `s` and binary LWE
secrets `s_in`: draws uniform CRS vectors `(a, a')`, auxiliary randomness `r`, and integer key
errors `(eb, ed, ef)`, then builds `pk` and `bk` via `mkPKOfErr` and `mkUniEncOfErr`. -/
@[expose] noncomputable def mkTFHEEvalKeyLaw {k d q ℓ n : ℕ} [NeZero q] (b : ℕ)
    (s : Fin k → Negacyclic ℤ d) (s_in : Fin k → Fin n → Bool)
    (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d)) :
    PMF (MKTFHEEvalKey k d q ℓ n) := do
  let a ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let a' ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let r ← rLaw
  let eb ← ebLaw
  let ed ← edLaw
  let ef ← efLaw
  pure
    { crsA := a
      crsA' := a'
      pk := fun j => mkPKOfErr b a (castPoly (s j)) (eb j)
      bk := fun i j => mkUniEncOfErr b a a' (castPoly (s i)) (castPoly (r i j))
        (if s_in i j then 1 else 0) (ed i j) (ef i j) }

/-- Four-tail outer-measure peel for `mkTFHEEvalKeyLaw`: peels the uniform CRS draws `(a, a')` and
the randomness and error draws `(r, eb, ed, ef)`, handing `cont` verified `IsKSK` and `IsMKUniEnc`
witnesses bounded by `(B_r, B_b, B_d, B_f)`. -/
theorem toOuterMeasure_mkTFHEEvalKey_bind_le {k d q ℓ n : ℕ} [NeZero q]
    (b B_r B_b B_d B_f : ℕ) (s : Fin k → Negacyclic ℤ d) (s_in : Fin k → Fin n → Bool)
    (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (δ_r δ_b δ_d δ_f δ_rest : ℝ≥0) (ev : Set Bool)
    (cont : MKTFHEEvalKey k d q ℓ n → PMF Bool)
    (hr : rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (heb : ebLaw.toOuterMeasure {eb | ¬ ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hed : edLaw.toOuterMeasure {ed | ¬ ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hef : efLaw.toOuterMeasure {ef | ¬ ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f)
    (hgood : ∀ ek,
      (∃ (eb : Fin k → Fin ℓ → Negacyclic ℤ d) (r : Fin k → Fin n → Negacyclic ℤ d)
          (ed ef : Fin k → Fin n → Fin ℓ → Negacyclic ℤ d),
        (∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨ek.crsA t, ek.pk j t⟩⟩ (eb j)) ∧
        (∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)) ∧
        (∀ i j, IsMKUniEnc b ek.crsA ek.crsA' (castPoly (s i)) (castPoly (r i j))
          (if s_in i j then 1 else 0) (ek.bk i j) (ed i j) (ef i j)) ∧
        (∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)) ∧
        (∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)) ∧
        (∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ))) →
      (cont ek).toOuterMeasure ev ≤ δ_rest) :
    (((mkTFHEEvalKeyLaw b s s_in rLaw ebLaw edLaw efLaw).bind cont).toOuterMeasure ev).toNNReal ≤
      δ_r + δ_b + δ_d + δ_f + δ_rest := by
  have houter :
      ((mkTFHEEvalKeyLaw b s s_in rLaw ebLaw edLaw efLaw).bind cont).toOuterMeasure ev ≤
        ((δ_r + δ_b + δ_d + δ_f + δ_rest : ℝ≥0) : ENNReal) := by
    simp only [mkTFHEEvalKeyLaw, pmf_norm]
    refine (PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a' =>
      ThresholdFHE.toOuterMeasure_bind_tail_le rLaw _
        (fun r => ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)) ev hr fun r hr' =>
      ThresholdFHE.toOuterMeasure_bind_tail_le ebLaw _
        (fun eb => ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)) ev heb fun eb heb' =>
      ThresholdFHE.toOuterMeasure_bind_tail_le edLaw _
        (fun ed => ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)) ev hed fun ed hed' =>
      ThresholdFHE.toOuterMeasure_bind_tail_le efLaw _
        (fun ef => ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ)) ev hef fun ef hef' =>
      hgood _ ⟨eb, r, ed, ef, fun _ => isKSK_kskEncrypt _ _ _ _ _, heb',
        fun _ _ => ⟨isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
        hr', hed', hef'⟩).trans_eq
      ?_
    exact congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by ac_rfl)
  rw [← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact houter

/-- Entrywise `ℓ_∞` tail bound for a `Fin k → Fin ℓ → Negacyclic ℤ d` public-key error table drawn
coordinatewise from independent finite sub-Gaussian laws with variance proxy `σ ^ 2` (zero-proxy
convention on `σ : ℝ≥0`). -/
theorem toOuterMeasure_ebErr_subgaussian_le {k ℓ d : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin k × Fin ℓ × Fin d → PMF Ω) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ idx).toMeasure) :
    ((PMF.pi μ).map fun ω j t => Negacyclic.ofCoeffs fun l => val (ω (j, t, l))).toOuterMeasure
        {e | ¬ ∀ j t l, |(e j t).coeffs l| ≤ (B : ℤ)} ≤
      Real.toNNReal ((k * ℓ * d : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  refine (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub _ _
    fun ω hω hall => absurd (fun j t l => hall (j, t, l)) hω).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]

/-- Entrywise `ℓ_∞` tail bound for a `Fin k → Fin n → Fin ℓ → Negacyclic ℤ d` bootstrapping-key
error table drawn coordinatewise from independent finite sub-Gaussian laws with variance proxy
`σ ^ 2` (zero-proxy convention on `σ : ℝ≥0`). -/
theorem toOuterMeasure_bkErr_subgaussian_le {k n ℓ d : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin k × Fin n × Fin ℓ × Fin d → PMF Ω) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ idx).toMeasure) :
    ((PMF.pi μ).map fun ω i j t => Negacyclic.ofCoeffs fun l => val (ω (i, j, t, l))).toOuterMeasure
        {e | ¬ ∀ i j t l, |(e i j t).coeffs l| ≤ (B : ℤ)} ≤
      Real.toNNReal ((k * n * ℓ * d : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  refine (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub _ _
    fun ω hω hall => absurd (fun i j t l => hall (i, j, t, l)) hω).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]

end Cslib.Crypto.RLWE.MultiKey
