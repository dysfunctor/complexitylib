/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Compare
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.GamePeel
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Bounds for BFV Comparison

Extends `CslibFrontier/Crypto/Computational/RLWE/BFV/Compare.lean` with probabilistic
decoding-error games, generic tail-union bounds, independent sub-Gaussian coefficient tail
specializations, and exact `= 1` plaintext-shift sharpness theorems for homomorphic equality
(`bfvEq`), selection (`bfvSelect`), sign (`bfvSign`), and half-range strict less-than (`bfvLt`)
(background: [Brakerski2012], [FanVercauteren2012], [SmartVercauteren2014], [Hoeffding1963],
[Vershynin2018]):

1. **Equality** (`bfvEqDecodeErrorGame`): checks whether `BFV.decrypt t` of `bfvEq` disagrees with
   `Polynomial.aeval (m_a - m_b) (eqPoly t)`. Short-circuits `d = 0 ∨ t = 1` to `pure false` and
   skips relinearization-key sampling when `t < 3`.
2. **Selection** (`bfvSelectDecodeErrorGame`): checks whether `BFV.decrypt t` of `bfvSelect`
   disagrees with `m_y + m_c * (m_x - m_y)`. Short-circuits `d = 0 ∨ t = 1` to `pure false` and
   samples a relinearization key and three input ciphertexts whenever `¬ (d = 0 ∨ t = 1)`.
3. **Sign** (`bfvSignDecodeErrorGame`): checks whether `BFV.decrypt t` of `bfvSign` disagrees with
   `Polynomial.aeval m (signPoly t)`. Short-circuits `d = 0 ∨ t = 1` to `pure false` and skips
   relinearization-key sampling when `t < 5`.
4. **Strict half-range less-than** (`bfvLtDecodeErrorGame`): checks whether `BFV.decrypt t` of
   `bfvLt` disagrees with `Polynomial.aeval (m_b - m_a) (ltPoly t)`. Short-circuits `d = 0 ∨ t = 1`
   to `pure false` and samples a relinearization key and two input ciphertexts otherwise (for odd
   `t`, `¬ (d = 0 ∨ t = 1)` forces `3 ≤ t`, so relinearization is always active).

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BFV/Compare.lean` (deterministic
  `bfvEq`, `bfvSelect`, `bfvSign`, `bfvLt` and worst-case `ℓ_∞` noise bounds) and mirrors
  `CslibFrontier/Crypto/Computational/RLWE/BFV/PolyEvalBSGSNoise.lean`.
* All bounds hold for arbitrary `q` with `[NeZero q]` without requiring `t ∣ q`; the remainder
  `q % t` is accounted for explicitly through `bfv*Noise` and `phase_encrypt_add_shift`.
* On `bfvEqDecodeErrorGame_le*`, `hq_decomp`, `hs`/`hsub_s`, and `hksk`/`hsub_ksk` are guarded on
  `d ≠ 0 → 3 ≤ t →` (skipping RLK at `t = 2`); on `bfvSignDecodeErrorGame_le*`, they are guarded
  on `d ≠ 0 → 5 ≤ t →` (skipping RLK at `t = 3`); on `bfvSelect*` and `bfvLt*`, relinearization
  is always active whenever `¬ (d = 0 ∨ t = 1)` (with odd `t` excluding `t = 2` for `bfvLt`).
  On the `_shift_eq_one` theorems for `bfvEq` and `bfvSign`, those hypotheses are guarded on bare
  `3 ≤ t →` and `5 ≤ t →` (since `hne` already rules out `d = 0`). Theorems for `bfvSign*` and
  `bfvLt*` derive `NeZero t` from `Odd t`.
* Every `_shift_eq_one` theorem derives `¬ (d = 0 ∨ t = 1)` from its output-change hypothesis
  `hne`. Uniform mask sampling requires `[NeZero q]` (separately, `hdec` implies `0 < q`, though
  the typeclass is not derived from it).
* Sub-Gaussian theorems carry no positivity assumption on variance-proxy parameters `σ : ℝ≥0`: at
  `σ = 0`, Lean's division-by-zero convention yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`,
  giving a valid (trivial) upper bound matching `HasSubgaussianMGF`.
* Computational security reductions, variance/central-limit noise analysis, RNS variants, and
  full-range comparison beyond `(t - 1) / 2` are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvEqDecodeErrorGame`: decoding-error game for `bfvEq`.
* `Cslib.Crypto.RLWE.BFV.bfvSelectDecodeErrorGame`: decoding-error game for `bfvSelect`.
* `Cslib.Crypto.RLWE.BFV.bfvSignDecodeErrorGame`: decoding-error game for `bfvSign`.
* `Cslib.Crypto.RLWE.BFV.bfvLtDecodeErrorGame`: decoding-error game for `bfvLt`.

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_bfvEqDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvEqDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvEqDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bfvEq`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvSelectDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvSelectDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvSelectDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bfvSelect`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvSignDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvSignDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvSignDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bfvSign`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvLtDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvLtDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvLtDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bfvLt`.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science,
  vol. 7417, pp. 868--886, Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, vol. 71, no. 1, pp. 57--81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Private Two-Input Peel Helper -/

private theorem toOuterMeasure_twoInput_condKey_le {d q ℓ b B_s B_ksk B_a B_b : ℕ} [NeZero q]
    (needRlk : Prop) [Decidable needRlk]
    (secretLaw errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (ev : Set Bool) (δ_s δ_ksk δ_a δ_b : ℝ≥0)
    (hs : needRlk → secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hksk : needRlk → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (ha : errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (pred : Negacyclic ℤ d → KeySwitchKey d q ℓ →
      Negacyclic (ZMod q) d → Negacyclic ℤ d →
      Negacyclic (ZMod q) d → Negacyclic ℤ d → Bool)
    (hgood : ∀ s rlk a_a e_a a_b e_b,
      (needRlk → ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (needRlk → ∃ e_rlk : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_rlk ∧
        ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      (∀ i, |e_a.coeffs i| ≤ (B_a : ℤ)) →
      (∀ i, |e_b.coeffs i| ≤ (B_b : ℤ)) →
      pred s rlk a_a e_a a_b e_b ∉ ev) :
    (if needRlk then
      secretLaw.bind fun s =>
        (kskLaw ℓ b (rlkErrLaw.map (castPoly (q := q)))
          (castPoly s) (castPoly s ^ 2)).bind fun rlk =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
            errALaw.bind fun e_a =>
              (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
                errBLaw.map fun e_b => pred s rlk a_a e_a a_b e_b
    else
      secretLaw.bind fun s =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
          errALaw.bind fun e_a =>
            (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
              errBLaw.map fun e_b => pred s ⟨fun _ => ⟨0, 0⟩⟩ a_a e_a a_b e_b).toOuterMeasure ev ≤
      (((if needRlk then δ_s + (ℓ : ℝ≥0) * δ_ksk else 0) + (δ_a + δ_b) : ℝ≥0) : ℝ≥0∞) := by
  refine toOuterMeasure_rlkCond_bind_le needRlk secretLaw rlkErrLaw ev δ_s δ_ksk (δ_a + δ_b)
    hs (fun hr _ => hksk hr) _ fun s rlk hs' hrlk' => ?_
  refine toOuterMeasure_encBind_le errALaw ev ha _ fun a_a e_a he_a => ?_
  exact toOuterMeasure_encMap_le errBLaw ev hb _ fun a_b e_b he_b =>
    hgood s rlk a_a e_a a_b e_b hs' hrlk' he_a he_b

/-! ### 2. Homomorphic Equality (`bfvEq`) -/

/-- Probabilistic decoding-error game for `bfvEq`: returns `pure false` on subsingleton plaintext
rings (`d = 0 ∨ t = 1`), skips relinearization-key sampling when `t < 3`, and otherwise checks
whether `decrypt t (castPoly s) (bfvEq t b ℓ rlk ct_a ct_b)` disagrees with
`Polynomial.aeval (m_a - m_b) (eqPoly t)`. -/
@[expose] noncomputable def bfvEqDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d) : Game :=
  let out := Polynomial.aeval (m_a - m_b) (eqPoly t)
  let emptyRLK : KeySwitchKey d q ℓ := ⟨fun _ => ⟨0, 0⟩⟩
  if d = 0 ∨ t = 1 then pure false
  else if 3 ≤ t then
    secretLaw.bind fun s =>
      (kskLaw ℓ b (rlkErrLaw.map (castPoly (q := q)))
        (castPoly s) (castPoly s ^ 2)).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
          errALaw.bind fun e_a =>
            (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
              errBLaw.map fun e_b =>
                decide (decrypt t (castPoly s)
                  (bfvEq t b ℓ rlk (encrypt t (castPoly s) a_a e_a m_a)
                    (encrypt t (castPoly s) a_b e_b m_b)) ≠ out)
  else
    secretLaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
        errALaw.bind fun e_a =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
            errBLaw.map fun e_b =>
              decide (decrypt t (castPoly s)
                (bfvEq t b ℓ emptyRLK (encrypt t (castPoly s) a_a e_a m_a)
                  (encrypt t (castPoly s) a_b e_b m_b)) ≠ out)

/-- Sharp tail-union bound for `bfvEqDecodeErrorGame`: returns `0` at `d = 0 ∨ t = 1`, and drops
`δ_s + ℓ * δ_ksk` when `t < 3`. -/
theorem succProbability_bfvEqDecodeErrorGame_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B_a B_b : ℕ)
    (secretLaw errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) →
      2 * (t * bfvEqNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q)
    (δ_s δ_a δ_b δ_ksk : ℝ≥0)
    (hs : d ≠ 0 → 3 ≤ t →
      secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (ha : ¬ (d = 0 ∨ t = 1) →
      errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : ¬ (d = 0 ∨ t = 1) →
      errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hksk : d ≠ 0 → 3 ≤ t →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bfvEqDecodeErrorGame q b ℓ secretLaw errALaw errBLaw rlkErrLaw m_a m_b).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else δ_a + δ_b + if 3 ≤ t then δ_s + (ℓ : ℝ≥0) * δ_ksk else 0 := by
  by_cases hdeg : d = 0 ∨ t = 1
  · simp [bfvEqDecodeErrorGame, hdeg, Game.succProbability]
  have hd0 : d ≠ 0 := fun h => hdeg (Or.inl h)
  simp only [hdeg, ↓reduceIte]
  unfold bfvEqDecodeErrorGame
  simp only [hdeg, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  rw [add_comm]
  exact toOuterMeasure_twoInput_condKey_le (3 ≤ t) secretLaw errALaw errBLaw rlkErrLaw {true}
    δ_s δ_ksk δ_a δ_b (hs hd0) (hksk hd0) (ha hdeg) (hb hdeg) _
    fun s rlk a_a e_a a_b e_b hs' hrlk' he_a he_b => by
      have hok := bfvEq_decrypt_correct s rlk (encrypt t (castPoly s) a_a e_a m_a)
        (encrypt t (castPoly s) a_b e_b m_b) m_a m_b e_a e_b
        (phase_encrypt t (castPoly s) a_a e_a m_a) (phase_encrypt t (castPoly s) a_b e_b m_b)
        he_a he_b (fun ht3 => by
          obtain ⟨e_rlk, hk, hbd⟩ := hrlk' ht3
          exact ⟨hq_decomp hd0 ht3, hs' ht3, e_rlk, hk, hbd⟩) (hdec hdeg)
      simp [hok]

/-- Independent sub-Gaussian tail specialization of
`succProbability_bfvEqDecodeErrorGame_le` with distinct finite coordinate carriers and unguarded
variance proxies `σ_s, σ_a, σ_b, σ_ksk : ℝ≥0`. -/
theorem succProbability_bfvEqDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero t] [NeZero q] {Ω_s Ω_a Ω_b Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_s B_a B_b : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_a : Ω_a → ℤ) (μ_a : Fin d → PMF Ω_a) (σ_a : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : Fin d → PMF Ω_b) (σ_b : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_a : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_a x : ℝ)) (σ_a ^ 2) (μ_a i).toMeasure)
    (hsub_b : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b i).toMeasure)
    (hsub_ksk : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m_a m_b : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) →
      2 * (t * bfvEqNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q) :
    (bfvEqDecodeErrorGame q b ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun i => val_a (ω i))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun i => val_b (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      m_a m_b).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
        if 3 ≤ t then
          Real.toNNReal
            ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
          (ℓ : ℝ≥0) * Real.toNNReal
            ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))
        else 0 :=
  succProbability_bfvEqDecodeErrorGame_le b ℓ B_ksk B_s B_a B_b _ _ _ _ m_a m_b
    hq_decomp hdec _ _ _ _
    (fun hd0 ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hd0 ht3))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_a val_a σ_a B_a (hsub_a hdeg))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_b val_b σ_b B_b (hsub_b hdeg))
    (fun hd0 ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd0 ht3))

/-- Exact `= 1` plaintext-shift sharpness for `bfvEqDecodeErrorGame`: shifting `errALaw` by
`(delta q t : ℤ) • plainLift δm` whenever `aeval (m_a + δm - m_b) (eqPoly t) ≠
aeval (m_a - m_b) (eqPoly t)` forces decoding error on every supported draw, tracking the exact
wrap-around noise `B_a + q % t` for all `q`. -/
theorem succProbability_bfvEqDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B_a B_b : ℕ)
    (secretLaw errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b δm : Negacyclic (ZMod t) d)
    (hne : Polynomial.aeval (m_a + δm - m_b) (eqPoly t) ≠
      Polynomial.aeval (m_a - m_b) (eqPoly t))
    (hq_decomp : 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * bfvEqNoise d t q b ℓ B_ksk B_s (B_a + q % t) B_b + (q % t) * (t - 1)) < q)
    (hs_supp : 3 ≤ t → ∀ s ∈ secretLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (ha_supp : ∀ e ∈ errALaw.support, ∀ i, |e.coeffs i| ≤ (B_a : ℤ))
    (hb_supp : ∀ e ∈ errBLaw.support, ∀ i, |e.coeffs i| ≤ (B_b : ℤ))
    (hksk_supp : 3 ≤ t → ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := (delta q t : ℤ) • plainLift δm
    (bfvEqDecodeErrorGame q b ℓ secretLaw (errALaw.map (· + e_shift)) errBLaw rlkErrLaw
      m_a m_b).succProbability = 1 := by
  intro e_shift
  have hdeg : ¬ (d = 0 ∨ t = 1) := not_deg_of_ne hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero := toOuterMeasure_twoInput_condKey_le (q := q) (ℓ := ℓ) (b := b)
    (B_s := B_s) (B_ksk := B_ksk) (3 ≤ t) secretLaw errALaw errBLaw rlkErrLaw {false} 0 0 0 0
    (fun ht3 => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs_supp ht3))
    (fun ht3 => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp ht3))
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp ha_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hb_supp)
    (fun s rlk a_a e_a a_b e_b => decide (decrypt t (castPoly s)
      (bfvEq t b ℓ rlk (encrypt t (castPoly s) a_a (e_a + e_shift) m_a)
        (encrypt t (castPoly s) a_b e_b m_b)) ≠ Polynomial.aeval (m_a - m_b) (eqPoly t)))
    fun s rlk a_a e_a a_b e_b hs' hrlk' he_a he_b => by
      obtain ⟨hph_a, hv_a⟩ := phase_encrypt_add_shift (castPoly (q := q) s) a_a e_a he_a m_a δm
      have hok := bfvEq_decrypt_correct s rlk
        (encrypt t (castPoly s) a_a (e_a + e_shift) m_a)
        (encrypt t (castPoly s) a_b e_b m_b) (m_a + δm) m_b _ e_b
        hph_a (phase_encrypt t (castPoly s) a_b e_b m_b) hv_a he_b
        (fun ht3 => by
          obtain ⟨e_rlk, hk, hbd⟩ := hrlk' ht3
          exact ⟨hq_decomp ht3, hs' ht3, e_rlk, hk, hbd⟩) hdec
      simp [hok, hne]
  by_cases ht3 : 3 ≤ t
  · simpa only [bfvEqDecodeErrorGame, hdeg, ht3, ↓reduceIte, PMF.bind_map, Function.comp_def,
      mul_zero, add_zero, ENNReal.coe_zero] using hzero
  · simpa only [bfvEqDecodeErrorGame, hdeg, ht3, ↓reduceIte, PMF.bind_map, Function.comp_def,
      add_zero, ENNReal.coe_zero] using hzero

/-! ### 3. Homomorphic Selection (`bfvSelect`) -/

/-- Probabilistic decoding-error game for `bfvSelect`: returns `pure false` on subsingleton
plaintext rings (`d = 0 ∨ t = 1`), and otherwise samples a secret, relinearization key, and three
input ciphertexts and checks whether `decrypt t (castPoly s) (bfvSelect t b ℓ rlk ct_c ct_x ct_y)`
disagrees with `m_y + m_c * (m_x - m_y)`. -/
@[expose] noncomputable def bfvSelectDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw errCLaw errXLaw errYLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_c m_x m_y : Negacyclic (ZMod t) d) : Game :=
  let out := m_y + m_c * (m_x - m_y)
  if d = 0 ∨ t = 1 then pure false
  else
    secretLaw.bind fun s =>
      (kskLaw ℓ b (rlkErrLaw.map (castPoly (q := q)))
        (castPoly s) (castPoly s ^ 2)).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_c =>
          errCLaw.bind fun e_c =>
            (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_x =>
              errXLaw.bind fun e_x =>
                (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_y =>
                  errYLaw.map fun e_y =>
                    decide (decrypt t (castPoly s)
                      (bfvSelect t b ℓ rlk (encrypt t (castPoly s) a_c e_c m_c)
                        (encrypt t (castPoly s) a_x e_x m_x)
                        (encrypt t (castPoly s) a_y e_y m_y)) ≠ out)

/-- Tail-union bound for `bfvSelectDecodeErrorGame`: returns `0` at `d = 0 ∨ t = 1`, and otherwise
bounds failure by `δ_c + δ_x + δ_y + δ_s + ℓ * δ_ksk`. -/
theorem succProbability_bfvSelectDecodeErrorGame_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B_c B_x B_y : ℕ)
    (secretLaw errCLaw errXLaw errYLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_c m_x m_y : Negacyclic (ZMod t) d)
    (hq_decomp : ¬ (d = 0 ∨ t = 1) → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) →
      2 * (t * bfvSelectNoise d t q b ℓ B_ksk B_s B_c B_x B_y + (q % t) * (t - 1)) < q)
    (δ_s δ_c δ_x δ_y δ_ksk : ℝ≥0)
    (hs : ¬ (d = 0 ∨ t = 1) →
      secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hc : ¬ (d = 0 ∨ t = 1) →
      errCLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_c : ℤ)} ≤ δ_c)
    (hx : ¬ (d = 0 ∨ t = 1) →
      errXLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_x : ℤ)} ≤ δ_x)
    (hy : ¬ (d = 0 ∨ t = 1) →
      errYLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_y : ℤ)} ≤ δ_y)
    (hksk : ¬ (d = 0 ∨ t = 1) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bfvSelectDecodeErrorGame q b ℓ secretLaw errCLaw errXLaw errYLaw rlkErrLaw
      m_c m_x m_y).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else δ_c + δ_x + δ_y + δ_s + (ℓ : ℝ≥0) * δ_ksk := by
  by_cases hdeg : d = 0 ∨ t = 1
  · simp [bfvSelectDecodeErrorGame, hdeg, Game.succProbability]
  simp only [hdeg, ↓reduceIte]
  unfold bfvSelectDecodeErrorGame
  simp only [hdeg, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have hrearr : δ_c + δ_x + δ_y + δ_s + (ℓ : ℝ≥0) * δ_ksk =
      δ_s + ((ℓ : ℝ≥0) * δ_ksk + (δ_c + (δ_x + δ_y))) := by ring
  rw [hrearr]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le secretLaw _ _ {true} (hs hdeg) fun s hs' => ?_
  refine toOuterMeasure_kskLaw_bind_le rlkErrLaw (castPoly s) (castPoly s ^ 2) (hksk hdeg)
    {true} _ fun rlk ⟨e_rlk, hrlk, hbd⟩ => ?_
  refine toOuterMeasure_encBind_le errCLaw {true} (hc hdeg) _ fun a_c e_c he_c => ?_
  refine toOuterMeasure_encBind_le errXLaw {true} (hx hdeg) _ fun a_x e_x he_x => ?_
  refine toOuterMeasure_encMap_le errYLaw {true} (hy hdeg) _ fun a_y e_y he_y => ?_
  have hok := bfvSelect_decrypt_correct (hq_decomp hdeg) s hs' rlk e_rlk hrlk hbd
    (encrypt t (castPoly s) a_c e_c m_c) (encrypt t (castPoly s) a_x e_x m_x)
    (encrypt t (castPoly s) a_y e_y m_y) m_c m_x m_y e_c e_x e_y
    (phase_encrypt t (castPoly s) a_c e_c m_c) (phase_encrypt t (castPoly s) a_x e_x m_x)
    (phase_encrypt t (castPoly s) a_y e_y m_y) he_c he_x he_y (hdec hdeg)
  simp [hok]

/-- Independent sub-Gaussian tail specialization of
`succProbability_bfvSelectDecodeErrorGame_le` with distinct finite coordinate carriers and unguarded
variance proxies `σ_s, σ_c, σ_x, σ_y, σ_ksk : ℝ≥0`. -/
theorem succProbability_bfvSelectDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero t] [NeZero q] {Ω_s Ω_c Ω_x Ω_y Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_c] [MeasurableSpace Ω_c] [MeasurableSingletonClass Ω_c]
    [Finite Ω_x] [MeasurableSpace Ω_x] [MeasurableSingletonClass Ω_x]
    [Finite Ω_y] [MeasurableSpace Ω_y] [MeasurableSingletonClass Ω_y]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_s B_c B_x B_y : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_c : Ω_c → ℤ) (μ_c : Fin d → PMF Ω_c) (σ_c : ℝ≥0)
    (val_x : Ω_x → ℤ) (μ_x : Fin d → PMF Ω_x) (σ_x : ℝ≥0)
    (val_y : Ω_y → ℤ) (μ_y : Fin d → PMF Ω_y) (σ_y : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_c : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_c x : ℝ)) (σ_c ^ 2) (μ_c i).toMeasure)
    (hsub_x : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_x x : ℝ)) (σ_x ^ 2) (μ_x i).toMeasure)
    (hsub_y : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_y x : ℝ)) (σ_y ^ 2) (μ_y i).toMeasure)
    (hsub_ksk : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m_c m_x m_y : Negacyclic (ZMod t) d)
    (hq_decomp : ¬ (d = 0 ∨ t = 1) → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) →
      2 * (t * bfvSelectNoise d t q b ℓ B_ksk B_s B_c B_x B_y + (q % t) * (t - 1)) < q) :
    (bfvSelectDecodeErrorGame q b ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_c).map fun ω => Negacyclic.ofCoeffs fun i => val_c (ω i))
      ((Probability.PMF.pi μ_x).map fun ω => Negacyclic.ofCoeffs fun i => val_x (ω i))
      ((Probability.PMF.pi μ_y).map fun ω => Negacyclic.ofCoeffs fun i => val_y (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      m_c m_x m_y).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_c + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_c : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_x + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_x : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_y + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_y : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        (ℓ : ℝ≥0) * Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) :=
  succProbability_bfvSelectDecodeErrorGame_le b ℓ B_ksk B_s B_c B_x B_y _ _ _ _ _ m_c m_x m_y
    hq_decomp hdec _ _ _ _ _
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hdeg))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_c val_c σ_c B_c (hsub_c hdeg))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_x val_x σ_x B_x (hsub_x hdeg))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_y val_y σ_y B_y (hsub_y hdeg))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hdeg))

/-- Exact `= 1` plaintext-shift sharpness for `bfvSelectDecodeErrorGame`: shifting selector
error law `errCLaw` by `(delta q t : ℤ) • plainLift δm` whenever
`m_y + (m_c + δm) * (m_x - m_y) ≠ m_y + m_c * (m_x - m_y)` forces decoding error on every supported
draw, tracking the exact wrap-around noise `B_c + q % t` for all `q`. -/
theorem succProbability_bfvSelectDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B_c B_x B_y : ℕ)
    (secretLaw errCLaw errXLaw errYLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_c m_x m_y δm : Negacyclic (ZMod t) d)
    (hne : m_y + (m_c + δm) * (m_x - m_y) ≠ m_y + m_c * (m_x - m_y))
    (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * bfvSelectNoise d t q b ℓ B_ksk B_s (B_c + q % t) B_x B_y +
      (q % t) * (t - 1)) < q)
    (hs_supp : ∀ s ∈ secretLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hc_supp : ∀ e ∈ errCLaw.support, ∀ i, |e.coeffs i| ≤ (B_c : ℤ))
    (hx_supp : ∀ e ∈ errXLaw.support, ∀ i, |e.coeffs i| ≤ (B_x : ℤ))
    (hy_supp : ∀ e ∈ errYLaw.support, ∀ i, |e.coeffs i| ≤ (B_y : ℤ))
    (hksk_supp : ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := (delta q t : ℤ) • plainLift δm
    (bfvSelectDecodeErrorGame q b ℓ secretLaw (errCLaw.map (· + e_shift)) errXLaw errYLaw
      rlkErrLaw m_c m_x m_y).succProbability = 1 := by
  intro e_shift
  have hdeg : ¬ (d = 0 ∨ t = 1) := not_deg_of_ne hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold bfvSelectDecodeErrorGame
  simp only [hdeg, ↓reduceIte, PMF.bind_map, Function.comp_def]
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le secretLaw _ _ {false} (err := 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs_supp) fun s hs' => ?_).trans_eq
    (by simp only [add_zero, ENNReal.coe_zero])
  refine (toOuterMeasure_kskLaw_bind_le rlkErrLaw (castPoly s) (castPoly s ^ 2)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hksk_supp) {false} _ (errRest := 0)
    fun rlk ⟨e_rlk, hrlk, hbd⟩ => ?_).trans_eq (by simp only [mul_zero, add_zero])
  refine (toOuterMeasure_encBind_le errCLaw {false} (err := 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hc_supp) _ fun a_c e_c he_c => ?_).trans_eq
    (by simp only [add_zero])
  refine (toOuterMeasure_encBind_le errXLaw {false} (err := 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hx_supp) _ fun a_x e_x he_x => ?_).trans_eq
    (by simp only [add_zero])
  refine toOuterMeasure_encMap_le errYLaw {false}
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hy_supp) _ fun a_y e_y he_y => ?_
  obtain ⟨hph_c, hv_c⟩ := phase_encrypt_add_shift (castPoly (q := q) s) a_c e_c he_c m_c δm
  have hok := bfvSelect_decrypt_correct hq_decomp s hs' rlk e_rlk hrlk hbd
    (encrypt t (castPoly s) a_c (e_c + e_shift) m_c) (encrypt t (castPoly s) a_x e_x m_x)
    (encrypt t (castPoly s) a_y e_y m_y) (m_c + δm) m_x m_y _ e_x e_y
    hph_c (phase_encrypt t (castPoly s) a_x e_x m_x) (phase_encrypt t (castPoly s) a_y e_y m_y)
    hv_c he_x he_y hdec
  simp [hok, hne]

/-! ### 4. Homomorphic Sign (`bfvSign`) -/

/-- Probabilistic decoding-error game for `bfvSign`: returns `pure false` on subsingleton plaintext
rings (`d = 0 ∨ t = 1`), skips relinearization-key sampling when `t < 5`, and otherwise checks
whether `decrypt t (castPoly s) (bfvSign t b ℓ rlk ct)` disagrees with
`Polynomial.aeval m (signPoly t)`. -/
@[expose] noncomputable def bfvSignDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  let out := Polynomial.aeval m (signPoly t)
  let emptyRLK : KeySwitchKey d q ℓ := ⟨fun _ => ⟨0, 0⟩⟩
  if d = 0 ∨ t = 1 then pure false
  else if 5 ≤ t then
    secretLaw.bind fun s =>
      (kskLaw ℓ b (rlkErrLaw.map (castPoly (q := q)))
        (castPoly s) (castPoly s ^ 2)).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          inErrLaw.map fun e_in =>
            decide (decrypt t (castPoly s)
              (bfvSign t b ℓ rlk (encrypt t (castPoly s) a e_in m)) ≠ out)
  else
    secretLaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        inErrLaw.map fun e_in =>
          decide (decrypt t (castPoly s)
            (bfvSign t b ℓ emptyRLK (encrypt t (castPoly s) a e_in m)) ≠ out)

/-- Sharp tail-union bound for `bfvSignDecodeErrorGame`: for odd `t`, returns `0` at `d = 0 ∨ t = 1`
and drops `δ_s + ℓ * δ_ksk` when `t < 5`. -/
theorem succProbability_bfvSignDecodeErrorGame_le {d t q : ℕ} [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_s B_in : ℕ)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) →
      2 * (t * bfvSignNoise d t q b ℓ B_ksk B_s B_in + (q % t) * (t - 1)) < q)
    (δ_s δ_in δ_ksk : ℝ≥0)
    (hs : d ≠ 0 → 5 ≤ t →
      secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : ¬ (d = 0 ∨ t = 1) →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : d ≠ 0 → 5 ≤ t →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bfvSignDecodeErrorGame q b ℓ secretLaw inErrLaw rlkErrLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else δ_in + if 5 ≤ t then δ_s + (ℓ : ℝ≥0) * δ_ksk else 0 := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  by_cases hdeg : d = 0 ∨ t = 1
  · simp [bfvSignDecodeErrorGame, hdeg, Game.succProbability]
  have hd0 : d ≠ 0 := fun h => hdeg (Or.inl h)
  simp only [hdeg, ↓reduceIte]
  unfold bfvSignDecodeErrorGame
  simp only [hdeg, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  rw [add_comm]
  refine toOuterMeasure_rlkCond_bind_le (5 ≤ t) secretLaw rlkErrLaw {true} δ_s δ_ksk δ_in
    (hs hd0) (fun ht5 _ => hksk hd0 ht5) _ fun s rlk hs' hrlk' => ?_
  refine toOuterMeasure_encMap_le inErrLaw {true} (hin hdeg) _ fun a e_in he_in => ?_
  have hok := bfvSign_decrypt_correct ht s rlk (encrypt t (castPoly s) a e_in m) m e_in
    (phase_encrypt t (castPoly s) a e_in m) he_in
    (fun ht5 => by
      obtain ⟨e_rlk, hk, hbd⟩ := hrlk' ht5
      exact ⟨hq_decomp hd0 ht5, hs' ht5, e_rlk, hk, hbd⟩) (hdec hdeg)
  simp [hok]

/-- Independent sub-Gaussian tail specialization of
`succProbability_bfvSignDecodeErrorGame_le` with distinct finite coordinate carriers and unguarded
variance proxies `σ_s, σ_in, σ_ksk : ℝ≥0`. -/
theorem succProbability_bfvSignDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero q] (ht : Odd t) {Ω_s Ω_in Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_s B_in : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin d → PMF Ω_in) (σ_in : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : d ≠ 0 → 5 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_ksk : d ≠ 0 → 5 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) →
      2 * (t * bfvSignNoise d t q b ℓ B_ksk B_s B_in + (q % t) * (t - 1)) < q) :
    (bfvSignDecodeErrorGame q b ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
        + if 5 ≤ t then
            Real.toNNReal
              ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
            (ℓ : ℝ≥0) * Real.toNNReal
              ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))
          else 0 :=
  succProbability_bfvSignDecodeErrorGame_le ht b ℓ B_ksk B_s B_in _ _ _ m hq_decomp hdec _ _ _
    (fun hd0 ht5 => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hd0 ht5))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hdeg))
    (fun hd0 ht5 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd0 ht5))

/-- Exact `= 1` plaintext-shift sharpness for `bfvSignDecodeErrorGame`: shifting `inErrLaw` by
`(delta q t : ℤ) • plainLift δm` whenever `aeval (m + δm) (signPoly t) ≠ aeval m (signPoly t)`
forces decoding error on every supported draw, tracking wrap-around noise `B_in + q % t` for all
`q`. -/
theorem succProbability_bfvSignDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_s B_in : ℕ)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m δm : Negacyclic (ZMod t) d)
    (hne : Polynomial.aeval (m + δm) (signPoly t) ≠ Polynomial.aeval m (signPoly t))
    (hq_decomp : 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * bfvSignNoise d t q b ℓ B_ksk B_s (B_in + q % t) + (q % t) * (t - 1)) < q)
    (hs_supp : 5 ≤ t → ∀ s ∈ secretLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hin_supp : ∀ e ∈ inErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_in : ℤ))
    (hksk_supp : 5 ≤ t → ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := (delta q t : ℤ) • plainLift δm
    (bfvSignDecodeErrorGame q b ℓ secretLaw (inErrLaw.map (· + e_shift)) rlkErrLaw
      m).succProbability = 1 := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  intro e_shift
  have hdeg : ¬ (d = 0 ∨ t = 1) := not_deg_of_ne hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero := toOuterMeasure_rlkCond_bind_le (q := q) (ℓ := ℓ) (b := b)
    (B_s := B_s) (B_ksk := B_ksk) (5 ≤ t) secretLaw rlkErrLaw {false} 0 0 0
    (fun ht5 => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs_supp ht5))
    (fun ht5 _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp ht5))
    (fun s rlk => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      inErrLaw.map fun e_in =>
        decide (decrypt t (castPoly s)
          (bfvSign t b ℓ rlk (encrypt t (castPoly s) a (e_in + e_shift) m)) ≠
          Polynomial.aeval m (signPoly t)))
    fun s rlk hs' hrlk' => by
      refine toOuterMeasure_encMap_le inErrLaw {false}
        (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hin_supp) _ fun a e_in he_in => ?_
      obtain ⟨hph, hv⟩ := phase_encrypt_add_shift (castPoly (q := q) s) a e_in he_in m δm
      have hok := bfvSign_decrypt_correct ht s rlk
        (encrypt t (castPoly s) a (e_in + e_shift) m) (m + δm) _ hph hv
        (fun ht5 => by
          obtain ⟨e_rlk, hk, hbd⟩ := hrlk' ht5
          exact ⟨hq_decomp ht5, hs' ht5, e_rlk, hk, hbd⟩) hdec
      simp [hok, hne]
  by_cases ht5 : 5 ≤ t
  · simpa only [bfvSignDecodeErrorGame, hdeg, ht5, ↓reduceIte, PMF.map_comp, Function.comp_def,
      mul_zero, add_zero, ENNReal.coe_zero] using hzero
  · simpa only [bfvSignDecodeErrorGame, hdeg, ht5, ↓reduceIte, PMF.map_comp, Function.comp_def,
      add_zero, ENNReal.coe_zero] using hzero

/-! ### 5. Homomorphic Less-Than (`bfvLt`) -/

/-- Probabilistic decoding-error game for `bfvLt`: returns `pure false` on subsingleton plaintext
rings (`d = 0 ∨ t = 1`), and otherwise samples a secret, relinearization key, and two input
ciphertexts and checks whether `decrypt t (castPoly s) (bfvLt t b ℓ rlk ct_a ct_b)` disagrees with
`Polynomial.aeval (m_b - m_a) (ltPoly t)`. -/
@[expose] noncomputable def bfvLtDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d) : Game :=
  let out := Polynomial.aeval (m_b - m_a) (ltPoly t)
  if d = 0 ∨ t = 1 then pure false
  else
    secretLaw.bind fun s =>
      (kskLaw ℓ b (rlkErrLaw.map (castPoly (q := q)))
        (castPoly s) (castPoly s ^ 2)).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
          errALaw.bind fun e_a =>
            (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
              errBLaw.map fun e_b =>
                decide (decrypt t (castPoly s)
                  (bfvLt t b ℓ rlk (encrypt t (castPoly s) a_a e_a m_a)
                    (encrypt t (castPoly s) a_b e_b m_b)) ≠ out)

/-- Tail-union bound for `bfvLtDecodeErrorGame`: for odd `t`, returns `0` at `d = 0 ∨ t = 1`, and
otherwise bounds failure by `δ_a + δ_b + δ_s + ℓ * δ_ksk`. -/
theorem succProbability_bfvLtDecodeErrorGame_le {d t q : ℕ} [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_s B_a B_b : ℕ)
    (secretLaw errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d)
    (hq_decomp : ¬ (d = 0 ∨ t = 1) → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) →
      2 * (t * bfvLtNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q)
    (δ_s δ_a δ_b δ_ksk : ℝ≥0)
    (hs : ¬ (d = 0 ∨ t = 1) →
      secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (ha : ¬ (d = 0 ∨ t = 1) →
      errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : ¬ (d = 0 ∨ t = 1) →
      errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hksk : ¬ (d = 0 ∨ t = 1) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bfvLtDecodeErrorGame q b ℓ secretLaw errALaw errBLaw rlkErrLaw m_a m_b).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else δ_a + δ_b + δ_s + (ℓ : ℝ≥0) * δ_ksk := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  by_cases hdeg : d = 0 ∨ t = 1
  · simp [bfvLtDecodeErrorGame, hdeg, Game.succProbability]
  simp only [hdeg, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have hrearr : δ_a + δ_b + δ_s + (ℓ : ℝ≥0) * δ_ksk =
      δ_s + (ℓ : ℝ≥0) * δ_ksk + (δ_a + δ_b) := by ring
  rw [hrearr]
  have hres := toOuterMeasure_twoInput_condKey_le True secretLaw errALaw errBLaw rlkErrLaw {true}
    δ_s δ_ksk δ_a δ_b (fun _ => hs hdeg) (fun _ => hksk hdeg) (ha hdeg) (hb hdeg)
    (fun s rlk a_a e_a a_b e_b => decide (decrypt t (castPoly s)
      (bfvLt t b ℓ rlk (encrypt t (castPoly s) a_a e_a m_a)
        (encrypt t (castPoly s) a_b e_b m_b)) ≠ Polynomial.aeval (m_b - m_a) (ltPoly t)))
    fun s rlk a_a e_a a_b e_b hs' hrlk' he_a he_b => by
      obtain ⟨e_rlk, hk, hbd⟩ := hrlk' trivial
      have hok := bfvLt_decrypt_correct ht s rlk (encrypt t (castPoly s) a_a e_a m_a)
        (encrypt t (castPoly s) a_b e_b m_b) m_a m_b e_a e_b
        (phase_encrypt t (castPoly s) a_a e_a m_a) (phase_encrypt t (castPoly s) a_b e_b m_b)
        he_a he_b (fun _ => ⟨hq_decomp hdeg, hs' trivial, e_rlk, hk, hbd⟩) (hdec hdeg)
      simp [hok]
  simpa only [bfvLtDecodeErrorGame, hdeg, ite_true, ite_false] using hres

/-- Independent sub-Gaussian tail specialization of
`succProbability_bfvLtDecodeErrorGame_le` with distinct finite coordinate carriers and unguarded
variance proxies `σ_s, σ_a, σ_b, σ_ksk : ℝ≥0`. -/
theorem succProbability_bfvLtDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero q] (ht : Odd t) {Ω_s Ω_a Ω_b Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_s B_a B_b : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_a : Ω_a → ℤ) (μ_a : Fin d → PMF Ω_a) (σ_a : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : Fin d → PMF Ω_b) (σ_b : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_a : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_a x : ℝ)) (σ_a ^ 2) (μ_a i).toMeasure)
    (hsub_b : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b i).toMeasure)
    (hsub_ksk : ¬ (d = 0 ∨ t = 1) →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m_a m_b : Negacyclic (ZMod t) d)
    (hq_decomp : ¬ (d = 0 ∨ t = 1) → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) →
      2 * (t * bfvLtNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q) :
    (bfvLtDecodeErrorGame q b ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun i => val_a (ω i))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun i => val_b (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      m_a m_b).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        (ℓ : ℝ≥0) * Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) :=
  succProbability_bfvLtDecodeErrorGame_le ht b ℓ B_ksk B_s B_a B_b _ _ _ _ m_a m_b
    hq_decomp hdec _ _ _ _
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hdeg))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_a val_a σ_a B_a (hsub_a hdeg))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_b val_b σ_b B_b (hsub_b hdeg))
    (fun hdeg => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hdeg))

/-- Exact `= 1` plaintext-shift sharpness for `bfvLtDecodeErrorGame`: shifting `errBLaw` by
`(delta q t : ℤ) • plainLift δm` whenever `aeval (m_b + δm - m_a) (ltPoly t) ≠
aeval (m_b - m_a) (ltPoly t)` forces decoding error on every supported draw, tracking the exact
wrap-around noise `B_b + q % t` for all `q`. -/
theorem succProbability_bfvLtDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_s B_a B_b : ℕ)
    (secretLaw errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b δm : Negacyclic (ZMod t) d)
    (hne : Polynomial.aeval (m_b + δm - m_a) (ltPoly t) ≠
      Polynomial.aeval (m_b - m_a) (ltPoly t))
    (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * bfvLtNoise d t q b ℓ B_ksk B_s B_a (B_b + q % t) + (q % t) * (t - 1)) < q)
    (hs_supp : ∀ s ∈ secretLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (ha_supp : ∀ e ∈ errALaw.support, ∀ i, |e.coeffs i| ≤ (B_a : ℤ))
    (hb_supp : ∀ e ∈ errBLaw.support, ∀ i, |e.coeffs i| ≤ (B_b : ℤ))
    (hksk_supp : ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := (delta q t : ℤ) • plainLift δm
    (bfvLtDecodeErrorGame q b ℓ secretLaw errALaw (errBLaw.map (· + e_shift)) rlkErrLaw
      m_a m_b).succProbability = 1 := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  intro e_shift
  have hdeg : ¬ (d = 0 ∨ t = 1) := not_deg_of_ne hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero := toOuterMeasure_twoInput_condKey_le (q := q) (ℓ := ℓ) (b := b)
    (B_s := B_s) (B_ksk := B_ksk) True secretLaw errALaw errBLaw rlkErrLaw {false} 0 0 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs_supp)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hksk_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp ha_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hb_supp)
    (fun s rlk a_a e_a a_b e_b => decide (decrypt t (castPoly s)
      (bfvLt t b ℓ rlk (encrypt t (castPoly s) a_a e_a m_a)
        (encrypt t (castPoly s) a_b (e_b + e_shift) m_b)) ≠
        Polynomial.aeval (m_b - m_a) (ltPoly t)))
    fun s rlk a_a e_a a_b e_b hs' hrlk' he_a he_b => by
      obtain ⟨hph_b, hv_b⟩ := phase_encrypt_add_shift (castPoly (q := q) s) a_b e_b he_b m_b δm
      obtain ⟨e_rlk, hk, hbd⟩ := hrlk' trivial
      have hok := bfvLt_decrypt_correct ht s rlk
        (encrypt t (castPoly s) a_a e_a m_a)
        (encrypt t (castPoly s) a_b (e_b + e_shift) m_b) m_a (m_b + δm) e_a _
        (phase_encrypt t (castPoly s) a_a e_a m_a) hph_b he_a hv_b
        (fun _ => ⟨hq_decomp, hs' trivial, e_rlk, hk, hbd⟩) hdec
      simp [hok, hne]
  simpa only [bfvLtDecodeErrorGame, hdeg, ite_true, ite_false, PMF.map_comp, Function.comp_def,
    mul_zero, add_zero, ENNReal.coe_zero] using hzero

/-! ### 6. Non-Degenerate and Boundary Witnesses -/

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)

private theorem witCoinLaw_supp {p : Negacyclic ℤ 2} (hp : p ∈ witCoinLaw.support) (i : Fin 2) :
    |p.coeffs i| ≤ (5 : ℤ) := by
  rw [witCoinLaw, PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h, witCoin]

private theorem wit_sg_le :
    Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) ≤
      1 / 25 := by
  have hexp : Real.exp (-(18 : ℝ)) ≤ 1 / 100 :=
    (Real.exp_le_half_pow 18 (by norm_num)).trans (by norm_num)
  refine NNReal.coe_le_coe.mp ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at hexp ⊢
  linarith

private theorem wit_mulNoise_le {B₁ B₂ C₁ C₂ : ℕ} (h1 : B₁ ≤ C₁) (h2 : B₂ ≤ C₂)
    (hC₁ : C₁ ≤ 2 * 10 ^ 6) (hC₂ : C₂ ≤ 2 * 10 ^ 6) :
    mulNoise 2 5 (2 ^ 35) 7 5 5 5 B₁ B₂ ≤ 68 * (C₁ + C₂) + 8000 := by
  have hfl : ⌊tensorNoiseBound 2 5 (2 ^ 35) 5 B₁ B₂⌋₊ ≤ 68 * (C₁ + C₂) + 1650 := by
    refine Nat.floor_le_of_le ?_
    have hb1 : (B₁ : ℚ) ≤ C₁ := by exact_mod_cast h1
    have hb2 : (B₂ : ℚ) ≤ C₂ := by exact_mod_cast h2
    have hc1 : (C₁ : ℚ) ≤ 2 * 10 ^ 6 := by exact_mod_cast hC₁
    have hc2 : (C₂ : ℚ) ≤ 2 * 10 ^ 6 := by exact_mod_cast hC₂
    have hprod : (B₁ : ℚ) * (B₂ : ℚ) ≤ (2 * 10 ^ 6) * (2 * 10 ^ 6) :=
      mul_le_mul (hb1.trans hc1) (hb2.trans hc2) (Nat.cast_nonneg B₂) (by norm_num)
    simp only [tensorNoiseBound, scaledProdNoiseBound]
    norm_num
    linarith
  dsimp only [mulNoise]
  omega

private theorem wit_pow4_le_of_le {B : ℕ} (hB : B ≤ 16) :
    bfvPowNoise 2 5 (2 ^ 35) 7 5 5 5 B 4 ≤ 1400000 := by
  rw [bfvPowNoise]
  norm_num [bfvPowNoise]
  have h2 : mulNoise 2 5 (2 ^ 35) 7 5 5 5 B B ≤ 10200 :=
    (wit_mulNoise_le hB hB (by omega) (by omega)).trans (by omega)
  exact (wit_mulNoise_le h2 h2 (by omega) (by omega)).trans (by omega)

private theorem wit_eq_hdec {B_a B_b : ℕ} (hsum : B_a + B_b + 3 ≤ 16) :
    2 * (5 * bfvEqNoise 2 5 (2 ^ 35) 7 5 5 5 B_a B_b + ((2 ^ 35) % 5) * (5 - 1)) < 2 ^ 35 := by
  have hmod : (2 ^ 35) % 5 = 3 := by decide
  have hpow := wit_pow4_le_of_le hsum
  simp only [bfvEqNoise, hmod, Nat.reduceSub] at hpow ⊢
  omega

private theorem wit_signNoise_le {B_in : ℕ} (hB : B_in ≤ 16) :
    bfvSignNoise 2 5 (2 ^ 35) 7 5 5 5 B_in ≤ 2900000 := by
  have hmod : (2 ^ 35) % 5 = 3 := by decide
  have hc0 : signPolyCoeff 5 0 = 2 := by decide
  have hc1 : signPolyCoeff 5 1 = 4 := by decide
  have hv2 : (2 : ZMod 5).val = 2 := rfl
  have hv4 : (4 : ZMod 5).val = 4 := rfl
  have h2 : mulNoise 2 5 (2 ^ 35) 7 5 5 5 B_in B_in ≤ 10200 :=
    (wit_mulNoise_le hB hB (by omega) (by omega)).trans (by omega)
  have h3 : bfvPowNoise 2 5 (2 ^ 35) 7 5 5 5 B_in 3 ≤ 703000 := by
    rw [bfvPowNoise]
    norm_num [bfvPowNoise]
    exact (wit_mulNoise_le h2 hB (by omega) (by omega)).trans (by omega)
  simp only [bfvSignNoise, bfvOddSumNoise, bfvScalarMulNoise, hmod, Nat.reduceSub, Nat.reduceDiv,
    Nat.reduceMul, Nat.reduceAdd, hc0, hc1, bfvPowNoise.eq_2,
    (by decide : (2 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 0), ↓reduceIte, hv2, hv4] at h3 ⊢
  omega

private theorem wit_sg_five_le :
    Real.toNNReal
      (((2 : ℕ) : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) ≤
      1 / 25 := by
  simpa only [Nat.cast_ofNat, NNReal.coe_one] using wit_sg_le

private theorem wit_sign_hdec {B_in : ℕ} (hB : B_in ≤ 16) :
    2 * (5 * bfvSignNoise 2 5 (2 ^ 35) 7 5 5 5 B_in + ((2 ^ 35) % 5) * (5 - 1)) < 2 ^ 35 := by
  have h := wit_signNoise_le hB
  rw [show (2 ^ 35) % 5 = 3 by decide]
  omega

private theorem wit_lt_hdec {B_b : ℕ} (hb : B_b ≤ 8) :
    2 * (5 * bfvLtNoise 2 5 (2 ^ 35) 7 5 5 5 5 B_b + ((2 ^ 35) % 5) * (5 - 1)) < 2 ^ 35 := by
  have hmod : (2 ^ 35) % 5 = 3 := by decide
  have hsg := wit_signNoise_le (B_in := B_b + 5 + 3) (by omega)
  have hp4 := wit_pow4_le_of_le (B := B_b + 5 + 3) (by omega)
  have hinv : (2 : ZMod 5)⁻¹.val = 3 := by
    rw [ZMod.inv_eq_of_mul_eq_one 5 2 3 rfl]
    rfl
  simp only [bfvLtNoise, bfvScalarMulNoise, hmod, hinv, Nat.reduceSub] at hsg hp4 ⊢
  omega

-- W1: Non-degenerate `bfvEq` and `bfvSelect` at `d = 2, t = 5, q = 2 ^ 35` (`q % 5 = 3 ≠ 0`),
-- `b = 7, ℓ = 5`, fair `±1` coin laws for secret, inputs, and RLK error: `< 1` sub-Gaussian
-- failure probability and exact `= 1` failure under plaintext shift `δm = 1`.
private example :
    let m_c : Negacyclic (ZMod 5) 2 := 0
    let m_x : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![4, 1]
    let m_y : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let e_shift : Negacyclic ℤ 2 := (delta (2 ^ 35) 5 : ℤ) • plainLift (1 : Negacyclic (ZMod 5) 2)
    (bfvEqDecodeErrorGame (t := 5) (2 ^ 35) 7 5 witCoinLaw witCoinLaw witCoinLaw witCoinLaw 0 0
        ).succProbability < 1 ∧
      (bfvEqDecodeErrorGame (t := 5) (2 ^ 35) 7 5 witCoinLaw (witCoinLaw.map (· + e_shift))
        witCoinLaw witCoinLaw 0 0).succProbability = 1 ∧
      (bfvSelectDecodeErrorGame (2 ^ 35) 7 5 witCoinLaw witCoinLaw witCoinLaw witCoinLaw witCoinLaw
        m_c m_x m_y).succProbability < 1 ∧
      (bfvSelectDecodeErrorGame (2 ^ 35) 7 5 witCoinLaw (witCoinLaw.map (· + e_shift)) witCoinLaw
        witCoinLaw witCoinLaw m_c m_x m_y).succProbability = 1 := by
  intro m_c m_x m_y e_shift
  have hne_eq : Polynomial.aeval ((0 : Negacyclic (ZMod 5) 2) + 1 - 0) (eqPoly 5) ≠
      Polynomial.aeval ((0 : Negacyclic (ZMod 5) 2) - 0) (eqPoly 5) := fun h => by
    have h0 : (0 : ZMod 5) = 1 := by simpa [eqPoly] using congrArg (fun p => p.coeffs 0) h
    exact absurd h0 (by decide)
  have hne_sel : m_y + (m_c + 1) * (m_x - m_y) ≠ m_y + m_c * (m_x - m_y) := fun h => by
    have h0 : (4 : ZMod 5) = 1 := by simpa [m_c, m_x, m_y] using congrArg (fun p => p.coeffs 0) h
    exact absurd h0 (by decide)
  have hsel_hdec {B_c : ℕ} (hc : B_c ≤ 8) :
      2 * (5 * bfvSelectNoise 2 5 (2 ^ 35) 7 5 5 5 B_c 5 5 + ((2 ^ 35) % 5) * (5 - 1)) <
        2 ^ 35 := by
    have hm := wit_mulNoise_le hc (by decide : 5 + 5 + (2 ^ 35) % 5 ≤ 13) (by omega) (by omega)
    have hmod : (2 ^ 35) % 5 = 3 := by decide
    simp only [bfvSelectNoise, hmod] at hm ⊢
    omega
  have heq_lt := succProbability_bfvEqDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 35) 7 5 5 5 5 5 witCoin _ 1 witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) 0 0
    (fun _ _ => by decide) (fun _ => wit_eq_hdec (by omega))
  have hsel_lt := succProbability_bfvSelectDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 35) 7 5 5 5 5 5 5
    witCoin _ 1 witCoin _ 1 witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) m_c m_x m_y
    (fun _ => by decide) (fun _ => hsel_hdec (by omega))
  have hsg := wit_sg_five_le
  refine ⟨heq_lt.trans_lt (by
      simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, show 3 ≤ 5 by decide, ↓reduceIte]
      calc _ ≤ (1 / 25 : ℝ≥0) + 1 / 25 + (1 / 25 + (5 : ℝ≥0) * (1 / 25)) :=
            add_le_add (add_le_add hsg hsg)
              (add_le_add hsg (mul_le_mul_of_nonneg_left hsg zero_le))
        _ < 1 := by norm_num),
    succProbability_bfvEqDecodeErrorGame_shift_eq_one 7 5 5 5 5 5
      witCoinLaw witCoinLaw witCoinLaw witCoinLaw 0 0 1 hne_eq (fun _ => by decide)
      (wit_eq_hdec (by decide)) (fun _ _ h => witCoinLaw_supp h)
      (fun _ h => witCoinLaw_supp h) (fun _ h => witCoinLaw_supp h)
      (fun _ _ h => witCoinLaw_supp h),
    hsel_lt.trans_lt (by
      simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, ↓reduceIte]
      calc _ ≤ (1 / 25 : ℝ≥0) + 1 / 25 + 1 / 25 + 1 / 25 + (5 : ℝ≥0) * (1 / 25) :=
            add_le_add (add_le_add (add_le_add (add_le_add hsg hsg) hsg) hsg)
              (mul_le_mul_of_nonneg_left hsg zero_le)
        _ < 1 := by norm_num),
    succProbability_bfvSelectDecodeErrorGame_shift_eq_one 7 5 5 5 5 5 5
      witCoinLaw witCoinLaw witCoinLaw witCoinLaw witCoinLaw m_c m_x m_y 1 hne_sel
      (by decide) (hsel_hdec (by decide)) (fun _ h => witCoinLaw_supp h)
      (fun _ h => witCoinLaw_supp h) (fun _ h => witCoinLaw_supp h)
      (fun _ h => witCoinLaw_supp h) (fun _ h => witCoinLaw_supp h)⟩

-- W2: Non-degenerate `bfvSign` and `bfvLt` at `d = 2, t = 5, q = 2 ^ 35` (`q % 5 = 3 ≠ 0`),
-- `b = 7, ℓ = 5`, fair `±1` coin laws: `< 1` sub-Gaussian failure probability and exact `= 1`
-- failure under plaintext shift `δm = 1`.
private example :
    let e_shift : Negacyclic ℤ 2 := (delta (2 ^ 35) 5 : ℤ) • plainLift (1 : Negacyclic (ZMod 5) 2)
    (bfvSignDecodeErrorGame (t := 5) (2 ^ 35) 7 5 witCoinLaw witCoinLaw witCoinLaw 0
        ).succProbability < 1 ∧
      (bfvSignDecodeErrorGame (t := 5) (2 ^ 35) 7 5 witCoinLaw (witCoinLaw.map (· + e_shift))
        witCoinLaw 0).succProbability = 1 ∧
      (bfvLtDecodeErrorGame (t := 5) (2 ^ 35) 7 5 witCoinLaw witCoinLaw witCoinLaw witCoinLaw 0 0
        ).succProbability < 1 ∧
      (bfvLtDecodeErrorGame (t := 5) (2 ^ 35) 7 5 witCoinLaw witCoinLaw
        (witCoinLaw.map (· + e_shift)) witCoinLaw 0 0).succProbability = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd 5 := ⟨2, by decide⟩
  intro e_shift
  have hne_sgn : Polynomial.aeval ((0 : Negacyclic (ZMod 5) 2) + 1) (signPoly 5) ≠
      Polynomial.aeval (0 : Negacyclic (ZMod 5) 2) (signPoly 5) := fun h => by
    rw [zero_add, ← map_one (algebraMap (ZMod 5) (Negacyclic (ZMod 5) 2)),
      ← map_zero (algebraMap (ZMod 5) (Negacyclic (ZMod 5) 2)),
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply] at h
    have h0 : (signPoly 5).eval 1 = (signPoly 5).eval 0 := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
        Negacyclic.coeffs_algebraMap, Fin.val_zero, ↓reduceIte] using
        congrArg (fun p => p.coeffs 0) h
    rw [eval_signPoly_zero hodd, eval_signPoly_pos (by decide) (by decide)] at h0
    exact absurd h0 (by decide)
  have hne_lt : Polynomial.aeval ((0 : Negacyclic (ZMod 5) 2) + 1 - 0) (ltPoly 5) ≠
      Polynomial.aeval ((0 : Negacyclic (ZMod 5) 2) - 0) (ltPoly 5) := fun h => by
    rw [zero_add, sub_zero, sub_self, ← map_one (algebraMap (ZMod 5) (Negacyclic (ZMod 5) 2)),
      ← map_zero (algebraMap (ZMod 5) (Negacyclic (ZMod 5) 2)),
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply] at h
    have h0 : (ltPoly 5).eval 1 = (ltPoly 5).eval 0 := by simpa using congrArg (·.coeffs 0) h
    simp only [ltPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, eval_signPoly_zero hodd,
      eval_signPoly_pos (x := (1 : ZMod 5)) (by decide) (by decide),
      ZMod.inv_eq_of_mul_eq_one 5 2 3 rfl] at h0
    exact absurd h0 (by decide)
  have hsgn_lt := succProbability_bfvSignDecodeErrorGame_le_of_subgaussian
    (d := 2) (q := 2 ^ 35) hodd 7 5 5 5 5 witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) 0
    (fun _ _ => by decide) (fun _ => wit_sign_hdec (by omega))
  have hlt_lt := succProbability_bfvLtDecodeErrorGame_le_of_subgaussian
    (d := 2) (q := 2 ^ 35) hodd 7 5 5 5 5 5 witCoin _ 1 witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) 0 0
    (fun _ => by decide) (fun _ => wit_lt_hdec (by omega))
  have hsg := wit_sg_five_le
  refine ⟨hsgn_lt.trans_lt (by
      simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, show 5 ≤ 5 by decide, ↓reduceIte]
      calc _ ≤ (1 / 25 : ℝ≥0) + (1 / 25 + (5 : ℝ≥0) * (1 / 25)) :=
            add_le_add hsg (add_le_add hsg (mul_le_mul_of_nonneg_left hsg zero_le))
        _ < 1 := by norm_num),
    succProbability_bfvSignDecodeErrorGame_shift_eq_one hodd 7 5 5 5 5
      witCoinLaw witCoinLaw witCoinLaw 0 1 hne_sgn (fun _ => by decide)
      (wit_sign_hdec (by decide)) (fun _ _ h => witCoinLaw_supp h)
      (fun _ h => witCoinLaw_supp h) (fun _ _ h => witCoinLaw_supp h),
    hlt_lt.trans_lt (by
      simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, ↓reduceIte]
      calc _ ≤ (1 / 25 : ℝ≥0) + 1 / 25 + 1 / 25 + (5 : ℝ≥0) * (1 / 25) :=
            add_le_add (add_le_add (add_le_add hsg hsg) hsg)
              (mul_le_mul_of_nonneg_left hsg zero_le)
        _ < 1 := by norm_num),
    succProbability_bfvLtDecodeErrorGame_shift_eq_one hodd 7 5 5 5 5 5
      witCoinLaw witCoinLaw witCoinLaw witCoinLaw 0 0 1 hne_lt (by decide)
      (wit_lt_hdec (by decide)) (fun _ h => witCoinLaw_supp h)
      (fun _ h => witCoinLaw_supp h) (fun _ h => witCoinLaw_supp h)
      (fun _ h => witCoinLaw_supp h)⟩

-- W3: No-RLK boundaries (`bfvEq` at `t = 2`, `bfvSign` at `t = 3`) universally quantified over
-- arbitrary `secretLaw` and `rlkErrLaw`, exercising the sharp `3 ≤ t` and `5 ≤ t` guards.
private example (secretLaw rlkErrLaw : PMF (Negacyclic ℤ 2)) :
    let e_shift2 : Negacyclic ℤ 2 := (delta 101 2 : ℤ) • plainLift (1 : Negacyclic (ZMod 2) 2)
    let e_shift3 : Negacyclic ℤ 2 := (delta 101 3 : ℤ) • plainLift (1 : Negacyclic (ZMod 3) 2)
    (bfvEqDecodeErrorGame (t := 2) 101 0 0 secretLaw witCoinLaw witCoinLaw rlkErrLaw 0 0
        ).succProbability < 1 ∧
      (bfvEqDecodeErrorGame (t := 2) 101 0 0 secretLaw (witCoinLaw.map (· + e_shift2)) witCoinLaw
        rlkErrLaw 0 0).succProbability = 1 ∧
      (bfvSignDecodeErrorGame (t := 3) 101 0 0 secretLaw witCoinLaw rlkErrLaw 0
        ).succProbability < 1 ∧
      (bfvSignDecodeErrorGame (t := 3) 101 0 0 secretLaw (witCoinLaw.map (· + e_shift3)) rlkErrLaw
        0).succProbability = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, by decide⟩
  intro e_shift2 e_shift3
  have hne2 : Polynomial.aeval ((0 : Negacyclic (ZMod 2) 2) + 1 - 0) (eqPoly 2) ≠
      Polynomial.aeval ((0 : Negacyclic (ZMod 2) 2) - 0) (eqPoly 2) := fun h => by
    have h0 := congrArg (fun p => p.coeffs 0) h
    simp [eqPoly] at h0
  have hne3 : Polynomial.aeval ((0 : Negacyclic (ZMod 3) 2) + 1) (signPoly 3) ≠
      Polynomial.aeval (0 : Negacyclic (ZMod 3) 2) (signPoly 3) := fun h => by
    rw [zero_add, ← map_one (algebraMap (ZMod 3) (Negacyclic (ZMod 3) 2)),
      ← map_zero (algebraMap (ZMod 3) (Negacyclic (ZMod 3) 2)),
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply] at h
    have h0 : (signPoly 3).eval 1 = (signPoly 3).eval 0 := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
        Negacyclic.coeffs_algebraMap, Fin.val_zero, ↓reduceIte] using
        congrArg (fun p => p.coeffs 0) h
    rw [eval_signPoly_zero hodd3, eval_signPoly_pos (by decide) (by decide)] at h0
    exact absurd h0 (by decide)
  have hsg_enn : ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (5 : ℤ)} ≤ ((1 / 25 : ℝ≥0) : ℝ≥0∞) :=
    (toOuterMeasure_polyOfCoeffLaw_le _ witCoin 1 5
      fun _ => PMF.hasSubgaussianMGF_fairBoolCoin).trans (ENNReal.coe_le_coe.mpr wit_sg_le)
  have hsgn_hdec {B : ℕ} (hB : B ≤ 7) :
      2 * (3 * bfvSignNoise 2 3 101 0 0 0 0 B + (101 % 3) * (3 - 1)) < 101 := by
    have hc : signPolyCoeff 3 0 = 1 := by decide
    simp only [bfvSignNoise, bfvOddSumNoise, bfvScalarMulNoise, hc, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceMul, Nat.reduceAdd, (by decide : (1 : ZMod 3) ≠ 0), ↓reduceIte,
      bfvPowNoise.eq_2, show (1 : ZMod 3).val = 1 from rfl]
    omega
  have heq_hdec {B : ℕ} (hB : B ≤ 6) :
      2 * (2 * bfvEqNoise 2 2 101 0 0 0 0 B 5 + (101 % 2) * (2 - 1)) < 101 := by
    simp only [bfvEqNoise, Nat.reduceSub, bfvPowNoise.eq_2]
    omega
  have heq_lt := succProbability_bfvEqDecodeErrorGame_le (d := 2) (t := 2) (q := 101)
    0 0 0 0 5 5 secretLaw witCoinLaw witCoinLaw rlkErrLaw 0 0
    (fun _ h => by omega) (fun _ => heq_hdec (by omega)) 0 (1 / 25) (1 / 25) 0
    (fun _ h => by omega) (fun _ => hsg_enn) (fun _ => hsg_enn) (fun _ h => by omega)
  have hsgn_lt := succProbability_bfvSignDecodeErrorGame_le (d := 2) (q := 101) hodd3
    0 0 0 0 5 secretLaw witCoinLaw rlkErrLaw 0
    (fun _ h => by omega) (fun _ => hsgn_hdec (by omega)) 0 (1 / 25) 0
    (fun _ h => by omega) (fun _ => hsg_enn) (fun _ h => by omega)
  refine ⟨heq_lt.trans_lt (by norm_num),
    succProbability_bfvEqDecodeErrorGame_shift_eq_one 0 0 0 0 5 5
      secretLaw witCoinLaw witCoinLaw rlkErrLaw 0 0 1 hne2 (fun h => by omega) (heq_hdec (by omega))
      (fun h => by omega) (fun _ h => witCoinLaw_supp h) (fun _ h => witCoinLaw_supp h)
      (fun h => by omega),
    hsgn_lt.trans_lt (by norm_num),
    succProbability_bfvSignDecodeErrorGame_shift_eq_one hodd3 0 0 0 0 5
      secretLaw witCoinLaw rlkErrLaw 0 1 hne3 (fun h => by omega) (hsgn_hdec (by omega))
      (fun h => by omega) (fun _ h => witCoinLaw_supp h) (fun h => by omega)⟩

-- W4: Subsingleton plaintext-ring boundaries (`d = 0` and `t = 1`) universally quantified over
-- arbitrary laws and messages: exact `= 0` failure for all four comparison games.
private example (s0 a0 b0 k0 : PMF (Negacyclic ℤ 0))
    (s1 a1 b1 k1 : PMF (Negacyclic ℤ 2))
    (m0 : Negacyclic (ZMod 5) 0) (m1 : Negacyclic (ZMod 1) 2) :
    (bfvEqDecodeErrorGame 7 0 0 s0 a0 b0 k0 m0 m0).succProbability = 0 ∧
      (bfvSelectDecodeErrorGame 7 0 0 s1 a1 b1 a1 k1 m1 m1 m1).succProbability = 0 ∧
      (bfvSignDecodeErrorGame 7 0 0 s0 a0 k0 m0).succProbability = 0 ∧
      (bfvLtDecodeErrorGame 7 0 0 s1 a1 b1 k1 m1 m1).succProbability = 0 := by
  have heq := succProbability_bfvEqDecodeErrorGame_le (d := 0) (t := 5) (q := 7)
    0 0 0 0 0 0 s0 a0 b0 k0 m0 m0 (fun h => absurd rfl h)
    (fun h => absurd (Or.inl rfl) h) 0 0 0 0 (fun h => absurd rfl h)
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd (Or.inl rfl) h)
    (fun h => absurd rfl h)
  have hsel := succProbability_bfvSelectDecodeErrorGame_le (d := 2) (t := 1) (q := 7)
    0 0 0 0 0 0 0 s1 a1 b1 a1 k1 m1 m1 m1 (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) 0 0 0 0 0 (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
  have hsgn := succProbability_bfvSignDecodeErrorGame_le (d := 0) (q := 7) ⟨2, by decide⟩
    0 0 0 0 0 s0 a0 k0 m0 (fun h => absurd rfl h)
    (fun h => absurd (Or.inl rfl) h) 0 0 0 (fun h => absurd rfl h)
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd rfl h)
  have hlt := succProbability_bfvLtDecodeErrorGame_le (d := 2) (q := 7) ⟨0, by decide⟩
    0 0 0 0 0 0 s1 a1 b1 k1 m1 m1 (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) 0 0 0 0 (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h)
  exact ⟨le_antisymm (by simpa using heq) zero_le, le_antisymm (by simpa using hsel) zero_le,
    le_antisymm (by simpa using hsgn) zero_le, le_antisymm (by simpa using hlt) zero_le⟩

end Cslib.Crypto.RLWE.BFV
