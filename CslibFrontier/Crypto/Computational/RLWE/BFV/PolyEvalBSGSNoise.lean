/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.PolyEvalBSGS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.GamePeel
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Bounds for BFV BSGS Evaluation

Extends `CslibFrontier/Crypto/Computational/RLWE/BFV/PolyEvalBSGS.lean` with a probabilistic
decoding-error game, generic tail-union bounds, an independent sub-Gaussian coefficient tail
specialization, and exact `= 1` plaintext-shift sharpness for homomorphic baby-step/giant-step
polynomial evaluation `bfvPolyEvalBSGS` (background: [PatersonStockmeyer1973], [Brakerski2012],
[FanVercauteren2012], [Hoeffding1963], [Vershynin2018]):

1. **Decoding-error game** (`bfvPolyEvalBSGSDecodeErrorGame`): checks whether `BFV.decrypt t` of
   `bfvPolyEvalBSGS t b ℓ rlk k r f.coeff ct` disagrees with
   `f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m`. Sampling follows the exact dependency
   structure of `bfvPolyEvalBSGS`:
   - at `d = 0 ∨ t = 1` (subsingleton plaintext ring), returns `pure false` without sampling;
   - when `2 < k ∨ (0 < k ∧ 0 < r)`, samples secret `s ← secretLaw`, relinearization key
     `rlk ← kskLaw ℓ b (rlkErrLaw.map castPoly) (castPoly s) (castPoly s ^ 2)`, uniform mask `a`,
     and input error `e_in ← inErrLaw`;
   - at `(k = 2, r = 0)` (no `BFV.mul`, reads `ct`), skips relinearization-key sampling and passes
     `⟨fun _ => ⟨0, 0⟩⟩ : KeySwitchKey d q ℓ`;
   - at `k = 0` or `(k = 1, r = 0)` (`ct` and `rlk` unused), skips all sampling and evaluates on
     `trivialCt t 0`.
2. **Tail-union bound and sub-Gaussian specialization**
   (`succProbability_bfvPolyEvalBSGSDecodeErrorGame_le`,
   `succProbability_bfvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian`): bounds failure probability
   by `0` at `d = 0 ∨ t = 1`, and otherwise by
   `(if 1 < k * 2 ^ r then δ_in else 0) + if 2 < k ∨ (0 < k ∧ 0 < r) then δ_s + ℓ * δ_ksk else 0`,
   with independent sub-Gaussian coefficient tail specialization via
   `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
3. **Exact `= 1` plaintext-shift sharpness**
   (`succProbability_bfvPolyEvalBSGSDecodeErrorGame_shift_eq_one`): shifting `inErrLaw` by
   `(delta q t : ℤ) • plainLift δm` for any `δm` with `f(m + δm) ≠ f(m)` (which automatically
   rules out `d = 0 ∨ t = 1` and, together with `hsupp`, forces `1 < k * 2 ^ r`) forces decryption
   to `f(m + δm) ≠ f(m)` on every supported draw, tracking the exact wrap-around penalty
   `B_in + q % t` for all `q` (including non-divisible `q`).

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BFV/PolyEvalBSGS.lean` (deterministic
  `bfvPolyEvalBSGS` and worst-case `ℓ_∞` bound `bfvPolyEvalBSGSNoise`),
  `CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapNoise.lean`, and
  `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtractNoise.lean`.
* All bounds hold for arbitrary `q` with `[NeZero q]` and `t` with `[NeZero t]`, without requiring
  `t ∣ q`; the remainder `q % t` is accounted for explicitly through `bfvPolyEvalBSGSNoise` and
  `phase_encrypt_add_shift`.
* On `_le` and `_le_of_subgaussian`, `hsupp`, `hdec`, and `hin`/`hsub_in` are guarded on
  `¬ (d = 0 ∨ t = 1) →` (with `hdec` additionally guarded on `k ≠ 0 →` and `hin`/`hsub_in`
  additionally guarded on `1 < k * 2 ^ r →`), while `hq_decomp`, `hs`/`hsub_s`, and
  `hksk`/`hsub_ksk` are guarded on both `¬ (d = 0 ∨ t = 1) →` and `2 < k ∨ (0 < k ∧ 0 < r) →`.
* Sub-Gaussian theorems carry no positivity assumption on `σ_s, σ_in, σ_ksk : ℝ≥0`: at `σ = 0`,
  Lean's division-by-zero convention yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a
  valid (trivial) upper bound matching `HasSubgaussianMGF`.
* Computational security reductions, variance/central-limit noise analysis, RNS variants, and
  runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGSDecodeErrorGame`: probabilistic decoding-error game for
  `bfvPolyEvalBSGS` skipping unused key and ciphertext sampling in degenerate regimes.

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_bfvPolyEvalBSGSDecodeErrorGame_le`: sharp tail-union
  bound on `bfvPolyEvalBSGSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian coefficient tail specialization with zero-proxy `σ_s, σ_in, σ_ksk : ℝ≥0`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvPolyEvalBSGSDecodeErrorGame_shift_eq_one`: exact `= 1`
  plaintext-shift failure theorem for any `δm` with `f(m + δm) ≠ f(m)`.

## References

Background references only.

* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*, SIAM Journal on Computing, vol. 2, no. 1, pp. 60--66,
  1973][PatersonStockmeyer1973].
* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical GapSVP*,
  Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 868--886, Springer, 2012][Brakerski2012].
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*, Cryptology ePrint
  Archive, Paper 2012/144, 2012][FanVercauteren2012].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic decoding-error game for `bfvPolyEvalBSGS`: returns `pure false` on subsingleton
plaintext rings (`d = 0 ∨ t = 1`), skips relinearization-key sampling when
`¬ (2 < k ∨ (0 < k ∧ 0 < r))`, and skips all secret, mask, and error sampling when
`¬ (1 < k * 2 ^ r)`. -/
@[expose] noncomputable def bfvPolyEvalBSGSDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ k r : ℕ) (f : Polynomial ℤ)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  let out := f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m
  let emptyRLK : KeySwitchKey d q ℓ := ⟨fun _ => ⟨0, 0⟩⟩
  if d = 0 ∨ t = 1 then pure false
  else if 2 < k ∨ (0 < k ∧ 0 < r) then
    secretLaw.bind fun s =>
      (kskLaw ℓ b (rlkErrLaw.map (castPoly (q := q)))
        (castPoly s) (castPoly s ^ 2)).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          inErrLaw.map fun e_in =>
            let ct := encrypt t (castPoly s) a e_in m
            decide (decrypt t (castPoly s) (bfvPolyEvalBSGS t b ℓ rlk k r f.coeff ct) ≠ out)
  else if 1 < k * 2 ^ r then
    secretLaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        inErrLaw.map fun e_in =>
          let ct := encrypt t (castPoly s) a e_in m
          decide (decrypt t (castPoly s) (bfvPolyEvalBSGS t b ℓ emptyRLK k r f.coeff ct) ≠ out)
  else
    pure (decide (decrypt t (0 : Negacyclic (ZMod q) d)
      (bfvPolyEvalBSGS t b ℓ emptyRLK k r f.coeff (trivialCt t 0)) ≠ out))

/-! ### 2. Tail-Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Sharpness -/

/-- Sharp tail-union bound for `bfvPolyEvalBSGSDecodeErrorGame`: returns `0` at `d = 0 ∨ t = 1`,
drops `δ_in` when `¬ (1 < k * 2 ^ r)`, and drops `δ_s + ℓ * δ_ksk` when
`¬ (2 < k ∨ (0 < k ∧ 0 < r))`. -/
theorem succProbability_bfvPolyEvalBSGSDecodeErrorGame_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B_in k r : ℕ) (f : Polynomial ℤ)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hsupp : ¬ (d = 0 ∨ t = 1) → ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) → k ≠ 0 →
      2 * (t * bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s B_in k r f.coeff +
        (q % t) * (t - 1)) < q)
    (δ_s δ_in δ_ksk : ℝ≥0)
    (hs : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) →
      secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : ¬ (d = 0 ∨ t = 1) → 1 < k * 2 ^ r →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bfvPolyEvalBSGSDecodeErrorGame q b ℓ k r f secretLaw inErrLaw rlkErrLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else (if 1 < k * 2 ^ r then δ_in else 0) +
        if 2 < k ∨ (0 < k ∧ 0 < r) then δ_s + (ℓ : ℝ≥0) * δ_ksk else 0 := by
  by_cases hdeg : d = 0 ∨ t = 1
  · simp [bfvPolyEvalBSGSDecodeErrorGame, hdeg, Game.succProbability]
  simp only [hdeg, ↓reduceIte]
  by_cases h1k : 1 < k * 2 ^ r
  · have hk0 : k ≠ 0 := by
      rintro rfl
      simp at h1k
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    rw [add_comm]
    have hact := toOuterMeasure_rlkCond_bind_le (q := q) (ℓ := ℓ) (b := b)
      (B_s := B_s) (B_ksk := B_ksk) (2 < k ∨ (0 < k ∧ 0 < r))
      secretLaw rlkErrLaw {true} δ_s δ_ksk δ_in (hs hdeg) (fun hr _ => hksk hdeg hr)
      (fun s rlk => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        inErrLaw.map fun e_in => decide (decrypt t (castPoly s)
          (bfvPolyEvalBSGS t b ℓ rlk k r f.coeff (encrypt t (castPoly s) a e_in m)) ≠
          f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m))
      fun s rlk hs' hrlk' =>
        toOuterMeasure_encMap_le inErrLaw {true} (hin hdeg h1k) _ fun a e_in he' => by
          by_cases hmul : 2 < k ∨ (0 < k ∧ 0 < r)
          · obtain ⟨e_rlk, hk, he_bd⟩ := hrlk' hmul
            have hok := bfvPolyEvalBSGS_decrypt_correct b ℓ B_ksk B_s B_in k r f (hsupp hdeg)
              (hq_decomp hdeg) s (fun _ => hs' hmul) rlk e_rlk (fun _ => hk) (fun _ => he_bd)
              (encrypt t (castPoly s) a e_in m) m
              (fun _ => ⟨e_in, phase_encrypt t (castPoly s) a e_in m, he'⟩) (hdec hdeg hk0)
            simp [hok]
          · have hok := bfvPolyEvalBSGS_decrypt_correct b ℓ B_ksk B_s B_in k r f (hsupp hdeg)
              (fun h => absurd h hmul) s (fun h => absurd h hmul) rlk (fun _ => 0)
              (fun h => absurd h hmul) (fun h => absurd h hmul)
              (encrypt t (castPoly s) a e_in m) m
              (fun _ => ⟨e_in, phase_encrypt t (castPoly s) a e_in m, he'⟩) (hdec hdeg hk0)
            simp [hok]
    by_cases hmul : 2 < k ∨ (0 < k ∧ 0 < r)
    · simpa only [bfvPolyEvalBSGSDecodeErrorGame, hdeg, hmul, h1k, ↓reduceIte] using hact
    · simpa only [bfvPolyEvalBSGSDecodeErrorGame, hdeg, hmul, h1k, ↓reduceIte, add_zero] using hact
  · have hmul : ¬ (2 < k ∨ (0 < k ∧ 0 < r)) := by
      rintro (hk2 | ⟨hk0, hr0⟩)
      · exact h1k (by nlinarith [Nat.one_le_pow r 2 two_pos])
      · exact h1k (by nlinarith [Nat.one_lt_pow hr0.ne' Nat.one_lt_two])
    by_cases hk0 : k = 0
    · subst hk0
      have hf0 : f = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun i =>
        hsupp hdeg i (by simp only [zero_mul, Nat.zero_le]))
      have hok : decrypt t (0 : Negacyclic (ZMod q) d) (trivialCt t 0) =
          f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
        rw [hf0, Polynomial.eval₂_zero]
        ext i
        simp [decrypt, phase_trivialCt, ZMod.modulusSwitch]
      simp [bfvPolyEvalBSGSDecodeErrorGame, hdeg, Game.succProbability, hok]
    · have hok := bfvPolyEvalBSGS_decrypt_correct b ℓ B_ksk B_s B_in k r f (hsupp hdeg)
        (fun h => absurd h hmul) (0 : Negacyclic ℤ d) (fun h => absurd h hmul)
        (⟨fun _ => ⟨0, 0⟩⟩ : KeySwitchKey d q ℓ) (fun _ => 0) (fun h => absurd h hmul)
        (fun h => absurd h hmul)
        (trivialCt t 0) m (fun h => absurd h h1k) (hdec hdeg hk0)
      rw [map_zero] at hok
      simp [bfvPolyEvalBSGSDecodeErrorGame, hdeg, hmul, h1k, Game.succProbability, hok]

/-- Independent sub-Gaussian tail specialization of
`succProbability_bfvPolyEvalBSGSDecodeErrorGame_le` with distinct finite coordinate carriers and
unguarded variance proxies `σ_s, σ_in, σ_ksk : ℝ≥0`. -/
theorem succProbability_bfvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero t] [NeZero q] {Ω_s Ω_in Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_s B_in k r : ℕ) (f : Polynomial ℤ)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin d → PMF Ω_in) (σ_in : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : ¬ (d = 0 ∨ t = 1) → 1 < k * 2 ^ r →
      ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_ksk : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hsupp : ¬ (d = 0 ∨ t = 1) → ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : ¬ (d = 0 ∨ t = 1) → (2 < k ∨ (0 < k ∧ 0 < r)) → q ≤ 2 ^ (ℓ * b))
    (hdec : ¬ (d = 0 ∨ t = 1) → k ≠ 0 →
      2 * (t * bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s B_in k r f.coeff +
        (q % t) * (t - 1)) < q) :
    (bfvPolyEvalBSGSDecodeErrorGame q b ℓ k r f
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else
        (if 1 < k * 2 ^ r then
          Real.toNNReal
            ((d : ℝ) * (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
        else 0) +
        if 2 < k ∨ (0 < k ∧ 0 < r) then
          Real.toNNReal
            ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
          (ℓ : ℝ≥0) * Real.toNNReal
            ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))
        else 0 :=
  succProbability_bfvPolyEvalBSGSDecodeErrorGame_le b ℓ B_ksk B_s B_in k r f _ _ _ m
    hsupp hq_decomp hdec _ _ _
    (fun hdeg hmul => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hdeg hmul))
    (fun hdeg h1k => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hdeg h1k))
    (fun hdeg hmul => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk
      (hsub_ksk hdeg hmul))

/-- Exact `= 1` plaintext-shift sharpness for `bfvPolyEvalBSGSDecodeErrorGame`: shifting `inErrLaw`
by `(delta q t : ℤ) • plainLift δm` for any `δm` with `f(m + δm) ≠ f(m)` (which implies
`¬ (d = 0 ∨ t = 1)` and, together with `hsupp`, `1 < k * 2 ^ r`) forces decryption to
`f(m + δm) ≠ f(m)` on every supported draw, with wrap-around noise bounded by `B_in + q % t` for
all `q`. -/
theorem succProbability_bfvPolyEvalBSGSDecodeErrorGame_shift_eq_one
    {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B_in k r : ℕ) (f : Polynomial ℤ)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m δm : Negacyclic (ZMod t) d)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hne : f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) (m + δm) ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s (B_in + q % t) k r f.coeff +
      (q % t) * (t - 1)) < q)
    (hs_supp : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ s ∈ secretLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hin_supp : ∀ e ∈ inErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_in : ℤ))
    (hksk_supp : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := (delta q t : ℤ) • plainLift δm
    (bfvPolyEvalBSGSDecodeErrorGame q b ℓ k r f secretLaw (inErrLaw.map (· + e_shift))
      rlkErrLaw m).succProbability = 1 := by
  intro e_shift
  have hdeg : ¬ (d = 0 ∨ t = 1) := not_deg_of_ne hne
  have h1k : 1 < k * 2 ^ r := by
    by_contra hle
    have hconst : f = Polynomial.C (f.coeff 0) := AddMonoidAlgebra.ext (Finsupp.ext fun i => by
      cases i with
      | zero => simp
      | succ i => rw [Polynomial.coeff_C_succ, hsupp (i + 1) (by omega)])
    exact hne (by rw [hconst, Polynomial.eval₂_C, Polynomial.eval₂_C])
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero := toOuterMeasure_rlkCond_bind_le (q := q) (ℓ := ℓ) (b := b)
    (B_s := B_s) (B_ksk := B_ksk) (2 < k ∨ (0 < k ∧ 0 < r))
    secretLaw rlkErrLaw {false} 0 0 0
    (fun hmul => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs_supp hmul))
    (fun hmul _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp hmul))
    (fun s rlk => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      inErrLaw.map fun e_in => decide (decrypt t (castPoly s)
        (bfvPolyEvalBSGS t b ℓ rlk k r f.coeff (encrypt t (castPoly s) a (e_in + e_shift) m)) ≠
        f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m))
    fun s rlk hs' hrlk' =>
      toOuterMeasure_encMap_le inErrLaw {false}
        (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hin_supp) _ fun a e_in he' => by
        have hph := phase_encrypt_add_shift (castPoly (q := q) s) a e_in he' m δm
        by_cases hmul : 2 < k ∨ (0 < k ∧ 0 < r)
        · obtain ⟨e_rlk, hk, he_bd⟩ := hrlk' hmul
          have hok := bfvPolyEvalBSGS_decrypt_correct b ℓ B_ksk B_s (B_in + q % t) k r f hsupp
            hq_decomp s (fun _ => hs' hmul) rlk e_rlk (fun _ => hk) (fun _ => he_bd)
            (encrypt t (castPoly s) a (e_in + e_shift) m) (m + δm) (fun _ => ⟨_, hph⟩) hdec
          simp [hok, hne]
        · have hok := bfvPolyEvalBSGS_decrypt_correct b ℓ B_ksk B_s (B_in + q % t) k r f hsupp
            (fun h => absurd h hmul) s (fun h => absurd h hmul) rlk (fun _ => 0)
            (fun h => absurd h hmul) (fun h => absurd h hmul)
            (encrypt t (castPoly s) a (e_in + e_shift) m) (m + δm) (fun _ => ⟨_, hph⟩) hdec
          simp [hok, hne]
  by_cases hmul : 2 < k ∨ (0 < k ∧ 0 < r)
  · simpa only [bfvPolyEvalBSGSDecodeErrorGame, hdeg, hmul, h1k, ↓reduceIte,
      PMF.map_comp, Function.comp_def, mul_zero, add_zero, ENNReal.coe_zero] using hzero
  · simpa only [bfvPolyEvalBSGSDecodeErrorGame, hdeg, hmul, h1k, ↓reduceIte,
      PMF.map_comp, Function.comp_def, add_zero, ENNReal.coe_zero] using hzero

/-! ### 3. Non-Degenerate and Boundary Witnesses -/

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)

private theorem witCoinLaw_supp {p : Negacyclic ℤ 2} (hp : p ∈ witCoinLaw.support) (i : Fin 2) :
    |p.coeffs i| ≤ (5 : ℤ) := by
  rw [witCoinLaw, PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h, witCoin]

private theorem wit_mulN_le {B₁ B₂ : ℕ} (h₁ : B₁ ≤ 300000) (h₂ : B₂ ≤ 300000) :
    mulNoise 2 3 (2 ^ 28) 4 7 5 5 B₁ B₂ ≤ 40 * (B₁ + B₂) + 3200 := by
  have hfl : ⌊tensorNoiseBound 2 3 (2 ^ 28) 5 B₁ B₂⌋₊ ≤ 40 * (B₁ + B₂) + 2150 := by
    refine Nat.floor_le_of_le ?_
    have h₁' : (B₁ : ℚ) ≤ 300000 := by exact_mod_cast h₁
    have h₂' : (B₂ : ℚ) ≤ 300000 := by exact_mod_cast h₂
    have hprod : (B₁ : ℚ) * (B₂ : ℚ) ≤ 300000 * 300000 :=
      mul_le_mul h₁' h₂' (Nat.cast_nonneg B₂) (by norm_num)
    simp only [tensorNoiseBound, scaledProdNoiseBound]
    norm_num
    linarith
  dsimp only [mulNoise]
  omega

private def witCoeffs : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => -1
  | 3 => 1
  | 4 => 1
  | 5 => -1
  | 6 => 1
  | 7 => 1
  | _ => 0

private noncomputable def witPoly : Polynomial ℤ :=
  ∑ i ∈ Finset.range 8, Polynomial.monomial i (witCoeffs i)

private theorem coeff_witPoly (i : ℕ) : witPoly.coeff i = witCoeffs i := by
  simp only [witPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [witCoeffs]
  | n + 8 => simp [witCoeffs, show ¬ n + 8 < 8 by omega]

private theorem wit_hdec {B_in : ℕ} (hB : B_in ≤ 6) :
    2 * (3 * bfvPolyEvalBSGSNoise 2 3 (2 ^ 28) 4 7 5 5 B_in 2 2 witPoly.coeff +
      ((2 ^ 28) % 3) * (3 - 1)) < 2 ^ 28 := by
  change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 (2 ^ 28) 4 7 5 5 B_in 2 2 (fun i => witPoly.coeff i) +
    ((2 ^ 28) % 3) * (3 - 1)) < 2 ^ 28
  rw [funext coeff_witPoly]
  have hval : ∀ (mn : ℕ → ℕ → ℕ),
      Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith
        (fun B₁ B₂ => B₁ + B₂ + 1) mn (fun c B => c.natAbs * (B + 1))
        0 0 2 2 witCoeffs B_in =
      let b2 := mn B_in B_in
      let g1 := mn b2 b2
      let c0 := 0 + 1 * (0 + 1) + 1 + 2 * (B_in + 1) + 1
      let c1 := 0 + 1 * (0 + 1) + 1 + 1 * (B_in + 1) + 1
      let l0 := c0 + mn b2 c1 + 1
      let l1 := c1 + mn b2 c1 + 1
      l0 + mn g1 l1 + 1 := fun _ => rfl
  rw [bfvPolyEvalBSGSNoise, show (2 ^ 28) % 3 = 1 by decide, hval]
  have hb2 : mulNoise 2 3 (2 ^ 28) 4 7 5 5 B_in B_in ≤ 3680 :=
    (wit_mulN_le (by omega) (by omega)).trans (by omega)
  have hg1 : mulNoise 2 3 (2 ^ 28) 4 7 5 5 (mulNoise 2 3 (2 ^ 28) 4 7 5 5 B_in B_in)
      (mulNoise 2 3 (2 ^ 28) 4 7 5 5 B_in B_in) ≤ 297600 :=
    (wit_mulN_le (hb2.trans (by omega)) (hb2.trans (by omega))).trans (by omega)
  have hc1 := wit_mulN_le (hb2.trans (by omega)) (B₂ := 2 + (B_in + 1) + 1) (by omega)
  have htop := wit_mulN_le (hg1.trans (by omega))
    (B₂ := 2 + (B_in + 1) + 1 +
      mulNoise 2 3 (2 ^ 28) 4 7 5 5 (mulNoise 2 3 (2 ^ 28) 4 7 5 5 B_in B_in)
        (2 + (B_in + 1) + 1) + 1) (by omega)
  norm_num at hb2 hg1 hc1 htop ⊢
  omega

-- W1: Non-degenerate multi-chunk degree-7 game (`k = 2, r = 2`, `d = 2, t = 3, q = 2 ^ 28`,
-- `q % t = 1`, `b = 4, ℓ = 7`, fair `±1` coin secret, input error, and RLK error): proves strict
-- `< 1` sub-Gaussian failure bound and exact `= 1` failure under plaintext shift `δm = 1`.
private example :
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let e_shift : Negacyclic ℤ 2 := (delta (2 ^ 28) 3 : ℤ) • plainLift (1 : Negacyclic (ZMod 3) 2)
    (bfvPolyEvalBSGSDecodeErrorGame (2 ^ 28) 4 7 2 2 witPoly
      witCoinLaw witCoinLaw witCoinLaw m).succProbability < 1 ∧
      (bfvPolyEvalBSGSDecodeErrorGame (2 ^ 28) 4 7 2 2 witPoly
        witCoinLaw (witCoinLaw.map (· + e_shift)) witCoinLaw m).succProbability = 1 := by
  intro m e_shift
  have hsupp : ∀ i, 2 * 2 ^ 2 ≤ i → witPoly.coeff i = 0 := fun i hi => by
    rw [coeff_witPoly]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
    | _ + 8 => rfl
  have hne : witPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) (m + 1) ≠
      witPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) m := by
    have hdeg (x : Negacyclic (ZMod 3) 2) :
        witPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) x =
        ∑ idx ∈ Finset.range 8, (witCoeffs idx : ZMod 3) • x ^ idx := by
      rw [← Cslib.ForMathlib.Polynomial.BSGS.sum_range_zsmul_eq_eval₂
        (S := ZMod 3) witPoly x hsupp]
      exact Finset.sum_congr rfl fun idx _ => by rw [coeff_witPoly]
    intro heq
    have h0 := congrArg (fun p => p.coeffs 1) heq
    simp only [hdeg, Finset.sum_range_succ, Finset.sum_range_zero, witCoeffs,
      Negacyclic.coeffs_add, Pi.add_apply, zero_add, pow_zero, pow_succ, m] at h0
    exact absurd h0 (by decide)
  have hlt := succProbability_bfvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 3) (q := 2 ^ 28) 4 7 5 5 5 2 2 witPoly
    witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) m (fun _ => hsupp) (fun _ _ => by decide)
    (fun _ _ => wit_hdec (by omega))
  refine ⟨hlt.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_bfvPolyEvalBSGSDecodeErrorGame_shift_eq_one 4 7 5 5 5 2 2 witPoly
      witCoinLaw witCoinLaw witCoinLaw m 1 hsupp hne (fun _ => by decide)
      (wit_hdec (by norm_num)) (fun _ _ h => witCoinLaw_supp h) (fun _ h => witCoinLaw_supp h)
      (fun _ _ h => witCoinLaw_supp h)⟩
  simp only [show ¬ (2 = 0 ∨ 3 = 1) by decide, show 1 < 2 * 2 ^ 2 by decide,
    ↓reduceIte, NNReal.coe_add, NNReal.coe_one]
  have h18 : Real.exp (-(18 : ℝ)) ≤ 1 / 100 :=
    (Real.exp_le_half_pow 18 (by norm_num)).trans (by norm_num)
  have hmax : max ((2 : ℝ) * (2 * Real.exp (-18))) 0 = 2 * (2 * Real.exp (-18)) :=
    max_eq_left (by positivity)
  norm_num [Real.coe_toNNReal'] at h18 ⊢
  linarith

-- W2: Linear baby-step boundary (`k = 2, r = 0, b = 0, ℓ = 0`) universally quantified over
-- arbitrary `secretLaw` and `rlkErrLaw`: proves `< 1` (paying only `δ_in`) and exact `= 1` failure
-- under `δm = 1` for `f = 1 + 2 * X` at `m = ![2, 1]`.
private example (secretLaw rlkErrLaw : PMF (Negacyclic ℤ 2)) :
    let f : Polynomial ℤ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e_shift : Negacyclic ℤ 2 := (delta (2 ^ 28) 3 : ℤ) • plainLift (1 : Negacyclic (ZMod 3) 2)
    (bfvPolyEvalBSGSDecodeErrorGame (2 ^ 28) 0 0 2 0 f
      secretLaw witCoinLaw rlkErrLaw m).succProbability < 1 ∧
      (bfvPolyEvalBSGSDecodeErrorGame (2 ^ 28) 0 0 2 0 f
        secretLaw (witCoinLaw.map (· + e_shift)) rlkErrLaw m).succProbability = 1 := by
  intro f m e_shift
  have hfc : (fun i => f.coeff i) = fun i => match i with | 0 => 1 | 1 => 2 | _ => 0 :=
    funext fun i => match i with
      | 0 => by simp [f]
      | 1 => by simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
      | n + 2 => by simp [f, Polynomial.coeff_one, Polynomial.coeff_X, show n + 2 ≠ 1 by omega]
  have hsupp : ∀ i, 2 * 2 ^ 0 ≤ i → f.coeff i = 0 := fun i hi => by
    change (fun j => f.coeff j) i = 0
    rw [hfc]
    match i with | 0 | 1 => omega | _ + 2 => rfl
  have hdec (B_in : ℕ) (hB : B_in ≤ 6) :
      2 * (3 * bfvPolyEvalBSGSNoise 2 3 (2 ^ 28) 0 0 0 0 B_in 2 0 f.coeff +
        ((2 ^ 28) % 3) * (3 - 1)) < 2 ^ 28 := by
    change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 (2 ^ 28) 0 0 0 0 B_in 2 0 (fun i => f.coeff i) +
      ((2 ^ 28) % 3) * (3 - 1)) < 2 ^ 28
    rw [hfc]
    have hval : bfvPolyEvalBSGSNoise 2 3 (2 ^ 28) 0 0 0 0 B_in 2 0
        (fun i => match i with | 0 => 1 | 1 => 2 | _ => 0) = 1 + 1 + 2 * (B_in + 1) + 1 := rfl
    rw [hval]
    omega
  have hne : f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) (m + 1) ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) m := by
    have hev (x : Negacyclic (ZMod 3) 2) :
        f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) x = 1 + (2 : ZMod 3) • x := by
      simp [f, Algebra.smul_def, map_ofNat]
    intro heq
    rw [hev, hev] at heq
    have h0 := congrArg (fun p => p.coeffs 0) heq
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, m] at h0
    exact absurd h0 (by decide)
  have hlt := succProbability_bfvPolyEvalBSGSDecodeErrorGame_le 0 0 0 0 5 2 0 f
    secretLaw witCoinLaw rlkErrLaw m (fun _ => hsupp) (fun _ h => by simp at h)
    (fun _ _ => hdec 5 (by omega)) 0
    (Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))))) 0
    (fun _ h => by simp at h)
    (fun _ _ => toOuterMeasure_polyOfCoeffLaw_le (fun _ : Fin 2 => PMF.uniformOfFintype Bool)
      witCoin 1 5 fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ h => by simp at h)
  refine ⟨hlt.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_bfvPolyEvalBSGSDecodeErrorGame_shift_eq_one 0 0 0 0 5 2 0 f
      secretLaw witCoinLaw rlkErrLaw m 1 hsupp hne (fun h => by simp at h)
      (hdec (5 + 2 ^ 28 % 3) (by norm_num)) (fun h => by simp at h)
      (fun _ h => witCoinLaw_supp h) (fun h => by simp at h)⟩
  simp only [show ¬ (2 = 0 ∨ 3 = 1) by decide, show 1 < 2 * 2 ^ 0 by decide,
    show ¬ (2 < 2 ∨ (0 < 2 ∧ 0 < 0)) by decide, ↓reduceIte, add_zero, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  have h18 : Real.exp (-(18 : ℝ)) ≤ 1 / 100 :=
    (Real.exp_le_half_pow 18 (by norm_num)).trans (by norm_num)
  norm_num at h18 ⊢
  linarith

-- W3: Zero-width (`k = 0, r = 2`, at `q = 4, t = 3` where `hdec` fails) and constant-width
-- (`k = 1, r = 0`) boundaries universally quantified over arbitrary laws: exact `= 0` failure.
private example (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ 2)) :
    (bfvPolyEvalBSGSDecodeErrorGame (t := 3) 4 0 0 0 2 0
      secretLaw inErrLaw rlkErrLaw (Negacyclic.ofCoeffs ![1, 2])).succProbability = 0 ∧
      (bfvPolyEvalBSGSDecodeErrorGame (t := 3) 100 0 0 1 0 (Polynomial.C 2)
        secretLaw inErrLaw rlkErrLaw (Negacyclic.ofCoeffs ![1, 2])).succProbability = 0 := by
  have h0 := succProbability_bfvPolyEvalBSGSDecodeErrorGame_le (d := 2) (t := 3) (q := 4)
    0 0 0 0 0 0 2 0 secretLaw inErrLaw rlkErrLaw (Negacyclic.ofCoeffs ![1, 2])
    (fun _ _ _ => rfl) (fun _ h => by simp at h)
    (fun _ h => absurd rfl h) 0 0 0
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
  have h1 := succProbability_bfvPolyEvalBSGSDecodeErrorGame_le (d := 2) (t := 3) (q := 100)
    0 0 0 0 0 1 0 (Polynomial.C 2) secretLaw inErrLaw rlkErrLaw (Negacyclic.ofCoeffs ![1, 2])
    (fun _ i hi => by simp [show i ≠ 0 by omega]) (fun _ h => by simp at h)
    (fun _ _ => by
      have hc : (fun i => (Polynomial.C (2 : ℤ)).coeff i) = fun i => if i = 0 then 2 else 0 :=
        funext fun i => by rw [Polynomial.coeff_C]
      change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 100 0 0 0 0 0 1 0
        (fun i => (Polynomial.C (2 : ℤ)).coeff i) + (100 % 3) * (3 - 1)) < 100
      rw [hc]
      decide)
    0 0 0 (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
  exact ⟨le_antisymm (by simpa using h0) zero_le, le_antisymm (by simpa using h1) zero_le⟩

-- W4: Subsingleton plaintext-ring boundaries (`d = 0` and `t = 1`) universally quantified over
-- arbitrary `f` (no support assumption), `secretLaw`, `inErrLaw`, and `rlkErrLaw`: exact `= 0`.
private example (f : Polynomial ℤ) (s0 e0 k0 : PMF (Negacyclic ℤ 0))
    (s1 e1 k1 : PMF (Negacyclic ℤ 2)) (m0 : Negacyclic (ZMod 3) 0) (m1 : Negacyclic (ZMod 1) 2) :
    (bfvPolyEvalBSGSDecodeErrorGame 7 0 0 3 2 f s0 e0 k0 m0).succProbability = 0 ∧
      (bfvPolyEvalBSGSDecodeErrorGame 7 0 0 3 2 f s1 e1 k1 m1).succProbability = 0 := by
  have hd0 := succProbability_bfvPolyEvalBSGSDecodeErrorGame_le (d := 0) (t := 3) (q := 7)
    0 0 0 0 0 3 2 f s0 e0 k0 m0
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd (Or.inl rfl) h)
    (fun h => absurd (Or.inl rfl) h) 0 0 0
    (fun h => absurd (Or.inl rfl) h) (fun h => absurd (Or.inl rfl) h)
    (fun h => absurd (Or.inl rfl) h)
  have ht1 := succProbability_bfvPolyEvalBSGSDecodeErrorGame_le (d := 2) (t := 1) (q := 7)
    0 0 0 0 0 3 2 f s1 e1 k1 m1
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h) 0 0 0
    (fun h => absurd (Or.inr rfl) h) (fun h => absurd (Or.inr rfl) h)
    (fun h => absurd (Or.inr rfl) h)
  exact ⟨le_antisymm (by simpa using hd0) zero_le, le_antisymm (by simpa using ht1) zero_le⟩

end Cslib.Crypto.RLWE.BFV
