/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.PolyEvalBSGS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Bounds for BGV BSGS Evaluation

Extends `CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGS.lean` with a probabilistic
decoding-error game, a tail-union bound, an independent sub-Gaussian coefficient tail
specialization, and exact `= 1` input-error-shift sharpness for homomorphic baby-step/giant-step
polynomial evaluation `bgvPolyEvalBSGS` (background: [PatersonStockmeyer1973],
[BrakerskiGentryVaikuntanathan2014], [Hoeffding1963], [Vershynin2018]):

1. **Decoding-error game** (`bgvPolyEvalBSGSDecodeErrorGame`): checks whether `BGV.decrypt t` of
   `bgvPolyEvalBSGS b ℓ rlk k r f.coeff ct` disagrees with
   `f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m`. It samples the secret `s ← secretLaw`
   (an arbitrary law on `Negacyclic (ZMod q) d`), a `t`-scaled relinearization key
   `rlk ← kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (t • e)) s (s ^ 2)` only when
   `2 < k ∨ (0 < k ∧ 0 < r)` (the evaluator calls `mulRelin`), a uniform mask `a`, and an input
   error `e_in ← inErrLaw`, and evaluates on `encrypt t s a e_in m`. On subsingleton plaintext
   rings (`d = 0 ∨ t = 1`), the disagreement test is unconditionally `false`.
2. **Tail-union bound and sub-Gaussian specialization**
   (`succProbability_bgvPolyEvalBSGSDecodeErrorGame_le`,
   `succProbability_bgvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian`): bounds failure probability
   by `0` at `d = 0 ∨ t = 1`, and otherwise by
   `(if 1 < k * 2 ^ r then δ_in else 0) + if 2 < k ∨ (0 < k ∧ 0 < r) then ℓ * δ_ksk else 0`. Since
   `bgvPolyEvalBSGSNoise` depends neither on `q` nor on a secret bound, no secret tail is charged
   and `secretLaw` is unconstrained.
3. **Exact `= 1` input-error-shift sharpness**
   (`succProbability_bgvPolyEvalBSGSDecodeErrorGame_shift_eq_one`): shifting `inErrLaw` by any
   `δ_e` with `t • δ_e ≡ centerLiftPoly m' - centerLiftPoly m (mod q)` turns every supported fresh
   encryption of `m` into one of `m'` with the same error, so evaluation decrypts to
   `f(m') ≠ f(m)` on every draw.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGS.lean` (deterministic
  `bgvPolyEvalBSGS` and worst-case `ℓ_∞` bound `bgvPolyEvalBSGSNoise`); the input-ciphertext phase
  bound passed to `bgvPolyEvalBSGSNoise` is the fresh-encryption bound `t / 2 + t * B_in`.
* On `_le` and `_le_of_subgaussian`, `hsupp`, `hdec`, and `hin` / `hsub_in` are guarded on
  `d ≠ 0 → t ≠ 1 →` (with `hdec` additionally guarded on `k ≠ 0 →` and `hin` / `hsub_in` on
  `1 < k * 2 ^ r →`), while `hq_decomp` and `hksk` / `hsub_ksk` are additionally guarded on
  `2 < k ∨ (0 < k ∧ 0 < r) →`.
* `bgvPolyEvalBSGSDecodeErrorGame` itself does not require `[NeZero t]` (matching
  `CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGS.lean`). On `_le` and
  `_le_of_subgaussian`, `t ≠ 0` is guarded as `d ≠ 0 → 1 < k * 2 ^ r → t ≠ 0` because
  `BGV.abs_encrypt_phase_le` is needed only when the input ciphertext is read (at `t = 0`,
  `ZMod 0 = ℤ` is unbounded). `_shift_eq_one` takes `[NeZero t]`.
* Sub-Gaussian theorems carry no positivity assumption on `σ_in, σ_ksk : ℝ≥0`.
* Computational security reductions, modulus switching, RNS variants, and runtime certificates are
  out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvPolyEvalBSGSDecodeErrorGame`: probabilistic decoding-error game for
  `bgvPolyEvalBSGS` skipping relinearization-key sampling when no multiplication occurs.

## Main results

* `Cslib.Crypto.RLWE.BGV.succProbability_bgvPolyEvalBSGSDecodeErrorGame_le`: secret-bound-free
  tail-union bound on `bgvPolyEvalBSGSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian coefficient tail specialization for an arbitrary `secretLaw`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvPolyEvalBSGSDecodeErrorGame_shift_eq_one`: exact `= 1`
  failure under an input-error shift re-encrypting `m` as `m'` with `f(m') ≠ f(m)`.

## References

Background references only.

* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM J. Comput. 2(1), pp. 60--66, 1973.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic decoding-error game for `bgvPolyEvalBSGS`: samples a `t`-scaled relinearization
key only when `2 < k ∨ (0 < k ∧ 0 < r)` (and otherwise passes the zero key `⟨fun _ => ⟨0, 0⟩⟩`),
and evaluates on a fresh encryption of `m` under an arbitrary secret `s ← secretLaw`. On
subsingleton plaintext rings (`d = 0 ∨ t = 1`), the disagreement test is unconditionally `false`. -/
@[expose] noncomputable def bgvPolyEvalBSGSDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ k r : ℕ) (f : Polynomial ℤ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (if 2 < k ∨ (0 < k ∧ 0 < r) then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        inErrLaw.map fun e_in =>
          decide (decrypt t s (bgvPolyEvalBSGS b ℓ rlk k r f.coeff (encrypt t s a e_in m)) ≠
            f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m)

/-! ### 2. Tail-Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Sharpness -/

private theorem toOuterMeasure_bgvPolyEvalBSGS_le {d t q : ℕ} [NeZero q]
    (b ℓ B_ksk B_in k r : ℕ) (ht0 : 1 < k * 2 ^ r → t ≠ 0)
    (f : Polynomial ℤ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m m' : Negacyclic (ZMod t) d) (δ_e : Negacyclic ℤ d)
    (hshift : castPoly (q := q) ((t : ℤ) • δ_e) =
      castPoly (centerLiftPoly m' - centerLiftPoly m))
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : k ≠ 0 → 2 * bgvPolyEvalBSGSNoise d t b ℓ B_ksk (t / 2 + t * B_in) k r f.coeff < q)
    (ev : Set Bool) (δ_in δ_ksk : ℝ≥0)
    (hin : 1 < k * 2 ^ r →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : 2 < k ∨ (0 < k ∧ 0 < r) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hev : decide (f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m' ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m) ∉ ev) :
    (bgvPolyEvalBSGSDecodeErrorGame q b ℓ k r f secretLaw (inErrLaw.map (· + δ_e)) rlkErrLaw
      m).toOuterMeasure ev ≤
      (((if 1 < k * 2 ^ r then δ_in else 0) +
        if 2 < k ∨ (0 < k ∧ 0 < r) then (ℓ : ℝ≥0) * δ_ksk else 0 : ℝ≥0) : ℝ≥0∞) := by
  have hinner (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
      (e_rlk : Fin ℓ → Negacyclic ℤ d)
      (hk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j)
      (hb : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        (inErrLaw.map (· + δ_e)).map fun e_in =>
        decide (decrypt t s (bgvPolyEvalBSGS b ℓ rlk k r f.coeff (encrypt t s a e_in m)) ≠
          f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m)).toOuterMeasure ev ≤
        ((if 1 < k * 2 ^ r then δ_in else 0 : ℝ≥0) : ℝ≥0∞) := by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    refine (ThresholdFHE.toOuterMeasure_guard_bind_le inErrLaw _ (¬ 1 < k * 2 ^ r)
      (fun e => ∀ i, |e.coeffs i| ≤ (B_in : ℤ)) δ_in 0 ev (fun h => hin (not_not.mp h))
      fun e he => ?_).trans_eq (by simp only [add_zero, ite_not])
    have hok := bgvPolyEvalBSGS_decrypt_correct b ℓ B_ksk (t / 2 + t * B_in) k r f hsupp
      hq_decomp s rlk e_rlk hk hb (encrypt t s a (e + δ_e) m) m' (fun h1 => by
        have : NeZero t := ⟨ht0 h1⟩
        have hph : (encrypt t s a (e + δ_e) m).phase s =
            castPoly (centerLiftPoly m' + (t : ℤ) • e) := by
          rw [phase_encrypt, smul_add, map_add, map_add, map_add, hshift, map_sub]
          abel
        exact ⟨_, hph, by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
          fun i => abs_encrypt_phase_le m' (he (not_not.mpr h1)) i⟩) hdec
    simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply, hok, ite_eq_right hev, zero_le]
  unfold bgvPolyEvalBSGSDecodeErrorGame
  refine PMF.toOuterMeasure_bind_le secretLaw _ _ fun s => ?_
  by_cases hmul : 2 < k ∨ (0 < k ∧ 0 < r)
  · simp only [hmul, ↓reduceIte]
    rw [add_comm]
    exact toOuterMeasure_scaledKskLaw_bind_le t rlkErrLaw s (s ^ 2) (hksk hmul) ev _
      fun rlk ⟨e_rlk, hk, hb⟩ => hinner s rlk e_rlk (fun _ => hk) (fun _ => hb)
  · simpa only [hmul, ↓reduceIte, add_zero, PMF.pure_bind] using
      hinner s ⟨fun _ => ⟨0, 0⟩⟩ (fun _ => 0) (fun h => absurd h hmul) (fun h => absurd h hmul)

/-- Secret-bound-free tail-union bound for `bgvPolyEvalBSGSDecodeErrorGame`: returns `0` at
`d = 0 ∨ t = 1`, drops `δ_in` when `¬ (1 < k * 2 ^ r)` (the evaluator never reads `ct`), and drops
`ℓ * δ_ksk` when `¬ (2 < k ∨ (0 < k ∧ 0 < r))` (no `mulRelin`); no tail is charged on
`secretLaw`. `ht0` requires `t ≠ 0` only when `d ≠ 0 ∧ 1 < k * 2 ^ r`. -/
theorem succProbability_bgvPolyEvalBSGSDecodeErrorGame_le {d t q : ℕ} [NeZero q]
    (b ℓ B_ksk B_in k r : ℕ) (ht0 : d ≠ 0 → 1 < k * 2 ^ r → t ≠ 0)
    (f : Polynomial ℤ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hsupp : d ≠ 0 → t ≠ 1 → ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : d ≠ 0 → t ≠ 1 → (2 < k ∨ (0 < k ∧ 0 < r)) → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → t ≠ 1 → k ≠ 0 →
      2 * bgvPolyEvalBSGSNoise d t b ℓ B_ksk (t / 2 + t * B_in) k r f.coeff < q)
    (δ_in δ_ksk : ℝ≥0)
    (hin : d ≠ 0 → t ≠ 1 → 1 < k * 2 ^ r →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : d ≠ 0 → t ≠ 1 → (2 < k ∨ (0 < k ∧ 0 < r)) →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bgvPolyEvalBSGSDecodeErrorGame q b ℓ k r f secretLaw inErrLaw rlkErrLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else (if 1 < k * 2 ^ r then δ_in else 0) +
        if 2 < k ∨ (0 < k ∧ 0 < r) then (ℓ : ℝ≥0) * δ_ksk else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hdeg : d = 0 ∨ t = 1
  · simp only [hdeg, ↓reduceIte, ENNReal.coe_zero, bgvPolyEvalBSGSDecodeErrorGame]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (PMF.toOuterMeasure_map_apply _ _ _).trans_le ?_
    have hfalse : ∀ e_in,
        decide (decrypt t s (bgvPolyEvalBSGS b ℓ rlk k r f.coeff (encrypt t s a e_in m)) ≠
          f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m) ≠ true := fun e_in => by
      have heq : decrypt t s (bgvPolyEvalBSGS b ℓ rlk k r f.coeff (encrypt t s a e_in m)) =
          f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
        rcases hdeg with rfl | rfl
        · exact Negacyclic.ext (funext fun i => i.elim0)
        · exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
      simp [heq]
    have hpre : ((fun e_in => decide (decrypt t s (bgvPolyEvalBSGS b ℓ rlk k r f.coeff
        (encrypt t s a e_in m)) ≠ f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m)) ⁻¹'
        {true}) = ∅ := Set.eq_empty_of_forall_notMem fun e_in he => hfalse e_in he
    rw [hpre, MeasureTheory.measure_empty]
  obtain ⟨hd, ht⟩ := not_or.mp hdeg
  simp only [hdeg, ↓reduceIte]
  simpa only [show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, id_eq] using
    toOuterMeasure_bgvPolyEvalBSGS_le b ℓ B_ksk B_in k r (ht0 hd) f secretLaw inErrLaw rlkErrLaw
      m m 0 (by simp) (hsupp hd ht) (hq_decomp hd ht) (hdec hd ht) {true} δ_in δ_ksk
      (hin hd ht) (hksk hd ht) (by simp)

/-- Independent sub-Gaussian coefficient tail specialization of
`succProbability_bgvPolyEvalBSGSDecodeErrorGame_le` for an arbitrary `secretLaw`, with distinct
finite coordinate carriers and unguarded variance proxies `σ_in, σ_ksk : ℝ≥0`. -/
theorem succProbability_bgvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero q] {Ω_in Ω_ksk : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_in k r : ℕ) (ht0 : d ≠ 0 → 1 < k * 2 ^ r → t ≠ 0)
    (f : Polynomial ℤ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (val_in : Ω_in → ℤ) (μ_in : Fin d → PMF Ω_in) (σ_in : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_in : d ≠ 0 → t ≠ 1 → 1 < k * 2 ^ r →
      ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_ksk : d ≠ 0 → t ≠ 1 → (2 < k ∨ (0 < k ∧ 0 < r)) →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hsupp : d ≠ 0 → t ≠ 1 → ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : d ≠ 0 → t ≠ 1 → (2 < k ∨ (0 < k ∧ 0 < r)) → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → t ≠ 1 → k ≠ 0 →
      2 * bgvPolyEvalBSGSNoise d t b ℓ B_ksk (t / 2 + t * B_in) k r f.coeff < q) :
    (bgvPolyEvalBSGSDecodeErrorGame q b ℓ k r f secretLaw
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
          (ℓ : ℝ≥0) * Real.toNNReal
            ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))
        else 0 :=
  succProbability_bgvPolyEvalBSGSDecodeErrorGame_le b ℓ B_ksk B_in k r ht0 f secretLaw _ _ m
    hsupp hq_decomp hdec _ _
    (fun hd ht h1k => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hd ht h1k))
    (fun hd ht hmul => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk
      (hsub_ksk hd ht hmul))

/-- Exact `= 1` input-error-shift sharpness for `bgvPolyEvalBSGSDecodeErrorGame`: if
`t • δ_e ≡ centerLiftPoly m' - centerLiftPoly m (mod q)` and `f(m') ≠ f(m)` (which rules out
`d = 0 ∨ t = 1`), then shifting `inErrLaw` by `δ_e` makes every supported fresh encryption of `m`
an encryption of `m'` with the unshifted error, so evaluation decrypts to `f(m') ≠ f(m)` and the
game fails with probability `1`, for an arbitrary `secretLaw`. -/
theorem succProbability_bgvPolyEvalBSGSDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero t]
    [NeZero q] (b ℓ B_ksk B_in k r : ℕ) (f : Polynomial ℤ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m m' : Negacyclic (ZMod t) d) (δ_e : Negacyclic ℤ d)
    (hshift : castPoly (q := q) ((t : ℤ) • δ_e) =
      castPoly (centerLiftPoly m' - centerLiftPoly m))
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hne : f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m' ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * bgvPolyEvalBSGSNoise d t b ℓ B_ksk (t / 2 + t * B_in) k r f.coeff < q)
    (hin_supp : ∀ e ∈ inErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_in : ℤ))
    (hksk_supp : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    (bgvPolyEvalBSGSDecodeErrorGame q b ℓ k r f secretLaw (inErrLaw.map (· + δ_e)) rlkErrLaw
      m).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [mul_zero, ite_self, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_bgvPolyEvalBSGS_le b ℓ B_ksk B_in k r (fun _ => NeZero.ne t) f secretLaw
      inErrLaw rlkErrLaw m m' δ_e hshift hsupp hq_decomp (fun _ => hdec) {false} 0 0
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hin_supp)
      (fun hmul => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp hmul))
      (by simp [hne])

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

private noncomputable def witF : Polynomial ℤ :=
  Polynomial.X ^ 7 + Polynomial.C 2 * Polynomial.X + 1

private theorem coeff_witF :
    (fun i => witF.coeff i) = fun i => if i = 0 then 1 else if i = 1 then 2 else
      if i = 7 then 1 else 0 := funext fun i => by
  simp only [witF, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_one]
  split_ifs <;> omega

private theorem witF_supp : ∀ i, 2 * 2 ^ 2 ≤ i → witF.coeff i = 0 := fun i hi => by
  rw [show witF.coeff i = (fun i => witF.coeff i) i from rfl, coeff_witF]
  simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 7 by omega, ↓reduceIte]

-- Non-degenerate degree-7 BSGS game (`k = 2, r = 2`, `d = 2, t = 5, q = 2 ^ 48`, `b = 1, ℓ = 48`,
-- `f = X ^ 7 + 2 X + 1`) with fair `±1` coin input and RLK errors and an arbitrary `secretLaw`:
-- strict `< 1` sub-Gaussian failure bound, and exact `= 1` failure when the input error is shifted
-- by `5⁻¹ • ![1, 0]` modulo `q`, re-encrypting `m = ![1, 2]` as `m' = ![2, 2]`.
private example (secretLaw : PMF (Negacyclic (ZMod (2 ^ 48)) 2)) :
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let δ_e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![225179981368525, 0]
    (bgvPolyEvalBSGSDecodeErrorGame (2 ^ 48) 1 48 2 2 witF secretLaw witCoinLaw witCoinLaw
      m).succProbability < 1 ∧
      (bgvPolyEvalBSGSDecodeErrorGame (2 ^ 48) 1 48 2 2 witF secretLaw
        (witCoinLaw.map (· + δ_e)) witCoinLaw m).succProbability = 1 := by
  intro m δ_e
  have hdec : 2 * bgvPolyEvalBSGSNoise 2 5 1 48 5 (5 / 2 + 5 * 5) 2 2 witF.coeff < 2 ^ 48 := by
    have hval : bgvPolyEvalBSGSNoise 2 5 1 48 5 27 2 2 (fun i => if i = 0 then 1 else
        if i = 1 then 2 else if i = 7 then 1 else 0) = 12547290110647 := by decide
    rw [show (witF.coeff : ℕ → ℤ) = _ from coeff_witF, show 5 / 2 + 5 * 5 = 27 from rfl, hval]
    norm_num
  have hne : witF.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) (Negacyclic.ofCoeffs ![2, 2]) ≠
      witF.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) m := by
    simp only [witF, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one, m]
    decide
  have hlt := succProbability_bgvPolyEvalBSGSDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 48) 1 48 5 5 2 2 (fun _ _ => by decide) witF secretLaw
    witCoin _ 1 witCoin _ 1
    (fun _ _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) m (fun _ _ => witF_supp)
    (fun _ _ _ => by decide) (fun _ _ _ => hdec)
  refine ⟨hlt.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_bgvPolyEvalBSGSDecodeErrorGame_shift_eq_one 1 48 5 5 2 2 witF secretLaw
      witCoinLaw witCoinLaw m _ δ_e (by decide) witF_supp hne (fun _ => by decide) hdec
      (fun _ h => witCoinLaw_supp h) (fun _ _ h => witCoinLaw_supp h)⟩
  have h18 := Real.exp_le_half_pow 18 (x := -18) (by norm_num)
  simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, show 1 < 2 * 2 ^ 2 by decide,
    show 2 < 2 ∨ (0 < 2 ∧ 0 < 2) by decide, ↓reduceIte, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at h18 ⊢
  linarith

-- Multiplication-free linear boundary (`k = 2, r = 0`, `b = ℓ = 0`, `q = 1024`, `f = 2 X + 1`)
-- universally quantified over `secretLaw` and `rlkErrLaw`: `< 1` paying only `δ_in`, and exact
-- `= 1` failure under the shift `205 • ![1, 0]` (`5 * 205 ≡ 1 mod 1024`) re-encrypting `![1, 2]`
-- as `![2, 2]`.
private example (secretLaw : PMF (Negacyclic (ZMod 1024) 2))
    (rlkErrLaw : PMF (Negacyclic ℤ 2)) :
    let f : Polynomial ℤ := Polynomial.C 2 * Polynomial.X + 1
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let δ_e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![205, 0]
    (bgvPolyEvalBSGSDecodeErrorGame 1024 0 0 2 0 f secretLaw witCoinLaw rlkErrLaw
      m).succProbability < 1 ∧
      (bgvPolyEvalBSGSDecodeErrorGame 1024 0 0 2 0 f secretLaw (witCoinLaw.map (· + δ_e))
        rlkErrLaw m).succProbability = 1 := by
  intro f m δ_e
  have hfc : (fun i => f.coeff i) = fun i => if i = 0 then 1 else if i = 1 then 2 else 0 :=
    funext fun i => by
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_one]
      split_ifs <;> omega
  have hsupp : ∀ i, 2 * 2 ^ 0 ≤ i → f.coeff i = 0 := fun i hi => by
    rw [show f.coeff i = (fun i => f.coeff i) i from rfl, hfc]
    simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, ↓reduceIte]
  have hdec : 2 * bgvPolyEvalBSGSNoise 2 5 0 0 0 (5 / 2 + 5 * 5) 2 0 f.coeff < 1024 := by
    have hval : bgvPolyEvalBSGSNoise 2 5 0 0 0 27 2 0 (fun i => if i = 0 then 1 else
        if i = 1 then 2 else 0) = 55 := by decide
    rw [show (f.coeff : ℕ → ℤ) = _ from hfc, show 5 / 2 + 5 * 5 = 27 from rfl, hval]
    norm_num
  have hne : f.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) (Negacyclic.ofCoeffs ![2, 2]) ≠
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) m := by
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_one, m]
    decide
  have hlt := succProbability_bgvPolyEvalBSGSDecodeErrorGame_le
    0 0 0 5 2 0 (fun _ _ => by decide) f secretLaw
    witCoinLaw rlkErrLaw m (fun _ _ => hsupp) (fun _ _ h => by simp at h) (fun _ _ _ => hdec)
    (Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))))) 0
    (fun _ _ _ => toOuterMeasure_polyOfCoeffLaw_le (fun _ : Fin 2 => PMF.uniformOfFintype Bool)
      witCoin 1 5 fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ h => by simp at h)
  refine ⟨hlt.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_bgvPolyEvalBSGSDecodeErrorGame_shift_eq_one 0 0 0 5 2 0 f secretLaw
      witCoinLaw rlkErrLaw m _ δ_e (by decide) hsupp hne (fun h => by simp at h) hdec
      (fun _ h => witCoinLaw_supp h) (fun h => by simp at h)⟩
  have h18 := Real.exp_le_half_pow 18 (x := -18) (by norm_num)
  simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, show 1 < 2 * 2 ^ 0 by decide,
    show ¬ (2 < 2 ∨ (0 < 2 ∧ 0 < 0)) by decide, ↓reduceIte, add_zero]
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at h18 ⊢
  linarith

-- Boundaries universally quantified over all laws (and over `f` on subsingleton plaintext rings):
-- zero width (`k = 0`, `f = 0`, at `q = 4` where no `hdec` is needed), constant width (`k = 1,
-- r = 0`, `f = 2`, including `t = 0`), `d = 0`, and `t = 1` all give exact `= 0` failure.
private example (f : Polynomial ℤ) (s4 : PMF (Negacyclic (ZMod 4) 2))
    (s7 : PMF (Negacyclic (ZMod 7) 2)) (s0 : PMF (Negacyclic (ZMod 7) 0))
    (e2 k2 : PMF (Negacyclic ℤ 2)) (e0 k0 : PMF (Negacyclic ℤ 0)) (m : Negacyclic (ZMod 5) 2)
    (mz : Negacyclic (ZMod 0) 2) (m0 : Negacyclic (ZMod 5) 0) (m1 : Negacyclic (ZMod 1) 2) :
    (bgvPolyEvalBSGSDecodeErrorGame 4 0 0 0 2 0 s4 e2 k2 m).succProbability = 0 ∧
      (bgvPolyEvalBSGSDecodeErrorGame 7 0 0 1 0 (Polynomial.C 2) s7 e2 k2 mz).succProbability =
        0 ∧
      (bgvPolyEvalBSGSDecodeErrorGame 7 0 0 3 2 f s0 e0 k0 m0).succProbability = 0 ∧
      (bgvPolyEvalBSGSDecodeErrorGame 7 0 0 3 2 f s7 e2 k2 m1).succProbability = 0 := by
  have hk0 := succProbability_bgvPolyEvalBSGSDecodeErrorGame_le (q := 4)
    0 0 0 0 0 2 (fun _ h => by simp at h) 0 s4 e2 k2 m
    (fun _ _ i _ => Polynomial.coeff_zero i) (fun _ _ h => by simp at h)
    (fun _ _ h => absurd rfl h) 0 0 (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
  have hk1 := succProbability_bgvPolyEvalBSGSDecodeErrorGame_le (q := 7)
    0 0 0 0 1 0 (fun _ h => by simp at h) (Polynomial.C 2) s7 e2 k2 mz
    (fun _ _ i hi => by simp [show i ≠ 0 by omega])
    (fun _ _ h => by simp at h)
    (fun _ _ _ => by
      have hval : bgvPolyEvalBSGSNoise 2 0 0 0 0 0 1 0 (fun i => if i = 0 then 2 else 0) = 2 := by
        decide
      rw [show ((Polynomial.C (2 : ℤ)).coeff : ℕ → ℤ) = fun i => if i = 0 then 2 else 0 from
        funext fun i => Polynomial.coeff_C, hval]
      norm_num)
    0 0 (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
  have hd0 := succProbability_bgvPolyEvalBSGSDecodeErrorGame_le (q := 7)
    0 0 0 0 3 2 (fun h => absurd rfl h) f s0 e0 k0 m0
    (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h)
  have ht1 := succProbability_bgvPolyEvalBSGSDecodeErrorGame_le (q := 7)
    0 0 0 0 3 2 (fun _ _ => by decide) f s7 e2 k2 m1
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
    (fun _ h => absurd rfl h) 0 0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
  exact ⟨le_antisymm (by simpa using hk0) zero_le, le_antisymm (by simpa using hk1) zero_le,
    le_antisymm (by simpa using hd0) zero_le, le_antisymm (by simpa using ht1) zero_le⟩

end Cslib.Crypto.RLWE.BGV
