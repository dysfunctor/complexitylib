/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.InverseApprox
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for CKKS Product-Form Inverse and Division

Probabilistic approximate decoding-error games, tail union bounds, independent sub-Gaussian
specializations, and exact `= 1` polynomial input-noise-shift sharpness for depth-`r` leveled
homomorphic CKKS reciprocal (`ckksInv`) and division (`ckksDiv`) on top of
`CslibFrontier.Crypto.Computational.RLWE.CKKS.InverseApprox` (background: [CheonKimKimSong2017],
[Hoeffding1963], [Vershynin2018]):

1. **Decoding-error games** (`ckksInvErrorGame`, `ckksDivErrorGame`): reuse
   `CKKS.ckksWindowRelinKeyLaw` directly on the exact active relinearization-key window without
   wasting tail mass on unused levels. At `r = 0`, `ckksInvErrorGame` samples no secret, key, mask,
   or input error; at `r = s + 1`, it samples `Fin (s + 1)` active levels `[ℓ + 1, ℓ + r]`.
   `ckksDivErrorGame` samples `Fin (r + 1)` active levels `[ℓ + 1, ℓ + 1 + r]` plus `(a_a, e_a)`
   at level `ℓ + 1`, and samples `(a_b, e_b)` at level `ℓ + 1 + r` only when `r ≠ 0`.
2. **Union bounds and sub-Gaussian specializations** (`succProbability_ckksInvErrorGame_le`,
   `succProbability_ckksInvErrorGame_le_of_subgaussian`, `succProbability_ckksDivErrorGame_le`,
   `succProbability_ckksDivErrorGame_le_of_subgaussian`): compose
   `toOuterMeasure_relinWindow_bind_le` with `decrypt_ckksInv_error_le` and
   `decrypt_ckksDiv_error_le`, then specialize all error sources to independent coordinate-product
   sub-Gaussian laws via `toOuterMeasure_polyOfCoeffLaw_mul_le` and
   `toOuterMeasure_embed_poly_le`.
3. **Exact `= 1` polynomial noise-shift sharpness**
   (`succProbability_ckksInvErrorGame_shift_eq_one`,
   `succProbability_ckksDivErrorGame_shift_eq_one`): shift the input error law by an arbitrary
   polynomial `shift : Negacyclic ℤ (2 ^ m)` via `ThresholdFHE.toOuterMeasure_shift_le_zero` and
   `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp`, forcing failure probability `1` whenever some
   slot `r₀` (entailing `1 ≤ m`) exceeds the combined decoding and approximation envelope.

## Scope

* All bounds feed deterministic entrywise `ℓ_∞` tail events into the worst-case canonical-embedding
  envelopes `decrypt_ckksInv_error_le` and `decrypt_ckksDiv_error_le`.
* On `succProbability_ckksInvErrorGame_le` and `succProbability_ckksInvErrorGame_le_of_subgaussian`,
  the domain-radius `hM_y` and all secret/input/RLK tail premises are guarded by `r ≠ 0 →` (and the
  bound is `0` at `r = 0`). On `succProbability_ckksDivErrorGame_le` and
  `succProbability_ckksDivErrorGame_le_of_subgaussian`, the denominator `hM_y` and `b`-error tail
  premises are guarded by `r ≠ 0 →` (dropping `δ_b` at `r = 0`), while `hrlk` and numerator
  premises remain active for the outer `mulRescale`. Nonzero target slots (`hz`, `hb`) remain
  unguarded because `(z j)⁻¹` and `a j / b j` appear in the game statement even at `r = 0`.
* `succProbability_ckksInvErrorGame_shift_eq_one` requires `hr : r ≠ 0` because `ckksInv` ignores
  `ct_x` at `r = 0`; `succProbability_ckksDivErrorGame_shift_eq_one` shifts `aErrLaw` and holds for
  all `r : ℕ`, including `r = 0`.
* Sub-Gaussian theorems impose no positivity assumption on variance proxies `σ_* : ℝ≥0`. At
  `σ = 0`, Lean's division yields the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* Variance-based noise propagation, computational hardness assumptions, circular security, and
  runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksInvErrorGame`: probabilistic approximate decoding-error game for
  depth-`r` leveled CKKS reciprocal (`ckksInv`).
* `Cslib.Crypto.RLWE.CKKS.ckksDivErrorGame`: probabilistic approximate decoding-error game for
  leveled CKKS division (`ckksDiv`).

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksInvErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksInvErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksInvErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for `ckksInvErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksDivErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksDivErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksDivErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for `ckksDivErrorGame`.

## References

Background references only.

* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology -- ASIACRYPT 2017, Lecture Notes in Computer
  Science, vol. 10624, pp. 409--437, Springer, 2017][CheonKimKimSong2017].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Games -/

open Classical in
/-- Probabilistic approximate decoding-error game for depth-`r` leveled CKKS reciprocal
`ckksInv`. Samples nothing at `r = 0`; at `r = s + 1`, samples `s_key`, the `s + 1` active
relinearization keys at levels `ℓ + 1, ..., ℓ + r` via `ckksWindowRelinKeyLaw`, a uniform mask `a`,
and an integer input error `e_in`, and returns `true` iff some slot exceeds `ε_out` from
`(z j)⁻¹`. -/
@[expose] noncomputable def ckksInvErrorGame {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (r ℓ : ℕ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin r → PMF (Negacyclic ℤ (2 ^ m)))
    (z : Fin (2 ^ m / 2) → ℂ) (ε_out : ℝ) : Game :=
  match r with
  | 0 =>
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) 0
          (ckksInv P (fun _ => kskEncrypt P.b 0 0 0 0) 0 ℓ 0) j - (z j)⁻¹‖))
  | s + 1 =>
      let _ : NeZero (P.q (ℓ + (s + 1))) := ⟨(P.q_pos _).ne'⟩
      do
        let s_key ← secretLaw
        let rlk ← ckksWindowRelinKeyLaw P ℓ s s_key rlkErrLaw
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + (s + 1)))) (2 ^ m))
        let e_in ← inErrLaw
        let ct_x := encrypt (castPoly (q := P.q (ℓ + (s + 1))) s_key) a
          (encode hm (P.Δ (ℓ + (s + 1))) z) e_in
        let ct_out := ckksInv P rlk (s + 1) ℓ ct_x
        pure (decide (∃ j : Fin (2 ^ m / 2),
          ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
            (castPoly (q := P.q ℓ) s_key) ct_out j - (z j)⁻¹‖))

open Classical in
/-- Probabilistic approximate decoding-error game for leveled CKKS division `ckksDiv`. Samples
`s_key`, the `r + 1` active relinearization keys at levels `ℓ + 1, ..., ℓ + 1 + r` via
`ckksWindowRelinKeyLaw`, and numerator mask/error `(a_a, e_a)` at level `ℓ + 1`; samples denominator
mask/error `(a_b, e_b)` at level `ℓ + 1 + r` only when `r ≠ 0`, and returns `true` iff some slot
exceeds `ε_out` from `a j / b j`. -/
@[expose] noncomputable def ckksDivErrorGame {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (r ℓ : ℕ) (secretLaw aErrLaw bErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (a b : Fin (2 ^ m / 2) → ℂ) (ε_out : ℝ) : Game :=
  let _ : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos _).ne'⟩
  do
    let s_key ← secretLaw
    let rlk ← ckksWindowRelinKeyLaw P ℓ r s_key rlkErrLaw
    let a_a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
    let e_a ← aErrLaw
    let ct_a := encrypt (castPoly (q := P.q (ℓ + 1)) s_key) a_a
      (encode hm (P.Δ (ℓ + 1)) a) e_a
    let ct_out ← match r with
      | 0 => pure (ckksDiv P rlk 0 ℓ ct_a 0)
      | s + 1 =>
          let _ : NeZero (P.q (ℓ + 1 + (s + 1))) := ⟨(P.q_pos _).ne'⟩
          do
            let a_b ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 1 + (s + 1)))) (2 ^ m))
            let e_b ← bErrLaw
            let ct_b := encrypt (castPoly (q := P.q (ℓ + 1 + (s + 1))) s_key) a_b
              (encode hm (P.Δ (ℓ + 1 + (s + 1))) b) e_b
            pure (ckksDiv P rlk (s + 1) ℓ ct_a ct_b)
    pure (decide (∃ j : Fin (2 ^ m / 2),
      ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out j - a j / b j‖))

/-! ### 2. `ckksInvErrorGame`: Union Bound, Sub-Gaussian Tail, and Shift Sharpness -/

/-- Tail union bound on `ckksInvErrorGame`. At `r = 0`, all domain-radius and tail premises are
dropped and the failure probability is `0`. -/
theorem succProbability_ckksInvErrorGame_le {m r ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin r → PMF (Negacyclic ℤ (2 ^ m)))
    (z : Fin (2 ^ m / 2) → ℂ) {M_y E_in ε_out : ℝ}
    (hz : ∀ j, z j ≠ 0)
    (hM_y : r ≠ 0 → ∀ j, ‖1 - z j‖ ≤ M_y)
    (hnowrap : P.Δ ℓ * (∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) +
      ckksInvErr P M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j, ckksInvErr P M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
      ‖1 - z j‖ ^ (2 ^ r) / ‖z j‖ ≤ ε_out)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin r → ℝ≥0)
    (hs : r ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : r ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : r ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k) :
    (ckksInvErrorGame hm P r ℓ secretLaw inErrLaw rlkErrLaw z ε_out).succProbability ≤
      if r = 0 then 0
      else δ_s + δ_in + ∑ k : Fin r, (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  cases r with
  | zero =>
    simp only [ckksInvErrorGame, ↓reduceIte, pmf_norm, PMF.toOuterMeasure_pure_apply,
      Set.mem_singleton_iff, decide_eq_true_eq]
    have hno : ¬ ∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) 0
          (ckksInv P (fun _ => kskEncrypt P.b 0 0 0 0) 0 ℓ 0) j - (z j)⁻¹‖ := by
      rintro ⟨j, hj⟩
      have hdec := decrypt_ckksInv_error_le P (s := 0)
        (rlk := fun _ => kskEncrypt P.b 0 0 0 0) (fun h => absurd rfl h) 0 0 z
        (M_y := M_y) (E_in := ((2 ^ m : ℕ) : ℝ) / 2 + E_in)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) hnowrap j (hz j)
      rw [map_zero] at hdec
      linarith [hbudget j]
    simp only [hno, ↓reduceIte, ENNReal.coe_zero, le_refl]
  | succ s =>
    have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
    rw [ite_eq_right hr]
    unfold ckksInvErrorGame
    refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {true} _ δ_s δ_in δ_rlk
      (hs hr) (hrlk hr) fun s_key rlk hkeys => ?_).trans_eq (by
        push_cast
        ac_rfl)
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ {true} 0 fun e_in _ he_ok => ?_).trans
        (by simpa only [add_zero] using hin hr)
    have hE := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + (s + 1))).ne' z e_in 0
      (not_not.mp he_ok)
    simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hE
    have hno : ¬ ∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksInv P rlk (s + 1) ℓ (encrypt (castPoly (q := P.q (ℓ + (s + 1))) s_key) a
            (encode hm (P.Δ (ℓ + (s + 1))) z) e_in)) j - (z j)⁻¹‖ := by
      rintro ⟨j, hj⟩
      have hdec := decrypt_ckksInv_error_le P (fun _ => hkeys)
        (encrypt (castPoly (q := P.q (ℓ + (s + 1))) s_key) a
          (encode hm (P.Δ (ℓ + (s + 1))) z) e_in) _ z
        hM_y (fun _ => phase_encrypt _ _ _ _) (fun _ => hE) hnowrap j (hz j)
      linarith [hbudget j]
    simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      hno, ↓reduceIte, le_rfl]

/-- Independent sub-Gaussian specialization of `succProbability_ckksInvErrorGame_le` across
secret, input error, and active relinearization keys (all guarded by `r ≠ 0 →`). -/
theorem succProbability_ckksInvErrorGame_le_of_subgaussian {m r ℓ B_in : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin r → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (z : Fin (2 ^ m / 2) → ℂ) {M_y ε_out : ℝ}
    (hz : ∀ j, z j ≠ 0)
    (hM_y : r ≠ 0 → ∀ j, ‖1 - z j‖ ≤ M_y)
    (hnowrap : P.Δ ℓ * (∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) +
      ckksInvErr P M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) <
        (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j, ckksInvErr P M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 +
        ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ + ‖1 - z j‖ ^ (2 ^ r) / ‖z j‖ ≤ ε_out)
    (hsub_s : r ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : r ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : r ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure) :
    (ckksInvErrorGame hm P r ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      z ε_out).succProbability ≤
      if r = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin r, P.ksLen (ℓ + 1 + k.val)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksInvErrorGame_le hm P _ _ _ z hz hM_y hnowrap hbudget _ _ _
    (fun hr => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s hr))
    (fun hr => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hr))
    (fun hr k =>
      toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
        (hsub_rlk hr k))).trans_eq ?_
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksInvErrorGame` (`r ≠ 0`): shifting
`inErrLaw` by `shift : Negacyclic ℤ (2 ^ m)` moves slot `j` from `z j` to
`z j + (P.Δ (ℓ + r))⁻¹ * embedInt shift j`, forcing failure probability `1` whenever some slot
`r₀` (entailing `1 ≤ m`) exceeds the combined decoding and approximation envelope. -/
theorem succProbability_ckksInvErrorGame_shift_eq_one {m r ℓ : ℕ} (hr : r ≠ 0)
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin r → PMF (Negacyclic ℤ (2 ^ m)))
    (z : Fin (2 ^ m / 2) → ℂ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {M_y E_in ε_out : ℝ}
    (hz' : z r₀ + (P.Δ (ℓ + r) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift r₀ ≠ 0)
    (hM_y : ∀ j, ‖1 - (z j +
      (P.Δ (ℓ + r) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤ M_y)
    (hnowrap : P.Δ ℓ * (∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) +
      ckksInvErr P M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev : ε_out + ckksInvErr P M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        ‖1 - (z r₀ + (P.Δ (ℓ + r) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift r₀)‖ ^
          (2 ^ r) /
        ‖z r₀ + (P.Δ (ℓ + r) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift r₀‖ <
      ‖(z r₀ + (P.Δ (ℓ + r) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift r₀)⁻¹ -
        (z r₀)⁻¹‖)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksInvErrorGame
      (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
      P r ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw z ε_out).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksInvErrorGame
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
    fun s_key rlk hkeys => ?_).trans_eq (by simp)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + (s + 1))).ne' inErrLaw shift z hin _
      fun e_in hE => ?_
  let ct_x := encrypt (castPoly (q := P.q (ℓ + (s + 1))) s_key) a
    (encode hm (P.Δ (ℓ + (s + 1))) z) e_in
  have hdec := decrypt_ckksInv_error_le P (fun _ => hkeys) ct_x _
    (fun j => z j + (P.Δ (ℓ + (s + 1)) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)
    (fun _ => hM_y) (fun _ => phase_encrypt _ _ _ _) (fun _ => hE) hnowrap r₀ hz'
  have hex : ∃ j : Fin (2 ^ m / 2), ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (castPoly (q := P.q ℓ) s_key) (ckksInv P rlk (s + 1) ℓ ct_x) j - (z j)⁻¹‖ :=
    ⟨r₀, norm_sub_triangle_of_lt hdec (by
      dsimp only [Nat.succ_eq_add_one] at hdev
      rwa [add_assoc] at hdev)⟩
  simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
    decide_eq_false_iff_not]
  exact (ite_eq_right (not_not.mpr hex)).le

/-! ### 3. `ckksDivErrorGame`: Union Bound, Sub-Gaussian Tail, and Shift Sharpness -/

/-- Tail union bound on `ckksDivErrorGame`. At `r = 0`, the denominator radius `hM_y` and
denominator error-tail premise `hb_tail` are dropped and `δ_b` disappears from the bound. -/
theorem succProbability_ckksDivErrorGame_le {m r ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (secretLaw aErrLaw bErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (a b : Fin (2 ^ m / 2) → ℂ) {M_a M_y E_a E_b ε_out : ℝ}
    (hb : ∀ j, b j ≠ 0)
    (hM_a : ∀ j, ‖a j‖ ≤ M_a)
    (hM_y : r ≠ 0 → ∀ j, ‖1 - b j‖ ≤ M_y)
    (hnowrap : P.Δ ℓ * (M_a * ∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) +
      ckksDivErr P M_a M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_a) (((2 ^ m : ℕ) : ℝ) / 2 + E_b) <
        (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j, ckksDivErr P M_a M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_a)
        (((2 ^ m : ℕ) : ℝ) / 2 + E_b) / P.Δ ℓ + ‖a j‖ * (‖1 - b j‖ ^ (2 ^ r) / ‖b j‖) ≤ ε_out)
    (δ_s δ_a δ_b : ℝ≥0) (δ_rlk : Fin (r + 1) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (ha_tail : aErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_a} ≤ δ_a)
    (hb_tail : r ≠ 0 → bErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_b} ≤ δ_b)
    (hrlk : ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k) :
    (ckksDivErrorGame hm P r ℓ secretLaw aErrLaw bErrLaw rlkErrLaw a b ε_out).succProbability ≤
      δ_s + δ_a + (if r = 0 then 0 else δ_b) +
        ∑ k : Fin (r + 1), (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold ckksDivErrorGame
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {true} _
    δ_s (δ_a + if r = 0 then 0 else δ_b) δ_rlk hs hrlk fun s_key rlk hkeys => ?_).trans_eq (by
      push_cast
      ac_rfl)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_a => ?_
  refine (PMF.toOuterMeasure_bind_le_add aErrLaw _ _ {true} (if r = 0 then 0 else δ_b)
    fun e_a _ he_a => ?_).trans ((add_le_add ha_tail le_rfl).trans_eq (by
      split_ifs <;> simp))
  have hEa := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 1)).ne' a e_a 0 (not_not.mp he_a)
  simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hEa
  cases r with
  | zero =>
    simp only [↓reduceIte, pmf_norm, PMF.toOuterMeasure_pure_apply,
      Set.mem_singleton_iff, decide_eq_true_eq]
    have hno : ¬ ∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksDiv P rlk 0 ℓ (encrypt (castPoly (q := P.q (ℓ + 1)) s_key) a_a
            (encode hm (P.Δ (ℓ + 1)) a) e_a) 0) j - a j / b j‖ := by
      rintro ⟨j, hj⟩
      have hdec := decrypt_ckksDiv_error_le P hkeys
        (encrypt (castPoly (q := P.q (ℓ + 1)) s_key) a_a (encode hm (P.Δ (ℓ + 1)) a) e_a) 0 _ 0
        a b hM_a (fun h => absurd rfl h) (phase_encrypt _ _ _ _) (fun h => absurd rfl h)
        hEa (fun h => absurd rfl h) hnowrap j (hb j)
      linarith [hbudget j]
    simp only [hno, ↓reduceIte, le_refl]
  | succ s =>
    have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
    rw [ite_eq_right hr]
    simp only [pmf_norm]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_b =>
      (PMF.toOuterMeasure_bind_le_add bErrLaw _ _ {true} 0 fun e_b _ he_b => ?_).trans
        (by simpa only [add_zero] using hb_tail hr)
    have hEb := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 1 + (s + 1))).ne' b e_b 0
      (not_not.mp he_b)
    simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hEb
    have hno : ¬ ∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksDiv P rlk (s + 1) ℓ
            (encrypt (castPoly (q := P.q (ℓ + 1)) s_key) a_a (encode hm (P.Δ (ℓ + 1)) a) e_a)
            (encrypt (castPoly (q := P.q (ℓ + 1 + (s + 1))) s_key) a_b
              (encode hm (P.Δ (ℓ + 1 + (s + 1))) b) e_b)) j - a j / b j‖ := by
      rintro ⟨j, hj⟩
      have hdec := decrypt_ckksDiv_error_le P hkeys
        (encrypt (castPoly (q := P.q (ℓ + 1)) s_key) a_a (encode hm (P.Δ (ℓ + 1)) a) e_a)
        (encrypt (castPoly (q := P.q (ℓ + 1 + (s + 1))) s_key) a_b
          (encode hm (P.Δ (ℓ + 1 + (s + 1))) b) e_b) _ _ a b hM_a hM_y
        (phase_encrypt _ _ _ _) (fun _ => phase_encrypt _ _ _ _) hEa (fun _ => hEb)
        hnowrap j (hb j)
      linarith [hbudget j]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      hno, ↓reduceIte, le_rfl]

/-- Independent sub-Gaussian specialization of `succProbability_ckksDivErrorGame_le` across
secret, numerator error, denominator error (guarded by `r ≠ 0 →`), and active relinearization
keys. -/
theorem succProbability_ckksDivErrorGame_le_of_subgaussian {m r ℓ B_a B_b : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) {Ω_s Ω_a Ω_b Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_a : Ω_a → ℤ) (μ_a : Fin (2 ^ m) → PMF Ω_a) (σ_a : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : Fin (2 ^ m) → PMF Ω_b) (σ_b : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (r + 1) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (a b : Fin (2 ^ m / 2) → ℂ) {M_a M_y ε_out : ℝ}
    (hb : ∀ j, b j ≠ 0)
    (hM_a : ∀ j, ‖a j‖ ≤ M_a)
    (hM_y : r ≠ 0 → ∀ j, ‖1 - b j‖ ≤ M_y)
    (hnowrap : P.Δ ℓ * (M_a * ∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) +
      ckksDivErr P M_a M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_a : ℝ))
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_b : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j, ckksDivErr P M_a M_y r ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_a : ℝ))
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_b : ℝ)) / P.Δ ℓ +
        ‖a j‖ * (‖1 - b j‖ ^ (2 ^ r) / ‖b j‖) ≤ ε_out)
    (hsub_s : ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_a : ∀ i, HasSubgaussianMGF (fun y => (val_a y : ℝ)) (σ_a ^ 2) (μ_a i).toMeasure)
    (hsub_b : r ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_b y : ℝ)) (σ_b ^ 2) (μ_b i).toMeasure)
    (hsub_rlk : ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure) :
    (ckksDivErrorGame hm P r ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun i => val_a (ω i))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun i => val_b (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      a b ε_out).succProbability ≤
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
      (2 ^ m : ℕ) *
        Real.toNNReal (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2))) +
      (if r = 0 then 0
        else (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
      ((∑ k : Fin (r + 1), P.ksLen (ℓ + 1 + k.val)) * 2 ^ m : ℕ) *
        Real.toNNReal (2 *
          Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksDivErrorGame_le hm P _ _ _ _ a b hb hM_a hM_y hnowrap hbudget
    _ _ _ _
    (toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound hsub_s)
    (toOuterMeasure_embed_poly_le μ_a val_a σ_a hsub_a)
    (fun hr => toOuterMeasure_embed_poly_le μ_b val_b σ_b (hsub_b hr))
    (fun k =>
      toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
        (hsub_rlk k))).trans_eq ?_
  simp only [← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksDivErrorGame` (valid for all `r : ℕ`,
including `r = 0`): shifting `aErrLaw` by `shift : Negacyclic ℤ (2 ^ m)` moves numerator slot `j`
from `a j` to `a j + (P.Δ (ℓ + 1))⁻¹ * embedInt shift j`, forcing failure probability `1`
whenever some slot `r₀` (entailing `1 ≤ m`) exceeds the combined decoding and approximation
envelope. -/
theorem succProbability_ckksDivErrorGame_shift_eq_one {m r ℓ : ℕ}
    (P : LeveledParams m) (secretLaw aErrLaw bErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (a b : Fin (2 ^ m / 2) → ℂ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {M_a M_y E_a E_b ε_out : ℝ}
    (hb : b r₀ ≠ 0)
    (hM_a : ∀ j, ‖a j +
      (P.Δ (ℓ + 1) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j‖ ≤ M_a)
    (hM_y : r ≠ 0 → ∀ j, ‖1 - b j‖ ≤ M_y)
    (hnowrap : P.Δ ℓ * (M_a * ∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) +
      ckksDivErr P M_a M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_a) (((2 ^ m : ℕ) : ℝ) / 2 + E_b) <
        (P.q ℓ : ℝ) / 2)
    (hdev : ε_out + ckksDivErr P M_a M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_a)
          (((2 ^ m : ℕ) : ℝ) / 2 + E_b) / P.Δ ℓ +
        ‖a r₀ + (P.Δ (ℓ + 1) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift r₀‖ *
          (‖1 - b r₀‖ ^ (2 ^ r) / ‖b r₀‖) <
      ‖(a r₀ + (P.Δ (ℓ + 1) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift r₀) / b r₀ -
        a r₀ / b r₀‖)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (ha_supp : ∀ e ∈ aErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_a)
    (hb_supp : r ≠ 0 → ∀ e ∈ bErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_b)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksDivErrorGame
      (Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0)
      P r ℓ secretLaw (aErrLaw.map (· + shift)) bErrLaw rlkErrLaw a b ε_out).succProbability =
      1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksDivErrorGame
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
    fun s_key rlk hkeys => ?_).trans_eq (by simp)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_a =>
    toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + 1)).ne' aErrLaw shift a ha_supp _
      fun e_a hEa => ?_
  let ct_a := encrypt (castPoly (q := P.q (ℓ + 1)) s_key) a_a (encode hm (P.Δ (ℓ + 1)) a) e_a
  set a' := fun j => a j + (P.Δ (ℓ + 1) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j
  have hex_le (ct_out : Ciphertext (2 ^ m) (P.q ℓ))
      (hdec : ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key) ct_out r₀ -
        a' r₀ / b r₀‖ ≤
        ckksDivErr P M_a M_y r ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_a) (((2 ^ m : ℕ) : ℝ) / 2 + E_b) /
          P.Δ ℓ + ‖a' r₀‖ * (‖1 - b r₀‖ ^ (2 ^ r) / ‖b r₀‖)) :
      (PMF.pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          ct_out j - a j / b j‖))).toOuterMeasure {false} ≤ 0 := by
    have hex : ∃ j : Fin (2 ^ m / 2), ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out j - a j / b j‖ :=
      ⟨r₀, norm_sub_triangle_of_lt hdec (by rwa [add_assoc] at hdev)⟩
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not]
    exact (ite_eq_right (not_not.mpr hex)).le
  cases r with
  | zero =>
    have hdec := decrypt_ckksDiv_error_le P hkeys ct_a 0 _ 0 a' b hM_a (fun h => absurd rfl h)
      (phase_encrypt _ _ _ _) (fun h => absurd rfl h) hEa (fun h => absurd rfl h) hnowrap r₀ hb
    simpa only [pmf_norm] using hex_le (ckksDiv P rlk 0 ℓ ct_a 0) hdec
  | succ s =>
    have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
    simp only [pmf_norm]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_b =>
      (PMF.toOuterMeasure_bind_le_add bErrLaw _ _ {false} 0 fun e_b _ he_b => ?_).trans
        (by simpa only [add_zero, ENNReal.coe_zero] using
          ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hb_supp hr))
    have hEb := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 1 + (s + 1))).ne' b e_b 0
      (not_not.mp he_b)
    simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hEb
    let ct_b := encrypt (castPoly (q := P.q (ℓ + 1 + (s + 1))) s_key) a_b
      (encode hm (P.Δ (ℓ + 1 + (s + 1))) b) e_b
    have hdec := decrypt_ckksDiv_error_le P hkeys ct_a ct_b _ _ a' b hM_a hM_y
      (phase_encrypt _ _ _ _) (fun _ => phase_encrypt _ _ _ _) hEa (fun _ => hEb) hnowrap r₀ hb
    exact hex_le (ckksDiv P rlk (s + 1) ℓ ct_a ct_b) hdec

/-! ### 4. Non-Degenerate, Shift-Sharpness, and `r = 0` Boundary Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witCoinVal (ω i)

private theorem witCoinPolyLaw_supp (p : Negacyclic ℤ (2 ^ 2)) (hp : p ∈ witCoinPolyLaw.support)
    (i : Fin (2 ^ 2)) : |p.coeffs i| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [witCoinVal]
  cases ω i <;> decide

private theorem witCoinPolyLaw_embed_supp (p : Negacyclic ℤ (2 ^ 2))
    (hp : p ∈ witCoinPolyLaw.support) (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero) p j‖ ≤ ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ) :=
  norm_embedInt_le (pow_ne_zero 2 two_ne_zero) p
    (fun i => by exact_mod_cast witCoinPolyLaw_supp p hp i) j

private noncomputable def witParams : LeveledParams 2 where
  q k := 2 ^ (40 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (40 + 30 * (k + 1)) = (2 : ℝ) ^ (40 + 30 * k) * (2 : ℝ) ^ 30 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 4 + 3 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 5
  secretBound := 5
  freshBound := 20

private theorem wit_embedInt_zsmul (c : ℤ) (j : Fin (2 ^ 2 / 2)) :
    embedInt (pow_ne_zero 2 two_ne_zero) (c • (1 : Negacyclic ℤ (2 ^ 2))) j = (c : ℂ) := by
  rw [map_zsmul, map_one]
  simp

private theorem witInv_budgets :
    ckksInvErr witParams (1 / 2) 2 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) <
      (2 : ℝ) ^ 15 ∧
    witParams.Δ 0 * (∏ i : Fin 2, (1 + (1 / 4 : ℝ) ^ (2 ^ i.val))) +
      ckksInvErr witParams (1 / 4) 2 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) <
        (witParams.q 0 : ℝ) / 2 ∧
    witParams.Δ 0 * (∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) +
      ckksInvErr witParams (1 / 2) 2 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) <
        (witParams.q 0 : ℝ) / 2 ∧
    ckksInvErr witParams (1 / 4) 2 0 (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) /
      witParams.Δ 0 + 1 / 16 ≤ 1 / 8 := by
  have h1 : ckksInvErr witParams (1 / 2) 2 0 (2 + 20) < (2 : ℝ) ^ 15 := by
    simp only [ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise, witParams]
    norm_num
  have h2 : ckksInvErr witParams (1 / 4) 2 0 (2 + 20) < (2 : ℝ) ^ 15 := by
    simp only [ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise, witParams]
    norm_num
  simp only [Fin.prod_univ_two, witParams] at h1 h2 ⊢
  norm_num at h1 h2 ⊢
  exact ⟨h1, by linarith, by linarith, by linarith⟩

private theorem witDiv_budgets :
    ckksDivErr witParams 3 (1 / 4) 2 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ))
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < (2 : ℝ) ^ 15 ∧
    witParams.Δ 0 * (2 * ∏ i : Fin 2, (1 + (1 / 4 : ℝ) ^ (2 ^ i.val))) +
      ckksDivErr witParams 2 (1 / 4) 2 0
        (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ))
        (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < (witParams.q 0 : ℝ) / 2 ∧
    witParams.Δ 0 * (3 * ∏ i : Fin 2, (1 + (1 / 4 : ℝ) ^ (2 ^ i.val))) +
      ckksDivErr witParams 3 (1 / 4) 2 0
        (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ))
        (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) < (witParams.q 0 : ℝ) / 2 ∧
    ckksDivErr witParams 2 (1 / 4) 2 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ))
      (((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) / witParams.Δ 0 + 1 / 16 ≤ 1 / 8 := by
  have h1 : ckksDivErr witParams 2 (1 / 4) 2 0 (2 + 20) (2 + 20) < (2 : ℝ) ^ 15 := by
    simp only [ckksDivErr, ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise,
      Fin.prod_univ_two, witParams]
    norm_num
  have h2 : ckksDivErr witParams 3 (1 / 4) 2 0 (2 + 20) (2 + 20) < (2 : ℝ) ^ 15 := by
    simp only [ckksDivErr, ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise,
      Fin.prod_univ_two, witParams]
    norm_num
  simp only [Fin.prod_univ_two, witParams] at h1 h2 ⊢
  norm_num at h1 h2 ⊢
  exact ⟨h2, by linarith, by linarith, by linarith⟩

-- Witness 1 (Homomorphic reciprocal `ckksInv`, `r = 2`): non-constant slots `(3/4, 5/4)`, fair
-- `±1` coin secret/input/RLK laws (`σ = 1`, `B = 5`, `ε_out = 1 / 8`): strictly `< 1` via
-- sub-Gaussian union bound, and exact `= 1` under shift `+(2 ^ 28) • 1` (perturbing slot 0 from
-- `3/4` to `1`, gap `1 / 3`).
private example :
    let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (3 / 4 : ℂ) else (5 / 4 : ℂ)
    z ⟨0, by decide⟩ ≠ z ⟨1, by decide⟩ ∧
      (ckksInvErrorGame (by decide) witParams 2 0 witCoinPolyLaw witCoinPolyLaw
        (fun _ => witCoinPolyLaw) z (1 / 8)).succProbability < 1 ∧
      (ckksInvErrorGame (by decide) witParams 2 0 witCoinPolyLaw
        (witCoinPolyLaw.map (· + (2 ^ 28 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))))
        (fun _ => witCoinPolyLaw) z (1 / 8)).succProbability = 1 := by
  intro z
  obtain ⟨hE, hnw_q, hnw_h, hbud0⟩ := witInv_budgets
  have hsg : ∀ _ : Fin (2 ^ 2),
      HasSubgaussianMGF (fun y => (witCoinVal y : ℝ)) (1 ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  refine ⟨by norm_num [z], lt_of_le_of_lt
    (succProbability_ckksInvErrorGame_le_of_subgaussian (by decide) witParams
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
      z (fun j => by fin_cases j <;> norm_num [z])
      (fun _ j => by fin_cases j <;> norm_num [z]) hnw_q
      (fun j => by
        have hana : ‖1 - z j‖ ^ (2 ^ 2) / ‖z j‖ ≤ 1 / 16 := by fin_cases j <;> norm_num [z]
        linarith [hbud0])
      (fun _ => hsg) (fun _ => hsg) (fun _ _ => hsg)) ?_, ?_⟩
  · have he : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 10000 := by
      rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = (18 : ℕ) * (-1 : ℝ) by norm_num,
        Real.exp_natCast_mul]
      exact (pow_le_pow_left₀ (by positivity) Real.exp_neg_one_lt_half.le 18).trans (by norm_num)
    have hsum : ∑ k : Fin 2, witParams.ksLen (0 + 1 + k.val) = 17 := by decide
    simp only [witParams] at he hsum ⊢
    rw [hsum, ← NNReal.coe_lt_coe]
    push_cast at he ⊢
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_num at he ⊢
    linarith
  · refine succProbability_ckksInvErrorGame_shift_eq_one (by decide) witParams witCoinPolyLaw
      witCoinPolyLaw (fun _ => witCoinPolyLaw) z ((2 ^ 28 : ℤ) • 1) ⟨0, by decide⟩
      (by
        rw [wit_embedInt_zsmul]
        norm_num [z, witParams])
      (fun j => by
        rw [wit_embedInt_zsmul]
        fin_cases j <;> norm_num [z, witParams])
      hnw_h ?_ witCoinPolyLaw_supp witCoinPolyLaw_embed_supp (fun _ => witCoinPolyLaw_supp)
    rw [wit_embedInt_zsmul]
    simp only [z, witParams] at hE ⊢
    norm_num at hE ⊢
    linarith

-- Witness 2 (Homomorphic division `ckksDiv`, `r = 2`): non-constant slots `a = (1, 2)`,
-- `b = (3/4, 5/4)` (`a / b = (4/3, 8/5)`), strictly `< 1` via sub-Gaussian union bound and exact
-- `= 1` under numerator shift `+(2 ^ 29) • 1` (perturbing slot 0 quotient from `4/3` to `2`).
private example :
    let a : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 : ℂ) else (2 : ℂ)
    let b : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (3 / 4 : ℂ) else (5 / 4 : ℂ)
    a ⟨0, by decide⟩ / b ⟨0, by decide⟩ ≠ a ⟨1, by decide⟩ / b ⟨1, by decide⟩ ∧
      (ckksDivErrorGame (by decide) witParams 2 0 witCoinPolyLaw witCoinPolyLaw witCoinPolyLaw
        (fun _ => witCoinPolyLaw) a b (1 / 8)).succProbability < 1 ∧
      (ckksDivErrorGame (by decide) witParams 2 0 witCoinPolyLaw
        (witCoinPolyLaw.map (· + (2 ^ 29 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2)))) witCoinPolyLaw
        (fun _ => witCoinPolyLaw) a b (1 / 8)).succProbability = 1 := by
  intro a b
  obtain ⟨hE3, hnw2, hnw3, hbud0⟩ := witDiv_budgets
  have hb j : b j ≠ 0 := by fin_cases j <;> norm_num [b]
  have hM_y j : ‖1 - b j‖ ≤ (1 / 4 : ℝ) := by fin_cases j <;> norm_num [b]
  have hsg : ∀ _ : Fin (2 ^ 2),
      HasSubgaussianMGF (fun y => (witCoinVal y : ℝ)) (1 ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  refine ⟨by norm_num [a, b], lt_of_le_of_lt
    (succProbability_ckksDivErrorGame_le_of_subgaussian (by decide) witParams
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
      witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
      a b hb (fun j => by fin_cases j <;> norm_num [a]) (fun _ => hM_y) hnw2
      (fun j => by
        have hana : ‖a j‖ * (‖1 - b j‖ ^ (2 ^ 2) / ‖b j‖) ≤ 1 / 16 := by
          fin_cases j <;> norm_num [a, b]
        linarith [hbud0])
      hsg hsg (fun _ => hsg) (fun _ => hsg)) ?_, ?_⟩
  · have he : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 10000 := by
      rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = (18 : ℕ) * (-1 : ℝ) by norm_num,
        Real.exp_natCast_mul]
      exact (pow_le_pow_left₀ (by positivity) Real.exp_neg_one_lt_half.le 18).trans (by norm_num)
    have hsum : ∑ k : Fin 3, witParams.ksLen (0 + 1 + k.val) = 30 := by decide
    simp only [witParams] at he hsum ⊢
    rw [hsum, ← NNReal.coe_lt_coe]
    push_cast at he ⊢
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_num at he ⊢
    linarith
  · refine succProbability_ckksDivErrorGame_shift_eq_one witParams witCoinPolyLaw
      witCoinPolyLaw witCoinPolyLaw (fun _ => witCoinPolyLaw) a b ((2 ^ 29 : ℤ) • 1)
      ⟨0, by decide⟩ (hb _)
      (fun j => by
        rw [wit_embedInt_zsmul]
        fin_cases j <;> norm_num [a, witParams])
      (fun _ => hM_y) hnw3 ?_ witCoinPolyLaw_supp witCoinPolyLaw_embed_supp
      (fun _ => witCoinPolyLaw_embed_supp) (fun _ => witCoinPolyLaw_supp)
    rw [wit_embedInt_zsmul]
    simp only [a, b, witParams] at hE3 ⊢
    norm_num at hE3 ⊢
    linarith

-- Witness 3 (`r = 0` boundary): `ckksInvErrorGame` yields `0` for arbitrary unbounded laws with
-- no tail or radius assumptions; `ckksDivErrorGame` drops an unbounded `bErrLaw` (`δ_b = 100`) and
-- still yields `0` under clean secret, numerator, and single-level relinearization key laws.
private example (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ 2)))
    (rlkErrLaw : Fin 0 → PMF (Negacyclic ℤ (2 ^ 2))) :
    let bigE : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![99999, 0, 0, 0]
    (ckksInvErrorGame (by decide) witParams 0 0 secretLaw inErrLaw rlkErrLaw
        (fun _ => 1) (1 / 8)).succProbability ≤ 0 ∧
      (ckksDivErrorGame (by decide) witParams 0 0 witCoinPolyLaw witCoinPolyLaw (PMF.pure bigE)
        (fun _ => witCoinPolyLaw) (fun _ => 1) (fun _ => 1) (1 / 8)).succProbability ≤ 0 := by
  intro bigE
  refine ⟨?_, ?_⟩
  · have h := succProbability_ckksInvErrorGame_le (by decide) (r := 0) (ℓ := 0) witParams
      secretLaw inErrLaw rlkErrLaw (fun _ => 1) (M_y := 0) (E_in := 0) (ε_out := 1 / 8)
      (fun _ => one_ne_zero)
      (fun h => absurd rfl h)
      (by
        simp only [ckksInvErr, Fin.prod_univ_zero, mul_one, witParams]
        norm_num)
      (fun _ => by
        simp only [ckksInvErr, witParams]
        norm_num)
      100 100 (fun _ => 100) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h)
    simpa only [↓reduceIte] using h
  · have h := succProbability_ckksDivErrorGame_le (by decide) (r := 0) (ℓ := 0) witParams
      witCoinPolyLaw witCoinPolyLaw (PMF.pure bigE) (fun _ => witCoinPolyLaw)
      (fun _ => 1) (fun _ => 1)
      (M_a := 1) (M_y := 0) (E_a := ((2 ^ 2 : ℕ) : ℝ) * (5 : ℕ)) (E_b := 0) (ε_out := 1 / 8)
      (fun _ => one_ne_zero) (fun _ => by norm_num) (fun h => absurd rfl h)
      (by
        simp only [ckksDivErr, ckksInvErr, mulRescaleErr, rescaleNoise, Fin.prod_univ_zero,
          mul_one, witParams]
        norm_num)
      (fun _ => by
        simp only [ckksDivErr, ckksInvErr, mulRescaleErr, rescaleNoise, witParams]
        norm_num)
      0 0 100 (fun _ => 0)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoinPolyLaw_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoinPolyLaw_embed_supp)
      (fun h => absurd rfl h)
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoinPolyLaw_supp)
    simpa only [↓reduceIte, zero_add, mul_zero, Finset.sum_const_zero] using h

end Cslib.Crypto.RLWE.CKKS
