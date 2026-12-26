/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Ring

/-!
# Shared Windowed Relinearization-Key and Tail Helpers for Leveled CKKS

Low-fan-out shared helpers for probabilistic approximate decoding-error games over leveled CKKS
evaluations (`CKKS.ChebyshevNoise`, `CKKS.InverseApproxNoise`, and sibling leveled CKKS noise
modules), avoiding dependencies on polynomial-approximation leaves such as `CKKS.Chebyshev`
(background: [CheonKimKimSong2017], [Hoeffding1963], [Vershynin2018]):

1. **Windowed relinearization-key law and bind reduction** (`ckksWindowRelinKeyLaw`,
   `toOuterMeasure_relinWindow_bind_le`): samples a contiguous window of `w + 1` active
   relinearization keys at levels `ℓ + 1, ..., ℓ + w + 1` via `Probability.PMF.pi` and `kskLaw`,
   fills inactive levels deterministically with noiseless `kskEncrypt`, and peels the secret and
   key-switching tail bounds to expose `P.ValidRelinKeys`.
2. **Shifted encoding error and sub-Gaussian polynomial tails** (`embedInt_encode_shift_sub_le`,
   `toOuterMeasure_polyOfCoeffLaw_mul_le`, `toOuterMeasure_embed_poly_le`,
   `toOuterMeasure_shift_embed_bind_le`): wraps `norm_embedInt_encode_sub_le` for shifted input
   noise, packages the `Real.toNNReal_mul` corollary of `RLWE.toOuterMeasure_polyOfCoeffLaw_le`
   (and its canonical-embedding `ℓ_∞` variant via `norm_embedInt_le`), and peels shifted
   `E`-bounded input error laws with `ThresholdFHE.toOuterMeasure_shift_le_zero`.

## Scope

* Only depends on `CKKS` (not on `CKKS.Chebyshev`, `CKKS.InverseApprox`, or other function
  approximations).
* `embedInt_encode_shift_sub_le` requires only `Δ ≠ 0` (matching `norm_embedInt_encode_sub_le`'s
  arbitrary-scale statement).
* Sub-Gaussian tail helpers impose no positivity guard on `σ : ℝ≥0`. At `σ = 0`, Lean's division
  yields the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* Also exports pure-`ℂ` / seminormed-group helpers `real_embed_shift_slot_eq` and
  `norm_sub_triangle_of_lt` used by noise-shift sharpness proofs.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksWindowRelinKeyLaw`: contiguous active-window relinearization-key
  sampling law on levels `[ℓ + 1, ℓ + w + 1]`, extended deterministically with noiseless
  `kskEncrypt`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_relinWindow_bind_le`: tail union bound peeling the secret
  and contiguous relinearization-key window to expose `P.ValidRelinKeys`.
* `Cslib.Crypto.RLWE.CKKS.embedInt_encode_shift_sub_le`: canonical-embedding error bound for an
  encoded message plus error `e` and shift `shift`.
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`: coefficient-`ℓ_∞` sub-Gaussian
  tail bound with factored `(d : ℝ≥0)` coefficient count.
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_embed_poly_le`: canonical-embedding `ℓ_∞` sub-Gaussian
  tail bound derived from `toOuterMeasure_polyOfCoeffLaw_mul_le` and `norm_embedInt_le`.
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_shift_embed_bind_le`: peels a shifted `E`-bounded input
  error law via `ThresholdFHE.toOuterMeasure_shift_le_zero` and `embedInt_encode_shift_sub_le`.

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

/-- Sampling distribution of per-level relinearization keys on the contiguous active window
`ℓ + 1, ..., ℓ + w + 1`: draws `Fin (w + 1)` active keys independently via `Probability.PMF.pi`
and `kskLaw` with uniform masks and integer errors reduced modulo each level modulus, and fills
inactive levels `k < ℓ + 1` or `k > ℓ + w + 1` deterministically with noiseless `kskEncrypt`. -/
@[expose] noncomputable def ckksWindowRelinKeyLaw {m : ℕ} (P : LeveledParams m) (ℓ w : ℕ)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin (w + 1) → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :=
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  (Probability.PMF.pi fun j : Fin (w + 1) =>
    let sk : Negacyclic (ZMod (P.q (ℓ + 1 + j.val))) (2 ^ m) := castPoly s_key
    kskLaw (P.ksLen (ℓ + 1 + j.val)) P.b
      ((rlkErrLaw j).map (castPoly (q := P.q (ℓ + 1 + j.val)))) sk (sk ^ 2)).map
    fun rlkFin k =>
      if hk : ℓ + 1 ≤ k ∧ k ≤ ℓ + w + 1 then
        (show ℓ + 1 + (k - (ℓ + 1)) = k by omega) ▸ rlkFin ⟨k - (ℓ + 1), by omega⟩
      else
        kskEncrypt P.b (castPoly (q := P.q k) s_key) ((castPoly (q := P.q k) s_key) ^ 2) 0 0

private theorem validRelin_cast {m : ℕ} (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (ksk : KeySwitchKey (2 ^ m) (P.q k₁) (P.ksLen k₁))
    (hvalid : ∃ e, IsKSK P.b (castPoly (q := P.q k₁) s_key) ((castPoly (q := P.q k₁) s_key) ^ 2)
      ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (P.kskBound : ℤ)) :
    ∃ e, IsKSK P.b (castPoly (q := P.q k₂) s_key) ((castPoly (q := P.q k₂) s_key) ^ 2)
      (h ▸ ksk : KeySwitchKey (2 ^ m) (P.q k₂) (P.ksLen k₂)) e ∧
      ∀ j i, |(e j).coeffs i| ≤ (P.kskBound : ℤ) := by
  subst h
  exact hvalid

/-- Outer-measure union bound peeling `secretLaw` and `ckksWindowRelinKeyLaw P ℓ w` to expose
`P.ValidRelinKeys s_key rlk` for the continuation `cont`. -/
theorem toOuterMeasure_relinWindow_bind_le {m ℓ w : ℕ} (P : LeveledParams m)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (w + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) →
      PMF Bool)
    (δ_s err : ℝ≥0) (δ_rlk : Fin (w + 1) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hrlk : ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k)
    (hgood : ∀ s_key rlk, P.ValidRelinKeys s_key rlk →
      (cont s_key rlk).toOuterMeasure ev ≤ err) :
    (secretLaw.bind fun s_key => (ckksWindowRelinKeyLaw P ℓ w s_key rlkErrLaw).bind fun rlk =>
      cont s_key rlk).toOuterMeasure ev ≤
      (δ_s + err + ∑ k : Fin (w + 1), (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k : ℝ≥0) := by
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  simp only [ckksWindowRelinKeyLaw, pmf_norm, PMF.bind_map, ENNReal.coe_add]
  set S_rlk : ℝ≥0 := ∑ k : Fin (w + 1), (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k
  refine (Probability.PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev
    ((S_rlk + err : ℝ≥0) : ℝ≥0∞) fun s_key _ hs_ok => ?_).trans
    ((add_le_add hs le_rfl).trans_eq (by
      push_cast
      ac_rfl))
  refine toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBound rlkErrLaw _ _ δ_rlk hrlk ev _
    fun rlkFin hrlk_ok => hgood s_key _ ⟨not_not.mp hs_ok, fun k => ?_⟩
  by_cases hk : ℓ + 1 ≤ k ∧ k ≤ ℓ + w + 1
  · rw [dite_eq_left hk]
    exact validRelin_cast P s_key (show ℓ + 1 + (k - (ℓ + 1)) = k by omega)
      (rlkFin ⟨k - (ℓ + 1), by omega⟩) (hrlk_ok ⟨k - (ℓ + 1), by omega⟩)
  · rw [dite_eq_right hk]
    exact ⟨0, isKSK_kskEncrypt P.b (castPoly (q := P.q k) s_key)
      ((castPoly (q := P.q k) s_key) ^ 2) 0 0, fun _ _ => by simp⟩

/-- Canonical-embedding error bound for `encode hm Δ z + (e + shift)` around the shifted slot
vector `z j + Δ⁻¹ * embedInt shift j`, reusing `norm_embedInt_encode_sub_le`. -/
theorem embedInt_encode_shift_sub_le {m : ℕ} (hm : 1 ≤ m) {Δ E_in : ℝ} (hΔ : Δ ≠ 0)
    (z : Fin (2 ^ m / 2) → ℂ) (e shift : Negacyclic ℤ (2 ^ m))
    (he : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ z + (e + shift)) j -
      (Δ : ℂ) * (z j + (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 + E_in := by
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have hcancel : embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ z + (e + shift)) j -
      (Δ : ℂ) * (z j + (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j) =
      (embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ z) j - (Δ : ℂ) * z j) +
        embedInt (pow_ne_zero m two_ne_zero) e j := by
    simp only [map_add, Pi.add_apply]
    rw [mul_add, mul_inv_cancel_left₀ hΔC]
    ring
  rw [hcancel]
  exact (norm_add_le _ _).trans (add_le_add (norm_embedInt_encode_sub_le hm Δ z j) (he j))

/-- Coefficient-`ℓ_∞` sub-Gaussian tail bound on an independent coordinate-product polynomial law
with the coordinate count `(d : ℝ≥0)` factored outside `Real.toNNReal`. -/
theorem toOuterMeasure_polyOfCoeffLaw_mul_le {d : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin d → PMF Ω) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ i, HasSubgaussianMGF (fun y => (val y : ℝ)) (σ ^ 2) (μ i).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤
      ((d : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) : ℝ≥0) :=
  (toOuterMeasure_polyOfCoeffLaw_le μ val σ B hsub).trans_eq (by
    rw [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast])

/-- Canonical-embedding `ℓ_∞` sub-Gaussian tail bound derived from
`toOuterMeasure_polyOfCoeffLaw_mul_le` and `norm_embedInt_le`. -/
theorem toOuterMeasure_embed_poly_le {m B : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Fin (2 ^ m) → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ i, HasSubgaussianMGF (fun y => (val y : ℝ)) (σ ^ 2) (μ i).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i)).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ ((2 ^ m : ℕ) : ℝ) * (B : ℝ)} ≤
      (((2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) : ℝ≥0) :=
  (MeasureTheory.OuterMeasure.mono _
    (show {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ ((2 ^ m : ℕ) : ℝ) * (B : ℝ)} ⊆
      {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} from
      fun e he hall => he fun j => norm_embedInt_le (pow_ne_zero m two_ne_zero) e
        (fun i => by exact_mod_cast hall i) j)).trans
    (toOuterMeasure_polyOfCoeffLaw_mul_le val μ σ B hsub)

/-- Peels a shifted `E`-bounded input error law `errLaw.map (· + shift)` on `{false}`, supplying
the shifted canonical-embedding bound from `embedInt_encode_shift_sub_le` to `cont`. -/
theorem toOuterMeasure_shift_embed_bind_le {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (shift : Negacyclic ℤ (2 ^ m))
    (u : Fin (2 ^ m / 2) → ℂ) {E : ℝ}
    (herr : ∀ e ∈ errLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E)
    (cont : Negacyclic ℤ (2 ^ m) → PMF Bool)
    (hgood : ∀ e_in, (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ u + e_in) j -
      (Δ : ℂ) *
        (u j + (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 + E) → (cont e_in).toOuterMeasure {false} ≤ 0) :
    ((errLaw.map (· + shift)).bind cont).toOuterMeasure {false} ≤ 0 :=
  (PMF.toOuterMeasure_bind_le_add (errLaw.map (· + shift)) cont
    {e | ¬ ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (e - shift) j‖ ≤ E} {false} 0
    fun e_in _ he_ok => hgood e_in (by
      simpa only [sub_add_cancel] using embedInt_encode_shift_sub_le hm hΔ
        u (e_in - shift) shift (not_not.mp he_ok))).trans
    (by simpa only [add_zero, ENNReal.coe_zero] using
      ThresholdFHE.toOuterMeasure_shift_le_zero errLaw shift herr)

/-- Rewrites a real-valued slot shift `(x + z.re / Δ : ℝ)` coerced to `ℂ` as
`(x : ℂ) + (Δ : ℂ)⁻¹ * z` whenever `z` has zero imaginary part. -/
theorem real_embed_shift_slot_eq {x Δ : ℝ} {z : ℂ} (hz : z.im = 0) :
    ((x + z.re / Δ : ℝ) : ℂ) = (x : ℂ) + (Δ : ℂ)⁻¹ * z := by
  have hre : (z.re : ℂ) = z := Complex.ext rfl hz.symm
  simp only [div_eq_inv_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv, hre]

/-- Reverse triangle-inequality separation in any seminormed additive group: if
`‖w - target'‖ ≤ δ` and `ε + δ < ‖target' - target‖`, then `ε < ‖w - target‖`. -/
theorem norm_sub_triangle_of_lt {E : Type*} [SeminormedAddGroup E] {w target target' : E}
    {ε δ : ℝ} (hdec : ‖w - target'‖ ≤ δ) (hdev : ε + δ < ‖target' - target‖) :
    ε < ‖w - target‖ := by
  have htri : ‖target' - target‖ ≤ ‖w - target‖ + ‖w - target'‖ := by
    rw [norm_sub_rev w target', add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub target' w target
  exact lt_of_add_lt_add_right ((hdev.trans_le htri).trans_le (add_le_add_right hdec _))

end Cslib.Crypto.RLWE.CKKS
