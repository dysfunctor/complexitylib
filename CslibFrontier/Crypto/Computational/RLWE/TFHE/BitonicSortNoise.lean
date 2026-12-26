/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.BitonicSort
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Homomorphic TFHE Bitonic Sorting

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.BitonicSort`, formalizing probabilistic
decoding-error games, tail-union bounds, independent sub-Gaussian key-tail specializations, and
exact `= 1` plaintext-grid shift failure theorems for `tfheCompareSwap` and `tfheBitonicSort`
(background: [Batcher1968], [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013],
[Hoeffding1963], [Vershynin2018]):

1. **Compare-and-swap error game** (`tfheCompareSwapErrorGame`,
   `succProbability_tfheCompareSwapErrorGame_le`,
   `succProbability_tfheCompareSwapErrorGame_le_of_subgaussian`,
   `succProbability_tfheCompareSwapErrorGame_shift_eq_one`): samples a binary LWE secret `s_in`,
   RLWE secret `S_rlwe`, independent uniform LWE masks, independent input errors `(e_a, e_b)`,
   and evaluation keys `(bk, ksk)` via `tfheEvalKeyLaw`; runs `tfheCompareSwap`; and tests whether
   either output disagrees with `(min a b, max a b)`.
2. **Bitonic sort error game** (`tfheBitonicSortErrorGame`,
   `succProbability_tfheBitonicSortErrorGame_le`,
   `succProbability_tfheBitonicSortErrorGame_le_of_subgaussian`,
   `succProbability_tfheBitonicSortErrorGame_shift_eq_one`): samples `s_in`, independent uniform
   masks, and per-slot input errors `e_in ← PMF.piFin inErrLaw`; returns the direct input decoding
   failure check at `depth = 0` (without sampling `S_rlwe`, `bk`, or `ksk`), and samples
   `S_rlwe` and `(bk, ksk) ← tfheEvalKeyLaw` for `depth ≥ 1`.

## Scope

* Both games assume `[NeZero d]` and `[NeZero q]` (required by `PMF.uniformOfFintype (ZMod q)`
  and `tfheEvalKeyLaw`), without requiring `2 * d ∣ q` or `Odd q`; the rounding remainder
  `q % (2 * d)` is tracked explicitly.
* On all `tfheBitonicSortErrorGame` theorems, `hS_pos` is requested only at `depth = 0` with
  `1 < B`, `hfit` only at `depth = 0`, and all secret-weight, key, gadget, stride, dimension, and
  margin premises (as well as `δ_sIn`, `δ_bk`, `δ_ksk`) are guarded by `depth ≠ 0 →`.
* All bounds are per-coordinate `ℓ_∞` union bounds built on the deterministic worst-case
  `pbsNoiseBound` theorems in `TFHE.BitonicSort`, reusing
  `toOuterMeasure_tfheEvalKey_secret_bind_le` and `PMF.toOuterMeasure_piFin_exists_le`.
  Sub-Gaussian variance proxies `σ_bk, σ_ks : ℝ≥0` carry no positivity guard: at `σ = 0`, Lean's
  division yields the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* The `= 1` failure theorems shift a single input error law on the plaintext grid by
  `((S * m' : ℤ) - (S * m : ℤ)) * (q / (2 * d) : ℕ)` for any `m' < B` with `m' ≠ m`, which
  works for every modulus `q` (divisible or non-divisible) and every `depth : ℕ` without stepping
  outside the flat windows of `tfheReluLUT`.
* Adaptive variance bounds across blind-rotation steps and computational security reductions are
  out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheCompareSwapErrorGame`: probabilistic decoding-error game for
  `tfheCompareSwap`.
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicSortErrorGame`: probabilistic decoding-error game for
  `tfheBitonicSort` (skipping evaluation-key sampling at `depth = 0`).

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheCompareSwapErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheCompareSwapErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheCompareSwapErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` plaintext-grid shift failure for `tfheCompareSwap`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheBitonicSortErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheBitonicSortErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheBitonicSortErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` plaintext-grid shift failure for `tfheBitonicSort`.

## References

Background references only.

* [Kenneth E. Batcher, *Sorting Networks and Their Applications*, Proceedings of the AFIPS Spring
  Joint Computer Conference, vol. 32, pp. 307--314, 1968][Batcher1968].
* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Fully
  Homomorphic Encryption: Bootstrapping in Less Than 0.1 Seconds*, Advances in Cryptology --
  ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3--33, Springer,
  2016][ChillottiGamaGeorgievaIzabachene2016].
* [Craig Gentry, Amit Sahai, and Brent Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Advances in Cryptology -- CRYPTO
  2013, Lecture Notes in Computer Science, vol. 8042, pp. 75--92, Springer,
  2013][GentrySahaiWaters2013].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.BitonicSort Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
  Cslib.Probability MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared Local Helpers -/

private theorem decode_eq_of_phase_le {d q n S B B_e : ℕ} [NeZero d]
    (s_in : Fin n → Bool) (ct : LWECiphertext n q) (u : ℕ) (hu : u < B)
    (hS_pos : 1 < B → 0 < S) (hfit : S * (B - 1) < 2 * d)
    (hdec : 2 * (2 * d) * B_e + 2 * (2 * d - 1) * (q % (2 * d)) < q)
    (hph : ∃ e : ℤ, ct.phase (binarySecret q s_in) =
      ((((S * u : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ B_e) :
    tfheBitonicDecode d q n S s_in ct = u := by
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  obtain ⟨e, hph_eq, he⟩ := hph
  have hSu : S * u < 2 * d := lt_of_le_of_lt (Nat.mul_le_mul_left S (by omega)) hfit
  set mv : ZMod (2 * d) := ((S * u : ℕ) : ZMod (2 * d))
  have hmv : mv.val = S * u := ZMod.val_natCast_of_lt hSu
  rw [tfheBitonicDecode, hph_eq, show ((((S * u : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) =
      ((((q / (2 * d) : ℕ) : ℤ) * (mv.val : ℤ) + e : ℤ) : ZMod q) by rw [hmv, mul_comm],
    Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq he hdec, hmv]
  by_cases hS0 : S = 0
  · subst hS0
    have hB1 : B ≤ 1 := by
      by_contra hgt
      exact absurd (hS_pos (by omega)) (lt_irrefl 0)
    simp [show u = 0 by omega]
  · exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hS0)

private theorem pairErr_toOuterMeasure_le (pA pB : PMF ℤ) (PA PB : ℤ → Prop) (δ_a δ_b : ℝ≥0)
    (hinA : pA.toOuterMeasure {e | ¬ PA e} ≤ δ_a)
    (hinB : pB.toOuterMeasure {e | ¬ PB e} ≤ δ_b) :
    (pA.bind fun ea => pB.map (ea, ·)).toOuterMeasure {e : ℤ × ℤ | ¬ (PA e.1 ∧ PB e.2)} ≤
      δ_a + δ_b := by
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add pA _ {e | ¬ PA e} _ δ_b
    fun ea _ hea => ?_).trans ((add_le_add hinA le_rfl).trans_eq (ENNReal.coe_add _ _).symm)
  rw [PMF.toOuterMeasure_map_apply]
  have hsub : (fun eb => (ea, eb)) ⁻¹' {e : ℤ × ℤ | ¬ (PA e.1 ∧ PB e.2)} = {eb | ¬ PB eb} := by
    ext eb
    simp [not_not.mp hea]
  rw [hsub]
  exact hinB

private theorem toOuterMeasure_false_le_zero_of_toNNReal {g : Game}
    (h : (g.toOuterMeasure {false}).toNNReal ≤ 0) : g.toOuterMeasure {false} ≤ 0 := by
  have hne : g.toOuterMeasure {false} ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply_singleton]
    exact PMF.apply_ne_top g false
  simpa only [ENNReal.coe_zero] using (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).mp h

private theorem encPhase_shift (d q n S : ℕ) (s_in : Fin n → Bool) (a_in : Fin n → ZMod q)
    (u u' : ℕ) (e shift : ℤ)
    (hshift : shift = (((S * u' : ℕ) : ℤ) - ((S * u : ℕ) : ℤ)) * (q / (2 * d) : ℕ)) :
    (lweEncrypt (binarySecret q s_in) a_in
        ((((S * u : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q)).phase
        (binarySecret q s_in) =
      ((((S * u' : ℕ) : ℤ) * (q / (2 * d) : ℕ) + (e - shift) : ℤ) : ZMod q) := by
  rw [phase_lweEncrypt]
  congr 1
  rw [hshift]
  ring

private theorem sum_sort_eq {depth : ℕ} (ascending : Bool) (ms : Fin (arity depth) → ℕ) :
    ∑ i, sort id depth ascending ms i = ∑ i, ms i := by
  simpa only [List.sum_ofFn] using (sort_perm id depth ascending ms).sum_eq

private theorem sort_update_ne {depth : ℕ} (ascending : Bool) (ms : Fin (arity depth) → ℕ)
    (i₀ : Fin (arity depth)) {m' : ℕ} (hne : m' ≠ ms i₀) :
    sort id depth ascending (Function.update ms i₀ m') ≠ sort id depth ascending ms := by
  intro heq
  have hsum : ∑ i, Function.update ms i₀ m' i = ∑ i, ms i := by
    rw [← sum_sort_eq ascending (Function.update ms i₀ m'), ← sum_sort_eq ascending ms, heq]
  have hupd : ∑ i, Function.update ms i₀ m' i + ms i₀ = ∑ i, ms i + m' := by
    rw [← Finset.add_sum_erase _ (Function.update ms i₀ m') (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ ms (Finset.mem_univ i₀)]
    simp only [Function.update_self]
    have hrest : ∑ x ∈ Finset.univ.erase i₀, Function.update ms i₀ m' x =
        ∑ x ∈ Finset.univ.erase i₀, ms x :=
      Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
    rw [hrest]
    omega
  omega

/-! ### 2. Probabilistic Compare-and-Swap Error Game -/

/-- Probabilistic decoding-error game for `tfheCompareSwap`: samples a binary LWE secret `s_in`,
an RLWE secret `S_rlwe`, independent uniform LWE masks `(a_a, a_b)`, independent input errors
`(e_a, e_b)`, and TFHE evaluation keys via `tfheEvalKeyLaw`; encrypts `(a, b)` at stride `S` and
scale `⌊q / (2 * d)⌋`; runs `tfheCompareSwap`; and outputs whether either decoded output disagrees
with `(min a b, max a b)`. -/
@[expose] noncomputable def tfheCompareSwapErrorGame {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks S B r : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLawA inErrLawB : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : ℕ) : Game := do
  let s_in ← sInLaw
  let S_rlwe ← sRLWELaw
  let masks ← PMF.uniformOfFintype ((Fin n → ZMod q) × (Fin n → ZMod q))
  let errs ← inErrLawA.bind fun ea => inErrLawB.map (ea, ·)
  let ek ← tfheEvalKeyLaw b_g b_ks S_rlwe s_in bkErrLaw kskErrLaw
  let ct_a := lweEncrypt (binarySecret q s_in) masks.1
    ((((S * a : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs.1 : ℤ) : ZMod q)
  let ct_b := lweEncrypt (binarySecret q s_in) masks.2
    ((((S * b : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs.2 : ℤ) : ZMod q)
  let out := tfheCompareSwap b_g b_ks S B r ek.bk ek.ksk ct_a ct_b
  pure (decide (tfheBitonicDecode d q n S s_in out.1 ≠ min a b ∨
    tfheBitonicDecode d q n S s_in out.2 ≠ max a b))

private theorem tfheCompareSwap_good_decode {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    {b_g b_ks B_rgsw B_lweks S B r B_in W a b : ℕ}
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d)
    (ha : a < B) (hb : b < B)
    (hmargin : 4 * d * (B_in + max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + W) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    {s_in : Fin n → Bool} {S_rlwe : Negacyclic (ZMod q) d}
    {ek : TFHEEvalKey d n q ℓ ℓ_ks} {ct_a ct_b : LWECiphertext n q}
    (hs_in : BitString.weight s_in ≤ W)
    (hbk : ∃ e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d,
      IsBootstrappingKey b_g S_rlwe s_in ek.bk e₀ e₁ ∧
      (∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw) ∧
      (∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw))
    (hksk : ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ek.ksk e_ksk ∧
      ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hct_a : ∃ e_a : ℤ, ct_a.phase (binarySecret q s_in) =
      ((((S * a : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e_a : ℤ) : ZMod q) ∧ |e_a| ≤ B_in)
    (hct_b : ∃ e_b : ℤ, ct_b.phase (binarySecret q s_in) =
      ((((S * b : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e_b : ℤ) : ZMod q) ∧ |e_b| ≤ B_in) :
    let out := tfheCompareSwap b_g b_ks S B r ek.bk ek.ksk ct_a ct_b
    tfheBitonicDecode d q n S s_in out.1 = min a b ∧
      tfheBitonicDecode d q n S s_in out.2 = max a b := by
  obtain ⟨e₀, e₁, hbk', he₀, he₁⟩ := hbk
  obtain ⟨e_ksk, hksk', he_ksk⟩ := hksk
  have hmargin' : 4 * d * (B_in + max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hs_in 1)) _) hmargin
  obtain ⟨h1, h2⟩ := tfheCompareSwap_phase_and_noise_le b_g b_ks B_rgsw B_lweks S B r B_in
    hq_g hq_ks hS hd s_in S_rlwe ek.bk e₀ e₁ hbk' he₀ he₁ ek.ksk e_ksk hksk' he_ksk hmargin'
    ct_a ct_b a b ha hb hct_a hct_b
  have hfit : S * (B - 1) < 2 * d := by
    have := mul_assoc 2 S (B - 1)
    omega
  exact ⟨decode_eq_of_phase_le s_in _ (min a b) (by omega) (fun _ => by omega) hfit hdec h1,
    decode_eq_of_phase_le s_in _ (max a b) (by omega) (fun _ => by omega) hfit hdec h2⟩

/-- Five-tail union bound on `tfheCompareSwapErrorGame`: failure probability is at most
`δ_sIn + δ_a + δ_b + δ_bk + δ_ksk`. -/
theorem succProbability_tfheCompareSwapErrorGame_le {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks S B r B_in W : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLawA inErrLawB : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : ℕ) (ha : a < B) (hb : b < B)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d)
    (hmargin : 4 * d * (B_in + max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + W) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    (δ_sIn δ_a δ_b δ_bk δ_ksk : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hinA : inErrLawA.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_a)
    (hinB : inErrLawB.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_b)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j t, |err j t| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (tfheCompareSwapErrorGame b_g b_ks S B r sInLaw sRLWELaw inErrLawA inErrLawB
        bkErrLaw kskErrLaw a b).succProbability ≤
      δ_sIn + δ_a + δ_b + δ_bk + δ_ksk := by
  have hbound := toOuterMeasure_tfheEvalKey_secret_bind_le
    (α_mask := (Fin n → ZMod q) × (Fin n → ZMod q)) (α_in := ℤ × ℤ)
    b_g b_ks B_rgsw B_lweks
    sInLaw sRLWELaw (inErrLawA.bind fun ea => inErrLawB.map (ea, ·)) bkErrLaw kskErrLaw
    {s | ¬ BitString.weight s ≤ W}
    {e : ℤ × ℤ | ¬ (|e.1| ≤ (B_in : ℤ) ∧ |e.2| ≤ (B_in : ℤ))}
    δ_sIn (δ_a + δ_b) δ_bk δ_ksk {true}
    (fun s_in _ masks errs ek =>
      let ct_a := lweEncrypt (binarySecret q s_in) masks.1
        ((((S * a : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs.1 : ℤ) : ZMod q)
      let ct_b := lweEncrypt (binarySecret q s_in) masks.2
        ((((S * b : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs.2 : ℤ) : ZMod q)
      let out := tfheCompareSwap b_g b_ks S B r ek.bk ek.ksk ct_a ct_b
      pure (decide (tfheBitonicDecode d q n S s_in out.1 ≠ min a b ∨
        tfheBitonicDecode d q n S s_in out.2 ≠ max a b)))
    hsIn (pairErr_toOuterMeasure_le inErrLawA inErrLawB (fun e => |e| ≤ (B_in : ℤ))
      (fun e => |e| ≤ (B_in : ℤ)) δ_a δ_b hinA hinB) hbk hksk
    fun s_in S_rlwe masks errs ek hs he hbk' hksk' => by
      obtain ⟨hea, heb⟩ := not_not.mp he
      obtain ⟨h1, h2⟩ := tfheCompareSwap_good_decode hq_g hq_ks hS hd ha hb hmargin hdec
        (not_not.mp hs) hbk' hksk'
        ⟨errs.1, phase_lweEncrypt _ _ _, hea⟩
        ⟨errs.2, phase_lweEncrypt _ _ _, heb⟩
      dsimp only
      rw [h1, h2]
      simp
  simpa only [tfheCompareSwapErrorGame, Game.succProbability, PMF.toOuterMeasure_apply_singleton]
    using hbound.trans_eq (by ring)

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_tfheCompareSwapErrorGame_le` (zero-proxy `σ_bk, σ_ks : ℝ≥0`). -/
theorem succProbability_tfheCompareSwapErrorGame_le_of_subgaussian {d q ℓ ℓ_ks n : ℕ}
    [NeZero d] [NeZero q] {Ω_bk Ω_ks : Type*} [Fintype Ω_bk] [MeasurableSpace Ω_bk]
    [MeasurableSingletonClass Ω_bk] [Finite Ω_ks] [MeasurableSpace Ω_ks]
    [MeasurableSingletonClass Ω_ks]
    (b_g b_ks B_rgsw B_lweks S B r B_in W : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLawA inErrLawB : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_bk : ∀ k idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k idx).toMeasure)
    (hsub_ks : ∀ jt, HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jt).toMeasure)
    (a b : ℕ) (ha : a < B) (hb : b < B)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d)
    (hmargin : 4 * d * (B_in + max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + W) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    (δ_sIn δ_a δ_b : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hinA : inErrLawA.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_a)
    (hinB : inErrLawB.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_b) :
    (tfheCompareSwapErrorGame b_g b_ks S B r sInLaw sRLWELaw inErrLawA inErrLawB
        (bkErrLawOfCoeff val_bk μ_bk)
        ((Probability.PMF.pi μ_ks).map fun ω j t => val_ks (ω (j, t))) a b).succProbability ≤
      δ_sIn + δ_a + δ_b +
        Real.toNNReal ((2 * n * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_tfheCompareSwapErrorGame_le b_g b_ks B_rgsw B_lweks S B r B_in W
    sInLaw sRLWELaw inErrLawA inErrLawB _ _ a b ha hb hq_g hq_ks hS hd hmargin hdec
    δ_sIn δ_a δ_b _ _ hsIn hinA hinB
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw hsub_bk)
    (kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks hsub_ks)

/-- Exact `= 1` failure of `tfheCompareSwapErrorGame` under a plaintext-grid shift on the first
input replacing `a` by any `a' < B` with `a' ≠ a`. -/
theorem succProbability_tfheCompareSwapErrorGame_shift_eq_one {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    [NeZero q] (b_g b_ks B_rgsw B_lweks S B r B_in W : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLawA inErrLawB : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a a' b : ℕ) (ha' : a' < B) (hb : b < B) (hne : a' ≠ a)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d)
    (hmargin : 4 * d * (B_in + max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + W) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    (hs_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hinA_supp : ∀ e ∈ inErrLawA.support, |e| ≤ (B_in : ℤ))
    (hinB_supp : ∀ e ∈ inErrLawB.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j t, |err j t| ≤ (B_lweks : ℤ)) :
    let shift : ℤ := (((S * a' : ℕ) : ℤ) - ((S * a : ℕ) : ℤ)) * (q / (2 * d) : ℕ)
    (tfheCompareSwapErrorGame b_g b_ks S B r sInLaw sRLWELaw
        (inErrLawA.map (· + shift)) inErrLawB bkErrLaw kskErrLaw a b).succProbability = 1 := by
  intro shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero := toOuterMeasure_tfheEvalKey_secret_bind_le
    (α_mask := (Fin n → ZMod q) × (Fin n → ZMod q)) (α_in := ℤ × ℤ)
    b_g b_ks B_rgsw B_lweks
    sInLaw sRLWELaw ((inErrLawA.map (· + shift)).bind fun ea => inErrLawB.map (ea, ·))
    bkErrLaw kskErrLaw
    {s | ¬ BitString.weight s ≤ W}
    {e : ℤ × ℤ | ¬ (|e.1 - shift| ≤ (B_in : ℤ) ∧ |e.2| ≤ (B_in : ℤ))}
    0 0 0 0 {false}
    (fun s_in _ masks errs ek =>
      let ct_a := lweEncrypt (binarySecret q s_in) masks.1
        ((((S * a : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs.1 : ℤ) : ZMod q)
      let ct_b := lweEncrypt (binarySecret q s_in) masks.2
        ((((S * b : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs.2 : ℤ) : ZMod q)
      let out := tfheCompareSwap b_g b_ks S B r ek.bk ek.ksk ct_a ct_b
      pure (decide (tfheBitonicDecode d q n S s_in out.1 ≠ min a b ∨
        tfheBitonicDecode d q n S s_in out.2 ≠ max a b)))
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs_supp)
    (by
      simpa only [ENNReal.coe_zero, add_zero] using pairErr_toOuterMeasure_le
        (inErrLawA.map (· + shift)) inErrLawB
        (fun e => |e - shift| ≤ (B_in : ℤ)) (fun e => |e| ≤ (B_in : ℤ)) 0 0
        (ThresholdFHE.toOuterMeasure_shift_le_zero inErrLawA shift hinA_supp)
        (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hinB_supp))
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hbk_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hksk_supp)
    fun s_in S_rlwe masks errs ek hs he hbk' hksk' => by
      obtain ⟨hea, heb⟩ := not_not.mp he
      have hph_a := encPhase_shift d q n S s_in masks.1 a a' errs.1 shift rfl
      obtain ⟨h1, h2⟩ := tfheCompareSwap_good_decode hq_g hq_ks hS hd ha' hb hmargin hdec
        (not_not.mp hs) hbk' hksk'
        ⟨errs.1 - shift, hph_a, hea⟩
        ⟨errs.2, phase_lweEncrypt _ _ _, heb⟩
      have hdiff : min a' b ≠ min a b ∨ max a' b ≠ max a b := by omega
      dsimp only
      rw [h1, h2]
      simp [hdiff]
  exact toOuterMeasure_false_le_zero_of_toNNReal (by
    simpa only [tfheCompareSwapErrorGame, add_zero] using hzero)

/-! ### 3. Probabilistic Bitonic Sort Error Game -/

/-- Probabilistic decoding-error game for `tfheBitonicSort`: samples `s_in`, independent uniform
LWE masks, and per-slot input errors `PMF.piFin inErrLaw`. At `depth = 0`, it evaluates direct
input decoding without sampling `S_rlwe`, `bk`, or `ksk`; at `depth ≥ 1`, it samples `S_rlwe` and
`(bk, ksk) ← tfheEvalKeyLaw` and tests whether any output slot disagrees with
`Cslib.BitonicSort.sort id depth ascending ms`. -/
@[expose] noncomputable def tfheBitonicSortErrorGame {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks S B r : ℕ) (depth : ℕ) (ascending : Bool) (ms : Fin (arity depth) → ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : Fin (arity depth) → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) : Game :=
  match depth with
  | 0 => do
    let s_in ← sInLaw
    let masks ← PMF.uniformOfFintype (Fin (arity 0) → Fin n → ZMod q)
    let errs ← PMF.piFin inErrLaw
    let cts := fun i => lweEncrypt (binarySecret q s_in) (masks i)
      ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs i : ℤ) : ZMod q)
    pure (decide (∃ i, tfheBitonicDecode d q n S s_in (cts i) ≠ sort id 0 ascending ms i))
  | depth + 1 => do
    let s_in ← sInLaw
    let S_rlwe ← sRLWELaw
    let masks ← PMF.uniformOfFintype (Fin (arity (depth + 1)) → Fin n → ZMod q)
    let errs ← PMF.piFin inErrLaw
    let ek ← tfheEvalKeyLaw b_g b_ks S_rlwe s_in bkErrLaw kskErrLaw
    let cts := fun i => lweEncrypt (binarySecret q s_in) (masks i)
      ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs i : ℤ) : ZMod q)
    let out := tfheBitonicSort b_g b_ks S B r ek.bk ek.ksk (depth + 1) ascending cts
    pure (decide (∃ i,
      tfheBitonicDecode d q n S s_in (out i) ≠ sort id (depth + 1) ascending ms i))

private theorem piFin_bad_le_sum {k : ℕ} (inErrLaw : Fin k → PMF ℤ) (B_in : ℕ)
    (δ_in : Fin k → ℝ≥0)
    (hin : ∀ i, (inErrLaw i).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in i) :
    (PMF.piFin inErrLaw).toOuterMeasure {e : Fin k → ℤ | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤
      ((∑ i, δ_in i : ℝ≥0) : ℝ≥0∞) := by
  have hset : {e : Fin k → ℤ | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} =
      {e : Fin k → ℤ | ∃ i, e i ∈ {x : ℤ | ¬ |x| ≤ (B_in : ℤ)}} := by
    ext e
    simp only [Set.mem_ofPred_eq, not_forall]
  rw [hset]
  exact (PMF.toOuterMeasure_piFin_exists_le inErrLaw _).trans
    ((Finset.sum_le_sum fun i _ => hin i).trans_eq <| by
      push_cast
      rfl)

private theorem toOuterMeasure_bitonicSortZero_le {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks S B r : ℕ) (ascending : Bool) (ms : Fin (arity 0) → ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : Fin (arity 0) → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (P : (Fin (arity 0) → ℤ) → Prop) (out : Bool) (δ : ℝ≥0)
    (hbad : (PMF.piFin errLaw).toOuterMeasure {e | ¬ P e} ≤ δ)
    (hgood : ∀ (s_in : Fin n → Bool) (masks : Fin (arity 0) → Fin n → ZMod q)
      (errs : Fin (arity 0) → ℤ), P errs →
      decide (∃ i, tfheBitonicDecode d q n S s_in (lweEncrypt (binarySecret q s_in) (masks i)
        ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs i : ℤ) : ZMod q)) ≠
        sort id 0 ascending ms i) = !out) :
    (tfheBitonicSortErrorGame b_g b_ks S B r 0 ascending ms sInLaw sRLWELaw errLaw
        bkErrLaw kskErrLaw).toOuterMeasure {out} ≤ δ := by
  dsimp only [tfheBitonicSortErrorGame]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in =>
    Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun masks => ?_
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add (PMF.piFin errLaw) _
    {e | ¬ P e} {out} 0 fun errs _ herr => ?_).trans
    ((add_le_add hbad le_rfl).trans_eq (add_zero _))
  rw [hgood s_in masks errs (not_not.mp herr)]
  cases out <;> simp

private theorem tfheBitonicSort_good_succ {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    {b_g b_ks B_rgsw B_lweks S B r B_in W depth : ℕ}
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : 2 * r < S) (hd : 2 * S * (B - 1) + 2 * r < d)
    (hmargin : 8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + W) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    {ascending : Bool} {ms : Fin (arity (depth + 1)) → ℕ} (hms : ∀ i, ms i < B)
    {s_in : Fin n → Bool} {S_rlwe : Negacyclic (ZMod q) d}
    {ek : TFHEEvalKey d n q ℓ ℓ_ks}
    {cts : Fin (arity (depth + 1)) → LWECiphertext n q}
    (hs_in : BitString.weight s_in ≤ W)
    (hbk : ∃ e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d,
      IsBootstrappingKey b_g S_rlwe s_in ek.bk e₀ e₁ ∧
      (∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw) ∧
      (∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw))
    (hksk : ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) S_rlwe.coeffs ek.ksk e_ksk ∧
      ∀ j t, |e_ksk j t| ≤ B_lweks)
    (hct : ∀ i, ∃ e : ℤ, (cts i).phase (binarySecret q s_in) =
      ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ZMod q) ∧ |e| ≤ B_in) :
    ∀ i, tfheBitonicDecode d q n S s_in
        (tfheBitonicSort b_g b_ks S B r ek.bk ek.ksk (depth + 1) ascending cts i) =
      sort id (depth + 1) ascending ms i := by
  obtain ⟨e₀, e₁, hbk', he₀, he₁⟩ := hbk
  obtain ⟨e_ksk, hksk', he_ksk⟩ := hksk
  have hne : depth + 1 ≠ 0 := Nat.succ_ne_zero depth
  have hmargin' : 8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + BitString.weight s_in) ≤ 2 * q * r :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hs_in 1)) _) hmargin
  exact tfheBitonicSort_decrypt_eq_sort b_g b_ks B_rgsw B_lweks S B r B_in (depth + 1)
    (fun h => absurd h hne) (fun h => absurd h hne) (fun _ => hq_g) (fun _ => hq_ks)
    (fun _ => hS) (fun _ => hd) s_in S_rlwe ek.bk e₀ e₁ (fun _ => hbk') (fun _ => he₀)
    (fun _ => he₁) ek.ksk e_ksk (fun _ => hksk') (fun _ => he_ksk) (fun _ => hmargin')
    (by simpa only [hne, ↓reduceIte] using hdec) ascending cts ms hms hct

/-- Depth-independent tail union bound on `tfheBitonicSortErrorGame`: at `depth = 0`, all
key/gadget/margin premises and `δ_sIn, δ_bk, δ_ksk` drop out completely. -/
theorem succProbability_tfheBitonicSortErrorGame_le {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks S B r B_in W depth : ℕ) (ascending : Bool)
    (ms : Fin (arity depth) → ℕ) (hms : ∀ i, ms i < B)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : Fin (arity depth) → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hS_pos : depth = 0 → 1 < B → 0 < S) (hfit : depth = 0 → S * (B - 1) < 2 * d)
    (hq_g : depth ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : depth ≠ 0 → 2 * r < S) (hd : depth ≠ 0 → 2 * S * (B - 1) + 2 * r < d)
    (hmargin : depth ≠ 0 →
      8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + W) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) *
        (if depth = 0 then B_in else pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    (δ_sIn : ℝ≥0) (δ_in : Fin (arity depth) → ℝ≥0) (δ_bk δ_ksk : ℝ≥0)
    (hsIn : depth ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hin : ∀ i, (inErrLaw i).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in i)
    (hbk : depth ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : depth ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j t, |err j t| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (tfheBitonicSortErrorGame b_g b_ks S B r depth ascending ms sInLaw sRLWELaw inErrLaw
        bkErrLaw kskErrLaw).succProbability ≤
      (∑ i, δ_in i) + if depth = 0 then 0 else δ_sIn + δ_bk + δ_ksk := by
  cases depth with
  | zero =>
    have hle := toOuterMeasure_bitonicSortZero_le b_g b_ks S B r ascending ms sInLaw sRLWELaw
      inErrLaw bkErrLaw kskErrLaw (fun e => ∀ i, |e i| ≤ (B_in : ℤ)) true (∑ i, δ_in i)
      (piFin_bad_le_sum inErrLaw B_in δ_in hin) fun s_in masks errs herr =>
        decide_eq_false fun ⟨i, hi⟩ => hi (decode_eq_of_phase_le s_in _ (ms i) (hms i) (hS_pos rfl)
          (hfit rfl) (by simpa only [↓reduceIte] using hdec)
          ⟨errs i, phase_lweEncrypt _ _ _, herr i⟩)
    simp only [↓reduceIte, add_zero]
    ennreal_to_nnreal [Game.succProbability, ← PMF.toOuterMeasure_apply_singleton] using hle
  | succ depth =>
    have hne : depth + 1 ≠ 0 := Nat.succ_ne_zero depth
    have hbound := toOuterMeasure_tfheEvalKey_secret_bind_le
      (α_mask := Fin (arity (depth + 1)) → Fin n → ZMod q) (α_in := Fin (arity (depth + 1)) → ℤ)
      b_g b_ks B_rgsw B_lweks
      sInLaw sRLWELaw (PMF.piFin inErrLaw) bkErrLaw kskErrLaw
      {s | ¬ BitString.weight s ≤ W}
      {e : Fin (arity (depth + 1)) → ℤ | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
      δ_sIn (∑ i, δ_in i) δ_bk δ_ksk {true}
      (fun s_in _ masks errs ek =>
        pure (decide (∃ i,
          tfheBitonicDecode d q n S s_in
            (tfheBitonicSort b_g b_ks S B r ek.bk ek.ksk (depth + 1) ascending
              (fun k => lweEncrypt (binarySecret q s_in) (masks k)
                ((((S * ms k : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs k : ℤ) : ZMod q)) i) ≠
          sort id (depth + 1) ascending ms i)))
      (hsIn hne) (piFin_bad_le_sum inErrLaw B_in δ_in hin) (hbk hne) (hksk hne)
      fun s_in S_rlwe masks errs ek hs he hbk' hksk' => by
        have heq := tfheBitonicSort_good_succ (ascending := ascending)
          (cts := fun k => lweEncrypt (binarySecret q s_in) (masks k)
            ((((S * ms k : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs k : ℤ) : ZMod q))
          (hq_g hne) (hq_ks hne) (hS hne) (hd hne)
          (hmargin hne) (by simpa only [hne, ↓reduceIte] using hdec) hms
          (not_not.mp hs) hbk' hksk'
          (fun i => ⟨errs i, phase_lweEncrypt _ _ _, not_not.mp he i⟩)
        have hfalse : decide (∃ i, tfheBitonicDecode d q n S s_in
            (tfheBitonicSort b_g b_ks S B r ek.bk ek.ksk (depth + 1) ascending
              (fun k => lweEncrypt (binarySecret q s_in) (masks k)
                ((((S * ms k : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs k : ℤ) : ZMod q)) i) ≠
            sort id (depth + 1) ascending ms i) = false :=
          decide_eq_false fun ⟨i, hi⟩ => hi (heq i)
        rw [hfalse]
        simp
    simpa only [hne, ↓reduceIte, tfheBitonicSortErrorGame, Game.succProbability,
      PMF.toOuterMeasure_apply_singleton] using hbound.trans_eq (by ring)

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_tfheBitonicSortErrorGame_le` (zero-proxy `σ_bk, σ_ks : ℝ≥0`; all key premises
are guarded on `depth ≠ 0 →`). -/
theorem succProbability_tfheBitonicSortErrorGame_le_of_subgaussian {d q ℓ ℓ_ks n : ℕ}
    [NeZero d] [NeZero q] {Ω_bk Ω_ks : Type*} [Fintype Ω_bk] [MeasurableSpace Ω_bk]
    [MeasurableSingletonClass Ω_bk] [Finite Ω_ks] [MeasurableSpace Ω_ks]
    [MeasurableSingletonClass Ω_ks]
    (b_g b_ks B_rgsw B_lweks S B r B_in W depth : ℕ) (ascending : Bool)
    (ms : Fin (arity depth) → ℕ) (hms : ∀ i, ms i < B)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : Fin (arity depth) → PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_bk : depth ≠ 0 →
      ∀ k idx, HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k idx).toMeasure)
    (hsub_ks : depth ≠ 0 →
      ∀ jt, HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jt).toMeasure)
    (hS_pos : depth = 0 → 1 < B → 0 < S) (hfit : depth = 0 → S * (B - 1) < 2 * d)
    (hq_g : depth ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : depth ≠ 0 → 2 * r < S) (hd : depth ≠ 0 → 2 * S * (B - 1) + 2 * r < d)
    (hmargin : depth ≠ 0 →
      8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + W) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) *
        (if depth = 0 then B_in else pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    (δ_sIn : ℝ≥0) (δ_in : Fin (arity depth) → ℝ≥0)
    (hsIn : depth ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hin : ∀ i, (inErrLaw i).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in i) :
    (tfheBitonicSortErrorGame b_g b_ks S B r depth ascending ms sInLaw sRLWELaw inErrLaw
        (bkErrLawOfCoeff val_bk μ_bk)
        ((Probability.PMF.pi μ_ks).map fun ω j t => val_ks (ω (j, t)))).succProbability ≤
      (∑ i, δ_in i) + if depth = 0 then 0 else
        δ_sIn +
          Real.toNNReal ((2 * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          Real.toNNReal ((d * ℓ_ks : ℝ) *
            (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_tfheBitonicSortErrorGame_le b_g b_ks B_rgsw B_lweks S B r B_in W depth ascending
    ms hms sInLaw sRLWELaw inErrLaw _ _ hS_pos hfit hq_g hq_ks hS hd hmargin hdec δ_sIn δ_in _ _
    hsIn hin
    (fun hne => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw (hsub_bk hne))
    (fun hne => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks (hsub_ks hne))

private theorem piFin_shift_bad_le_zero {k : ℕ} (inErrLaw : Fin k → PMF ℤ) (B_in : ℕ)
    (i₀ : Fin k) (shift : ℤ)
    (hin_supp : ∀ i, ∀ e ∈ (inErrLaw i).support, |e| ≤ (B_in : ℤ)) :
    (PMF.piFin (Function.update inErrLaw i₀ ((inErrLaw i₀).map (· + shift)))).toOuterMeasure
        {e : Fin k → ℤ | ¬ ∀ i, |e i - (if i = i₀ then shift else 0)| ≤ (B_in : ℤ)} ≤
      (0 : ℝ≥0) := by
  have hcoord (i : Fin k) :
      (Function.update inErrLaw i₀ ((inErrLaw i₀).map (· + shift)) i).toOuterMeasure
        {x : ℤ | ¬ |x - (if i = i₀ then shift else 0)| ≤ (B_in : ℤ)} ≤ (0 : ℝ≥0) := by
    by_cases hi : i = i₀
    · subst hi
      simpa only [Function.update_self, ↓reduceIte] using
        ThresholdFHE.toOuterMeasure_shift_le_zero (inErrLaw i) shift (hin_supp i)
    · simpa only [Function.update_of_ne hi, hi, ↓reduceIte, sub_zero] using
        ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hin_supp i)
  have hset : {e : Fin k → ℤ | ¬ ∀ i, |e i - (if i = i₀ then shift else 0)| ≤ (B_in : ℤ)} =
      {e : Fin k → ℤ | ∃ i, e i ∈ {x : ℤ | ¬ |x - (if i = i₀ then shift else 0)| ≤ (B_in : ℤ)}} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, not_forall]
  rw [hset]
  exact (PMF.toOuterMeasure_piFin_exists_le _ _).trans
    ((Finset.sum_le_sum fun i _ => hcoord i).trans_eq (by simp))

/-- Exact `= 1` failure of `tfheBitonicSortErrorGame` under a plaintext-grid shift at any single
slot `i₀` replacing `ms i₀` by any `m' < B` with `m' ≠ ms i₀`. All key, gadget, stride, dimension,
and margin premises are guarded on `depth ≠ 0 →`. -/
theorem succProbability_tfheBitonicSortErrorGame_shift_eq_one {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    [NeZero q] (b_g b_ks B_rgsw B_lweks S B r B_in W depth : ℕ) (ascending : Bool)
    (ms : Fin (arity depth) → ℕ) (i₀ : Fin (arity depth))
    (hms : ∀ i, i ≠ i₀ → ms i < B) (m' : ℕ) (hm' : m' < B) (hne_m : m' ≠ ms i₀)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : Fin (arity depth) → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hS_pos : depth = 0 → 1 < B → 0 < S) (hfit : depth = 0 → S * (B - 1) < 2 * d)
    (hq_g : depth ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS : depth ≠ 0 → 2 * r < S) (hd : depth ≠ 0 → 2 * S * (B - 1) + 2 * r < d)
    (hmargin : depth ≠ 0 →
      8 * d * max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (S * (B - 1)) * (q % (2 * d)) + q * (1 + W) ≤ 2 * q * r)
    (hdec : 2 * (2 * d) *
        (if depth = 0 then B_in else pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
      2 * (2 * d - 1) * (q % (2 * d)) < q)
    (hs_supp : depth ≠ 0 → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hin_supp : ∀ i, ∀ e ∈ (inErrLaw i).support, |e| ≤ (B_in : ℤ))
    (hbk_supp : depth ≠ 0 → ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk_supp : depth ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j t, |err j t| ≤ (B_lweks : ℤ)) :
    let shift : ℤ := (((S * m' : ℕ) : ℤ) - ((S * ms i₀ : ℕ) : ℤ)) * (q / (2 * d) : ℕ)
    (tfheBitonicSortErrorGame b_g b_ks S B r depth ascending ms sInLaw sRLWELaw
        (Function.update inErrLaw i₀ ((inErrLaw i₀).map (· + shift)))
        bkErrLaw kskErrLaw).succProbability = 1 := by
  intro shift
  let ms' := Function.update ms i₀ m'
  have hms' : ∀ i, ms' i < B := fun i => by by_cases hi : i = i₀ <;> simp [ms', hi, hm', hms]
  have hph_upd (s_in : Fin n → Bool) (masks : Fin (arity depth) → Fin n → ZMod q)
      (errs : Fin (arity depth) → ℤ) (i : Fin (arity depth)) :
      (lweEncrypt (binarySecret q s_in) (masks i)
        ((((S * ms i : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs i : ℤ) : ZMod q)).phase
        (binarySecret q s_in) =
      ((((S * ms' i : ℕ) : ℤ) * (q / (2 * d) : ℕ) +
          (errs i - if i = i₀ then shift else 0) : ℤ) : ZMod q) := by
    by_cases hi : i = i₀
    · subst hi
      rw [show ms' i = m' from Function.update_self i m' ms, ite_eq_left rfl]
      exact encPhase_shift d q n S s_in (masks i) (ms i) m' (errs i) shift rfl
    · simpa only [ms', Function.update_of_ne hi, hi, ↓reduceIte, sub_zero] using
        phase_lweEncrypt (binarySecret q s_in) (masks i) _
  have ⟨j, hj⟩ : ∃ i, sort id depth ascending ms' i ≠ sort id depth ascending ms i := by
    by_contra hall
    exact sort_update_ne ascending ms i₀ hne_m (funext fun i => not_not.mp (not_exists.mp hall i))
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  cases depth with
  | zero =>
    exact toOuterMeasure_bitonicSortZero_le b_g b_ks S B r ascending ms sInLaw sRLWELaw
      (Function.update inErrLaw i₀ ((inErrLaw i₀).map (· + shift))) bkErrLaw kskErrLaw
      (fun e => ∀ i, |e i - (if i = i₀ then shift else 0)| ≤ (B_in : ℤ)) false 0
      (piFin_shift_bad_le_zero inErrLaw B_in i₀ shift hin_supp) fun s_in masks errs herr =>
        decide_eq_true ⟨j, by
          rwa [decode_eq_of_phase_le s_in _ (ms' j) (hms' j) (hS_pos rfl) (hfit rfl)
            (by simpa only [↓reduceIte] using hdec) ⟨_, hph_upd s_in masks errs j, herr j⟩]⟩
  | succ depth =>
    have hne : depth + 1 ≠ 0 := Nat.succ_ne_zero depth
    have hzero := toOuterMeasure_tfheEvalKey_secret_bind_le
      (α_mask := Fin (arity (depth + 1)) → Fin n → ZMod q) (α_in := Fin (arity (depth + 1)) → ℤ)
      b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
      (PMF.piFin (Function.update inErrLaw i₀ ((inErrLaw i₀).map (· + shift))))
      bkErrLaw kskErrLaw {s | ¬ BitString.weight s ≤ W}
      {e | ¬ ∀ i, |e i - (if i = i₀ then shift else 0)| ≤ (B_in : ℤ)} 0 0 0 0 {false}
      (fun s_in _ masks errs ek => pure (decide (∃ i, tfheBitonicDecode d q n S s_in
        (tfheBitonicSort b_g b_ks S B r ek.bk ek.ksk (depth + 1) ascending
          (fun k => lweEncrypt (binarySecret q s_in) (masks k)
            ((((S * ms k : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs k : ℤ) : ZMod q)) i) ≠
        sort id (depth + 1) ascending ms i)))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs_supp hne))
      (piFin_shift_bad_le_zero inErrLaw B_in i₀ shift hin_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hbk_supp hne))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp hne))
      fun s_in S_rlwe masks errs ek hs he hbk' hksk' => by
        have heq := tfheBitonicSort_good_succ (ascending := ascending)
          (cts := fun k => lweEncrypt (binarySecret q s_in) (masks k)
            ((((S * ms k : ℕ) : ℤ) * (q / (2 * d) : ℕ) + errs k : ℤ) : ZMod q))
          (hq_g hne) (hq_ks hne) (hS hne) (hd hne) (hmargin hne)
          (by simpa only [hne, ↓reduceIte] using hdec) hms' (not_not.mp hs) hbk' hksk'
          (fun i => ⟨_, hph_upd s_in masks errs i, not_not.mp he i⟩)
        rw [decide_eq_true ⟨j, by rwa [heq j]⟩]
        simp
    exact toOuterMeasure_false_le_zero_of_toNNReal (by
      simpa only [tfheBitonicSortErrorGame, add_zero] using hzero)

/-! ### 4. Non-Degenerate and Boundary Witnesses -/

private noncomputable def witCoin : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map fun b => if b then (1 : ℤ) else -1

private theorem witCoin_supp (e : ℤ) (he : e ∈ witCoin.support) : |e| ≤ (1 : ℕ) := by
  rw [witCoin, PMF.support_map] at he
  obtain ⟨b, _, rfl⟩ := he
  cases b <;> norm_num

private noncomputable def witSInLaw : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private theorem witSInLaw_supp (s : Fin 2 → Bool) (hs : s ∈ witSInLaw.support) :
    BitString.weight s ≤ 1 := by
  rw [witSInLaw, PMF.support_map] at hs
  obtain ⟨b, _, rfl⟩ := hs
  cases b <;> decide

private theorem wit_margin_bd :
    8 * 32 * max 1 (pbsNoiseBound 2 32 4 6 4 4 6 4) +
      2 * (5 * (3 - 1)) * ((2 ^ 24 - 1) % (2 * 32)) +
      (2 ^ 24 - 1) * (1 + 1) ≤ 2 * (2 ^ 24 - 1) * 2 := by
  dsimp only [pbsNoiseBound]
  norm_num

private theorem wit_swap_margin_bd :
    4 * 32 * (1 + max 1 (pbsNoiseBound 2 32 4 6 4 4 6 4)) +
      2 * (5 * (3 - 1)) * ((2 ^ 24 - 1) % (2 * 32)) +
      (2 ^ 24 - 1) * (1 + 1) ≤ 2 * (2 ^ 24 - 1) * 2 := by
  dsimp only [pbsNoiseBound]
  norm_num

private theorem wit_dec_bd :
    2 * (2 * 32) * pbsNoiseBound 2 32 4 6 4 4 6 4 +
      2 * (2 * 32 - 1) * ((2 ^ 24 - 1) % (2 * 32)) < 2 ^ 24 - 1 := by
  dsimp only [pbsNoiseBound]
  norm_num

private theorem wit_tail_lt_one :
    Real.toNNReal ((2 * 2 * 6 * 32 : ℝ) *
        (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
      Real.toNNReal ((32 * 6 : ℝ) *
        (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) < 1 := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpow : (4096 : ℝ) < Real.exp 12 := by
    have h12 : (2 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    rw [← Real.exp_natCast_mul] at h12
    norm_num at h12
    exact h12
  have hle : Real.exp 12 ≤ Real.exp (25 / 2) := Real.exp_le_exp.mpr (by norm_num)
  have hlt : (1920 : ℝ) * (2 * Real.exp (-(25 / 2))) < 1 := by
    rw [Real.exp_neg, show (1920 : ℝ) * (2 * (Real.exp (25 / 2))⁻¹) =
      3840 / Real.exp (25 / 2) by ring, div_lt_one (Real.exp_pos _)]
    linarith
  have hnn : ((2 * 2 * 6 * 32 : ℝ) * (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))))
      + ((32 * 6 : ℝ) * (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) < 1 := by
    have heq : -((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -(25 / 2) := by norm_num
    rw [heq]
    linarith
  have hcoe : ((Real.toNNReal ((2 * 2 * 6 * 32 : ℝ) *
        (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
      Real.toNNReal ((32 * 6 : ℝ) *
        (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) : ℝ≥0) : ℝ) < 1 := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    exact hnn
  exact_mod_cast hcoe

private theorem wit_coin_supp (b : Bool) : |if b then (1 : ℤ) else -1| ≤ ((4 : ℕ) : ℤ) := by
  cases b <;> norm_num

private def witQ : ℕ := 2 ^ 24 - 1

private instance : NeZero witQ := ⟨by decide⟩

private noncomputable def witBKLaw :
    PMF ((Fin 2 → Fin 6 → Negacyclic ℤ 32) × (Fin 2 → Fin 6 → Negacyclic ℤ 32)) :=
  bkErrLawOfCoeff (d := 32) (ℓ := 6) (n := 2)
    (fun b : Bool => if b then (1 : ℤ) else -1) (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def witKSLaw : PMF (Fin 32 → Fin 6 → ℤ) :=
  (Probability.PMF.pi (fun _ : Fin 32 × Fin 6 => PMF.uniformOfFintype Bool)).map
    fun ω j t => if ω (j, t) then (1 : ℤ) else -1

private theorem witBKLaw_supp (err : (Fin 2 → Fin 6 → Negacyclic ℤ 32) ×
    (Fin 2 → Fin 6 → Negacyclic ℤ 32)) (herr : err ∈ witBKLaw.support)
    (k : Fin 2) (j : Fin 6) (i : Fin 32) :
    |(err.1 k j).coeffs i| ≤ 4 ∧ |(err.2 k j).coeffs i| ≤ 4 := by
  rw [witBKLaw, bkErrLawOfCoeff, PMF.support_map] at herr
  obtain ⟨ω, _, rfl⟩ := herr
  exact ⟨by simpa only [coeffs_rgswErrPoly₀, Nat.cast_ofNat] using wit_coin_supp _,
    by simpa only [coeffs_rgswErrPoly₁, Nat.cast_ofNat] using wit_coin_supp _⟩

private theorem witKSLaw_supp (err : Fin 32 → Fin 6 → ℤ) (herr : err ∈ witKSLaw.support)
    (j : Fin 32) (t : Fin 6) : |err j t| ≤ ((4 : ℕ) : ℤ) := by
  rw [witKSLaw, PMF.support_map] at herr
  obtain ⟨ω, _, rfl⟩ := herr
  exact wit_coin_supp _

-- W1: Non-degenerate `tfheCompareSwapErrorGame` at `n = 2, d = 32, q = 2 ^ 24 - 1, S = 5, B = 3,
-- r = 2, a = 2, b = 0` with random weight-1 binary secret and fair `±1` coin noise: proves strict
-- `< 1` sub-Gaussian failure bound and exact `= 1` failure under shifting `a = 2` to `a' = 1`.
private example (sRLWELaw : PMF (Negacyclic (ZMod witQ) 32)) :
    let shift : ℤ := (((5 * 1 : ℕ) : ℤ) - ((5 * 2 : ℕ) : ℤ)) * (witQ / (2 * 32) : ℕ)
    (tfheCompareSwapErrorGame (q := witQ) 4 4 5 3 2 witSInLaw sRLWELaw witCoin witCoin
        witBKLaw witKSLaw 2 0).succProbability < 1 ∧
      (tfheCompareSwapErrorGame (q := witQ) 4 4 5 3 2 witSInLaw sRLWELaw
        (witCoin.map (· + shift)) witCoin witBKLaw witKSLaw 2 0).succProbability = 1 := by
  intro shift
  have hlt := succProbability_tfheCompareSwapErrorGame_le_of_subgaussian
    (d := 32) (q := witQ) (ℓ := 6) (ℓ_ks := 6) (n := 2)
    4 4 4 4 5 3 2 1 1 witSInLaw sRLWELaw witCoin witCoin
    _ _ 1 _ _ 1 (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    2 0 (by decide) (by decide) (by norm_num [witQ]) (by norm_num [witQ]) (by omega) (by omega)
    wit_swap_margin_bd wit_dec_bd 0 0 0
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witSInLaw_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoin_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoin_supp)
  have h1 := succProbability_tfheCompareSwapErrorGame_shift_eq_one
    (d := 32) (q := witQ) (ℓ := 6) (ℓ_ks := 6) (n := 2)
    4 4 4 4 5 3 2 1 1 witSInLaw sRLWELaw witCoin witCoin witBKLaw witKSLaw
    2 1 0 (by decide) (by decide) (by decide) (by norm_num [witQ]) (by norm_num [witQ])
    (by omega) (by omega) wit_swap_margin_bd wit_dec_bd witSInLaw_supp witCoin_supp witCoin_supp
    witBKLaw_supp witKSLaw_supp
  exact ⟨hlt.trans_lt (by
      simpa only [zero_add, NNReal.coe_one, Nat.cast_ofNat, Nat.cast_one] using wit_tail_lt_one),
    h1⟩

-- W2: Non-degenerate `tfheBitonicSortErrorGame` at `depth = 2` (`![2, 0, 2, 1]`, ascending,
-- `n = 2, d = 32, q = 2 ^ 24 - 1`): proves strict `< 1` sub-Gaussian bound and exact `= 1` failure
-- under shifting slot `i₀ = 2` from `2` to `1`.
private example (sRLWELaw : PMF (Negacyclic (ZMod witQ) 32)) :
    let ms : Fin (arity 2) → ℕ := ![2, 0, 2, 1]
    let i₀ : Fin (arity 2) := ⟨2, by decide⟩
    let shift : ℤ := (((5 * 1 : ℕ) : ℤ) - ((5 * ms i₀ : ℕ) : ℤ)) * (witQ / (2 * 32) : ℕ)
    (tfheBitonicSortErrorGame (q := witQ) 4 4 5 3 2 2 true ms witSInLaw sRLWELaw
        (fun _ => witCoin) witBKLaw witKSLaw).succProbability < 1 ∧
      (tfheBitonicSortErrorGame (q := witQ) 4 4 5 3 2 2 true ms witSInLaw sRLWELaw
        (Function.update (fun _ : Fin (arity 2) => witCoin) i₀ (witCoin.map (· + shift)))
        witBKLaw witKSLaw).succProbability = 1 := by
  intro ms i₀ shift
  have hms : ∀ i, ms i < 3 := fun i => by fin_cases i <;> decide
  have hlt := succProbability_tfheBitonicSortErrorGame_le_of_subgaussian
    (d := 32) (q := witQ) (ℓ := 6) (ℓ_ks := 6) (n := 2)
    4 4 4 4 5 3 2 1 1 2 true ms hms witSInLaw sRLWELaw (fun _ => witCoin)
    _ _ 1 _ _ 1 (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun _ => by norm_num [witQ]) (fun _ => by norm_num [witQ]) (fun _ => by omega)
    (fun _ => by omega) (fun _ => wit_margin_bd) wit_dec_bd 0 (fun _ => 0)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witSInLaw_supp)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoin_supp)
  have h1 := succProbability_tfheBitonicSortErrorGame_shift_eq_one
    (d := 32) (q := witQ) (ℓ := 6) (ℓ_ks := 6) (n := 2)
    4 4 4 4 5 3 2 1 1 2 true ms i₀ (fun i _ => hms i) 1 (by decide) (by decide)
    witSInLaw sRLWELaw (fun _ => witCoin) witBKLaw witKSLaw
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun _ => by norm_num [witQ]) (fun _ => by norm_num [witQ]) (fun _ => by omega)
    (fun _ => by omega) (fun _ => wit_margin_bd) wit_dec_bd (fun _ => witSInLaw_supp)
    (fun _ => witCoin_supp) (fun _ => witBKLaw_supp) (fun _ => witKSLaw_supp)
  exact ⟨hlt.trans_lt (by
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_const_zero, zero_add,
        NNReal.coe_one, Nat.cast_ofNat, Nat.cast_one] using wit_tail_lt_one),
    h1⟩

-- W3: `depth = 0` boundary universally quantified over arbitrary `sRLWELaw`, `bkErrLaw`,
-- `kskErrLaw` with zero gadget lengths (`ℓ = ℓ_ks = 0`, no modulus coverage): exact `= 0`, exact
-- `= 1` shift failure (`2 → 0`), and `(B = 1, S = 0)` boundary (incl. `shift_eq_one` `1 → 0`).
private example
    (sRLWELaw : PMF (Negacyclic (ZMod witQ) 32))
    (bkErrLaw : PMF ((Fin 2 → Fin 0 → Negacyclic ℤ 32) × (Fin 2 → Fin 0 → Negacyclic ℤ 32)))
    (kskErrLaw : PMF (Fin 32 → Fin 0 → ℤ)) :
    let shift : ℤ := (((5 * 0 : ℕ) : ℤ) - ((5 * 2 : ℕ) : ℤ)) * (witQ / (2 * 32) : ℕ)
    (tfheBitonicSortErrorGame (q := witQ) 0 0 5 3 0 0 true ![2] witSInLaw sRLWELaw
        (fun _ => witCoin) bkErrLaw kskErrLaw).succProbability = 0 ∧
      (tfheBitonicSortErrorGame (q := witQ) 0 0 5 3 0 0 true ![2] witSInLaw sRLWELaw
        (Function.update (fun _ : Fin (arity 0) => witCoin) ⟨0, by decide⟩
          (witCoin.map (· + shift))) bkErrLaw kskErrLaw).succProbability = 1 ∧
      (tfheBitonicSortErrorGame (q := witQ) 0 0 0 1 0 0 true ![0] witSInLaw sRLWELaw
        (fun _ => witCoin) bkErrLaw kskErrLaw).succProbability = 0 ∧
      (tfheBitonicSortErrorGame (q := witQ) 0 0 0 1 0 0 true ![1] witSInLaw sRLWELaw
        (Function.update (fun _ : Fin (arity 0) => witCoin) ⟨0, by decide⟩
          (witCoin.map (· + ((((0 * 0 : ℕ) : ℤ) - ((0 * 1 : ℕ) : ℤ)) *
            (witQ / (2 * 32) : ℕ)))))
        bkErrLaw kskErrLaw).succProbability = 1 := by
  intro shift
  have hms2 : ∀ i : Fin (arity 0), (![2] : Fin (arity 0) → ℕ) i < 3 := fun i => by
    fin_cases i
    decide
  have hms0 : ∀ i : Fin (arity 0), (![0] : Fin (arity 0) → ℕ) i < 1 := fun i => by
    fin_cases i
    decide
  have h0 := succProbability_tfheBitonicSortErrorGame_le
    (d := 32) (q := witQ) (ℓ := 0) (ℓ_ks := 0) (n := 2)
    0 0 0 0 5 3 0 1 9 0 true ![2] hms2
    witSInLaw sRLWELaw (fun _ => witCoin) bkErrLaw kskErrLaw
    (fun _ _ => by omega) (fun _ => by omega) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) (by norm_num [witQ])
    0 (fun _ => 0) 0 0 (fun h => absurd rfl h)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoin_supp)
    (fun h => absurd rfl h) (fun h => absurd rfl h)
  have h1 := succProbability_tfheBitonicSortErrorGame_shift_eq_one
    (d := 32) (q := witQ) (ℓ := 0) (ℓ_ks := 0) (n := 2)
    0 0 0 0 5 3 0 1 9 0 true ![2] ⟨0, by decide⟩ (fun i _ => hms2 i) 0 (by decide) (by decide)
    witSInLaw sRLWELaw (fun _ => witCoin) bkErrLaw kskErrLaw
    (fun _ _ => by omega) (fun _ => by omega) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) (by norm_num [witQ])
    (fun h => absurd rfl h) (fun _ => witCoin_supp) (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hB1 := succProbability_tfheBitonicSortErrorGame_le
    (d := 32) (q := witQ) (ℓ := 0) (ℓ_ks := 0) (n := 2)
    0 0 0 0 0 1 0 1 9 0 true ![0] hms0
    witSInLaw sRLWELaw (fun _ => witCoin) bkErrLaw kskErrLaw
    (fun _ h => absurd h (by decide)) (fun _ => by omega) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (by norm_num [witQ])
    0 (fun _ => 0) 0 0 (fun h => absurd rfl h)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoin_supp)
    (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hB1s := succProbability_tfheBitonicSortErrorGame_shift_eq_one
    (d := 32) (q := witQ) (ℓ := 0) (ℓ_ks := 0) (n := 2)
    0 0 0 0 0 1 0 1 9 0 true ![1] ⟨0, by decide⟩
    (fun i hi => by
      fin_cases i
      exact absurd rfl hi)
    0 (by decide) (by decide) witSInLaw sRLWELaw (fun _ => witCoin) bkErrLaw kskErrLaw
    (fun _ h => absurd h (by decide)) (fun _ => by omega) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (by norm_num [witQ])
    (fun h => absurd rfl h) (fun _ => witCoin_supp) (fun h => absurd rfl h) (fun h => absurd rfl h)
  exact ⟨le_antisymm (by simpa only [Finset.sum_const_zero, ↓reduceIte, add_zero] using h0)
      zero_le,
    h1,
    le_antisymm (by simpa only [Finset.sum_const_zero, ↓reduceIte, add_zero] using hB1)
      zero_le,
    hB1s⟩

-- W4: `n = 0` boundary on `tfheBitonicSortErrorGame` (`depth = 1`, descending `![0, 2]`, empty
-- bootstrapping key `Fin 0 → ...`) with exact `= 0` decoding error under `witCoin`.
private example
    (sRLWELaw : PMF (Negacyclic (ZMod witQ) 32))
    (bkErrLaw : PMF ((Fin 0 → Fin 6 → Negacyclic ℤ 32) × (Fin 0 → Fin 6 → Negacyclic ℤ 32))) :
    (tfheBitonicSortErrorGame (q := witQ) 4 4 5 3 2 1 false ![0, 2] (PMF.pure Fin.elim0)
        sRLWELaw (fun _ => witCoin) bkErrLaw witKSLaw).succProbability = 0 := by
  have hle := succProbability_tfheBitonicSortErrorGame_le
    (d := 32) (q := witQ) (ℓ := 6) (ℓ_ks := 6) (n := 0)
    4 4 0 4 5 3 2 1 0 1 false ![0, 2] (fun i => by fin_cases i <;> decide)
    (PMF.pure Fin.elim0) sRLWELaw (fun _ => witCoin) bkErrLaw witKSLaw
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun _ => by norm_num [witQ]) (fun _ => by norm_num [witQ]) (fun _ => by omega)
    (fun _ => by omega)
    (fun _ => by
      dsimp only [pbsNoiseBound, witQ]
      norm_num)
    (by
      dsimp only [pbsNoiseBound, witQ]
      norm_num)
    0 (fun _ => 0) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun s hs => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hs
      subst hs
      decide)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witCoin_supp)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ _ k => Fin.elim0 k)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witKSLaw_supp)
  exact le_antisymm (by simpa only [Finset.sum_const_zero, Nat.succ_ne_zero, ↓reduceIte,
    add_zero] using hle) zero_le

end Cslib.Crypto.RLWE.TFHE
