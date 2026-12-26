/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.MultiBitPBS
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID.Fintype
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Tails for Multi-Bit TFHE PBS

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.MultiBitPBS` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise`, defining the probabilistic decoding-error
game, secret-bound-free tail-union bound, independent sub-Gaussian specialization, and exact `= 1`
half-modulus shift sharpness for multi-bit TFHE programmable bootstrapping (`multiBitPBS`)
(background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [Hoeffding1963],
[Vershynin2018]):

1. **Multi-bit bootstrapping-key law and decoding-error game** (`multiBitBootKeyLaw`,
   `multiBitPBSDecodeErrorGame`): draws `bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ` via
   `Probability.PMF.piFin` and `Probability.PMF.piFintype`, encrypting each group's one-hot
   indicator `if BitString.block s_in g = v then 1 else 0` under uniform masks and independent
   per-entry error laws; draws `ksk` via `lweKskLaw`, encrypts `m.val * (q / (2 * d)) + e_in`,
   runs `multiBitPBS`, and checks whether `ZMod.modulusSwitch p` fails to recover `outMsg`.
2. **Secret-bound-free union bound and sub-Gaussian specialization**
   (`succProbability_multiBitPBSDecodeErrorGame_le`,
   `succProbability_multiBitPBSDecodeErrorGame_le_of_subgaussian`): sums the `k * 2 ^ β` RGSW
   bootstrapping-key entry tails (`2 * ℓ * d` coefficients each), `d * ℓ_ks` LWE key-switching-key
   tails, and `1` input-error tail, using the worst-case weight `k * β` so no secret-key tail is
   needed. At `k = 0`, the bootstrapping-key sum is empty and no `b_g`/`ℓ`/`B_rgsw` tail charge
   enters.
3. **Exact `= 1` half-modulus shift sharpness**
   (`succProbability_multiBitPBSDecodeErrorGame_halfModulus_eq_one`): shifting any
   `B_in`-supported input error law by `⌊q / 2⌋` moves the phase to `m + d` (within the exact
   `exists_halfModulus_scaled_le` rounding slack), forcing decoding failure with probability `1`
   whenever `outMsg ≠ -outMsg` and the LUT is flat on the shifted window.

## Scope

* All upper bounds feed the deterministic worst-case guarantees of `phase_multiBitPBS` /
  `multiBitPBS_decode_correct`: randomness across `a_in`, `e_in`, each `(g, v)` bootstrapping-key
  entry, and `ksk` is independent conditional on `(s_in, S)`. No variance-based bound for
  multi-bit blind rotation is proved here.
* **Zero-proxy convention.** `succProbability_multiBitPBSDecodeErrorGame_le_of_subgaussian`
  imposes no positivity premise on `(σ_rgsw, σ_lweks, σ_in : ℝ≥0)`: at `σ = 0`, Lean's division
  gives `-t ^ 2 / 0 = 0`, reducing each per-coordinate tail to the trivial bound `2 * exp 0 = 2`.
* Reuses `lweKskLaw`, `lweEncrypt`, `toOuterMeasure_lweKskLaw_bind_le`,
  `exists_halfModulus_scaled_le`, and `modulusSwitch_neg_scaled_add_eq` from
  `CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise`, `RGSWCoeffIdx` / `rgswErrPoly₀` /
  `rgswErrPoly₁` from `CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance`,
  `kskErrLaw_tail_subgaussian_le` from
  `CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian`, `toOuterMeasure_bind_tail_le` and
  `toOuterMeasure_bad_le_zero_of_supp` from
  `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise`, and
  `Probability.PMF.toOuterMeasure_piFin_exists_le` from `CslibFrontier.Probability.IID.Event`
  directly.
* All `Game` definitions are `noncomputable`. Computational hardness assumptions, circular security,
  and runtime certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.multiBitBootKeyLaw`: independent `piFin`/`piFintype` distribution over
  one-hot indicator multi-bit TFHE bootstrapping keys.
* `Cslib.Crypto.RLWE.TFHE.multiBitPBSDecodeErrorGame`: probabilistic decoding-error game for
  `multiBitPBS`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_multiBitPBSDecodeErrorGame_le`: secret-bound-free tail
  union bound on `multiBitPBSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_multiBitPBSDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian specialization across all `k * 2 ^ β` RGSW entries, `ksk`, and `e_in`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_multiBitPBSDecodeErrorGame_halfModulus_eq_one`: exact
  `= 1` failure probability when a `B_in`-supported input error law is shifted by `⌊q / 2⌋`.

## References

Background references only; these entries cover TFHE bootstrapping, GSW/RGSW external products,
and sub-Gaussian tails rather than the `2 ^ β` one-hot indicator-key variant analyzed here.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Multi-Bit Bootstrapping-Key Law and Decoding-Error Game -/

/-- Independent `piFin`/`piFintype` sampling distribution over one-hot indicator multi-bit TFHE
bootstrapping keys matching `IsMultiBitBootKey`: for each group `g : Fin k` and pattern
`v : Fin β → Bool`, draws fresh uniform masks and an error pair from `bkErrLaw g v`, encrypting
`if BitString.block s_in g = v then 1 else 0` under RLWE secret `S`. -/
@[expose] noncomputable def multiBitBootKeyLaw {d q ℓ k β : ℕ} [NeZero q] (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k * β) → Bool)
    (bkErrLaw : Fin k → (Fin β → Bool) →
      PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d))) :
    PMF (Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ) :=
  Probability.PMF.piFin fun g =>
    Probability.PMF.piFintype fun v => do
      let a₀ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
      let a₁ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
      let err ← bkErrLaw g v
      pure (rgswEncrypt b_g S (if BitString.block s_in g = v then 1 else 0) a₀ a₁ err.1 err.2)

/-- Probabilistic decoding-error game for `multiBitPBS`: samples `(s_in, S)`, uniform LWE mask
`a_in`, input error `e_in`, indicator bootstrapping key `bk` from `multiBitBootKeyLaw`, and
key-switching key `ksk` from `lweKskLaw`; encrypts `m.val * (q / (2 * d)) + e_in`, runs
`multiBitPBS`, and returns `true` iff `ZMod.modulusSwitch p` fails to decode `outMsg`. -/
@[expose] noncomputable def multiBitPBSDecodeErrorGame {d q ℓ ℓ_ks k β p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin (k * β) → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : Fin k → (Fin β → Bool) →
      PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin (k * β) → ZMod q)
  let e_in ← inErrLaw
  let bk ← multiBitBootKeyLaw b_g S s_in bkErrLaw
  let ksk ← lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in)
  let ct_out := multiBitPBS b_g b_ks bk ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

/-! ### 2. Tail-Peeling Helpers and Main Theorems -/

private theorem multiBitPBSDecodeErrorGame_toOuterMeasure_le {d q ℓ ℓ_ks k β p : ℕ}
    [NeZero d] [NeZero q] {b_g b_ks B_rgsw B_lweks : ℕ}
    {sInLaw : PMF (Fin (k * β) → Bool)} {sRLWELaw : PMF (Negacyclic (ZMod q) d)}
    {inErrLaw : PMF ℤ}
    {bkErrLaw : Fin k → (Fin β → Bool) →
      PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d))}
    {kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)}
    {f : ZMod (2 * d) → ZMod q} {m : ZMod (2 * d)} {outMsg : ZMod p}
    {badIn : Set ℤ} {δ_in δ_ksk : ℝ≥0} {δ_bk : Fin k → (Fin β → Bool) → ℝ≥0} {ev : Set Bool}
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : ∀ g v, (bkErrLaw g v).toOuterMeasure
      {err | ¬ ∀ j i, |(err.1 j).coeffs i| ≤ B_rgsw ∧ |(err.2 j).coeffs i| ≤ B_rgsw} ≤ δ_bk g v)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_in e_in bk ksk, e_in ∉ badIn →
      (∃ e₀ e₁ : Fin k → (Fin β → Bool) → Fin ℓ → Negacyclic ℤ d,
        IsMultiBitBootKey b_g S s_in bk e₀ e₁ ∧
        (∀ g v j i, |(e₀ g v j).coeffs i| ≤ B_rgsw) ∧
        (∀ g v j i, |(e₁ g v j).coeffs i| ≤ B_rgsw)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_lweks) →
      decide (ZMod.modulusSwitch p
        ((multiBitPBS b_g b_ks bk ksk f
          (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))).phase
          (binarySecret q s_in)) ≠ outMsg) ∉ ev) :
    ((multiBitPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
      outMsg).toOuterMeasure ev) ≤ ((δ_in + (∑ g, ∑ v, δ_bk g v) + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  simp only [multiBitPBSDecodeErrorGame, multiBitBootKeyLaw, pmf_norm]
  refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in =>
    PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_in => ?_
  rw [add_assoc]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ (fun e => e ∉ badIn) ev
    (by simpa only [not_not, Set.ofPred_mem_eq] using hin) fun e_in he_in => ?_
  let goodEntry (g : Fin k) (v : Fin β → Bool) (c : RGSWCiphertext d q ℓ) : Prop :=
    ∃ e₀ e₁ : Fin ℓ → Negacyclic ℤ d,
      IsRGSW b_g S (if BitString.block s_in g = v then 1 else 0) c e₀ e₁ ∧
      (∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) ∧ (∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
  have hentry (g : Fin k) (v : Fin β → Bool) :
      ((PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₀ =>
        (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₁ =>
        (bkErrLaw g v).bind fun err => PMF.pure
          (rgswEncrypt b_g S (if BitString.block s_in g = v then 1 else 0) a₀ a₁ err.1 err.2)
        ).toOuterMeasure {c | ¬ goodEntry g v c} ≤ δ_bk g v :=
    PMF.toOuterMeasure_bind_le _ _ _ fun a₀ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁ => by
        rw [show ((bkErrLaw g v).bind fun err => PMF.pure
              (rgswEncrypt b_g S (if BitString.block s_in g = v then 1 else 0) a₀ a₁ err.1 err.2)) =
            (bkErrLaw g v).map fun err =>
              rgswEncrypt b_g S (if BitString.block s_in g = v then 1 else 0) a₀ a₁ err.1 err.2
          from PMF.bind_pure_comp _ _, PMF.toOuterMeasure_map_apply]
        refine le_trans ?_ (hbk g v)
        apply (bkErrLaw g v).toOuterMeasure.mono
        intro err herr hall
        exact herr ⟨err.1, err.2, isRGSW_rgswEncrypt _ _ _ a₀ a₁ _ _,
          fun j i => (hall j i).1, fun j i => (hall j i).2⟩
  refine ThresholdFHE.toOuterMeasure_bind_tail_le _ _ (fun bk => ∀ g v, goodEntry g v (bk g v))
    ev ?_ fun bk hbk_all => ?_
  · refine ((Probability.PMF.piFin _).toOuterMeasure.mono fun _ h => not_forall.mp h).trans
      ((Probability.PMF.toOuterMeasure_piFin_exists_le _
        fun g => {bkg : (Fin β → Bool) → RGSWCiphertext d q ℓ |
          ¬ ∀ v, goodEntry g v (bkg v)}).trans ?_)
    push_cast
    refine Finset.sum_le_sum fun g _ => ?_
    let σ : Fin (Fintype.card (Fin β → Bool)) ≃ (Fin β → Bool) :=
      (Fintype.equivFin (Fin β → Bool)).symm
    rw [Probability.PMF.piFintype_eq_map_piFin _ σ, PMF.toOuterMeasure_map_apply]
    refine ((Probability.PMF.piFin _).toOuterMeasure.mono (s₂ := {w | ∃ i, w i ∈
      {c : RGSWCiphertext d q ℓ | ¬ goodEntry g (σ i) c}}) fun _ hw =>
      let ⟨v, hv⟩ := not_forall.mp hw
      ⟨σ.symm v, by simpa only [Set.mem_ofPred_eq, Equiv.apply_symm_apply] using hv⟩).trans
      ((Probability.PMF.toOuterMeasure_piFin_exists_le _
        fun i => {c : RGSWCiphertext d q ℓ | ¬ goodEntry g (σ i) c}).trans ?_)
    rw [← Fintype.sum_equiv σ (fun i => (δ_bk g (σ i) : ℝ≥0∞)) (fun v => (δ_bk g v : ℝ≥0∞))
      (fun _ => rfl)]
    exact Finset.sum_le_sum fun i _ => hentry g (σ i)
  · refine toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (binarySecret q s_in) S.coeffs kskErrLaw
      δ_ksk ev _ hksk fun ksk hksk_ex => ?_
    choose e₀ e₁ hrgsw he₀ he₁ using hbk_all
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hgood s_in S a_in e_in bk ksk he_in ⟨e₀, e₁, hrgsw, he₀, he₁⟩ hksk_ex,
      ↓reduceIte, le_rfl]

/-- Secret-bound-free tail union bound for `multiBitPBSDecodeErrorGame`: decoding failure
probability is at most `δ_in + ∑ g, ∑ v, δ_bk g v + δ_ksk`. Uses worst-case weight `k * β` so no
secret-key tail is needed; at `k = 0`, the bootstrapping-key sum is empty and `hq_g` is vacuous. -/
theorem succProbability_multiBitPBSDecodeErrorGame_le {d q ℓ ℓ_ks k β p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin (k * β) → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : Fin k → (Fin β → Bool) →
      PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + ((k * β : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (δ_in δ_ksk : ℝ≥0) (δ_bk : Fin k → (Fin β → Bool) → ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : ∀ g v, (bkErrLaw g v).toOuterMeasure
      {err | ¬ ∀ j i, |(err.1 j).coeffs i| ≤ B_rgsw ∧ |(err.2 j).coeffs i| ≤ B_rgsw} ≤ δ_bk g v)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (multiBitPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
      outMsg).succProbability ≤ δ_in + (∑ g, ∑ v, δ_bk g v) + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine multiBitPBSDecodeErrorGame_toOuterMeasure_le hin hbk hksk
    fun s_in S a_in e_in bk ksk he_in ⟨e₀, e₁, hbk_ok, he₀, he₁⟩ ⟨e_ksk, hksk_ok, he_ksk⟩ => ?_
  have hE : |(e_in : ℚ)| ≤ (B_in : ℚ) := by exact_mod_cast not_not.mp he_in
  have hwt : (BitString.weight s_in : ℚ) ≤ ((k * β : ℕ) : ℚ) := by
    exact_mod_cast BitString.weight_le_length s_in
  have hdec := multiBitPBS_decode_correct b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁
    hbk_ok he₀ he₁ ksk e_ksk hksk_ok he_ksk f hf
    (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in)) m
    ((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in)
    ((2 * d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q) outMsg
    (phase_lweEncrypt _ _ _)
    ((by
      have h := abs_scaled_div_sub_le (q := q) (p := 2 * d) m.val e_in
      push_cast at h ⊢
      exact h :
        |(2 * d : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ℚ) - (m.val : ℚ)| ≤
          (2 * d : ℚ) / q * |(e_in : ℚ)| + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q).trans
      (by gcongr))
    (fun δ hδ => htol δ (hδ.trans (by gcongr))) hfm hbudget
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Independent sub-Gaussian specialization of `succProbability_multiBitPBSDecodeErrorGame_le`:
draws every coefficient of all `k * 2 ^ β` RGSW bootstrapping-key entries, all `d * ℓ_ks` LWE
key-switching-key entries, and the input error independently from sub-Gaussian laws with variance
proxies `(σ_rgsw ^ 2, σ_lweks ^ 2, σ_in ^ 2)` (no positivity assumptions on the proxies). -/
theorem succProbability_multiBitPBSDecodeErrorGame_le_of_subgaussian {d q ℓ ℓ_ks k β p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] {Ω_bk Ω_ks Ω_in : Type*}
    [Finite Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin (k * β) → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (val_in : Ω_in → ℤ) (μ_in : PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin k → (Fin β → Bool) → RGSWCoeffIdx d ℓ → PMF Ω_bk)
    (σ_rgsw : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_lweks : ℝ≥0)
    (hsub_in : HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) μ_in.toMeasure)
    (hsub_bk : ∀ g v idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_rgsw ^ 2) (μ_bk g v idx).toMeasure)
    (hsub_ks : ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_lweks ^ 2) (μ_ks jr).toMeasure)
    (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + ((k * β : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    (multiBitPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw (μ_in.map val_in)
      (fun g v => (Probability.PMF.pi (μ_bk g v)).map fun ω =>
        (rgswErrPoly₀ val_bk ω, rgswErrPoly₁ val_bk ω))
      ((Probability.PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      f m outMsg).succProbability ≤
      Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
      Real.toNNReal (((k * 2 ^ β * 2 * ℓ * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rgsw : ℝ) ^ 2)))) +
      Real.toNNReal ((d * ℓ_ks : ℝ) *
        (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_lweks : ℝ) ^ 2)))) := by
  let δ_e : ℝ≥0 :=
    Real.toNNReal ((2 * ℓ * d : ℝ) *
      (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rgsw : ℝ) ^ 2))))
  have hbk_eq : (∑ _g : Fin k, ∑ _v : Fin β → Bool, δ_e) =
      Real.toNNReal (((k * 2 ^ β * 2 * ℓ * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rgsw : ℝ) ^ 2)))) := by
    refine NNReal.eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, δ_e]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [← hbk_eq]
  refine succProbability_multiBitPBSDecodeErrorGame_le b_g b_ks B_in B_rgsw B_lweks sInLaw
    sRLWELaw _ _ _ hq_g hq_ks f hf m outMsg hfm hbudget htol _ _ (fun _ _ => δ_e) ?_
    (fun g v => ?_) (kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_lweks B_lweks hsub_ks)
  · rw [PMF.toOuterMeasure_map_apply,
      ← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : val_in ⁻¹' {e : ℤ | ¬ |e| ≤ (B_in : ℤ)} ⊆
        {x | ((B_in + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|} := fun x hx => by
      exact_mod_cast (show (B_in : ℤ) + 1 ≤ |val_in x| by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hx
        omega)
    exact (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hsub)).trans
      (by
        simpa only [NNReal.coe_pow] using
          Probability.PMF.toOuterMeasure_abs_ge_toReal_le μ_in (fun x => (val_in x : ℝ))
            (σ_in ^ 2) (Nat.cast_nonneg (B_in + 1)) hsub_in)
  · refine (Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian (μ_bk g v) val_bk σ_rgsw
      B_rgsw (hsub_bk g v) _ _ fun ω hω hall =>
        absurd (fun j i => ⟨hall ⟨false, j, i⟩, hall ⟨true, j, i⟩⟩) hω).trans_eq ?_
    simp only [card_rgswCoeffIdx, δ_e]
    push_cast
    ring_nf

/-- Exact `= 1` half-modulus shift sharpness for `multiBitPBSDecodeErrorGame`: shifting any
`B_in`-supported input error law by `⌊q / 2⌋` lands within the `exists_halfModulus_scaled_le`
slack of `m + d`, forcing decoding failure with probability `1` whenever `outMsg ≠ -outMsg` and
`f` is flat on the shifted window. -/
theorem succProbability_multiBitPBSDecodeErrorGame_halfModulus_eq_one {d q ℓ ℓ_ks k β p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin (k * β) → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF ℤ)
    (bkErrLaw : Fin k → (Fin β → Bool) →
      PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (herr_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ g v err, err ∈ (bkErrLaw g v).support →
      ∀ j i, |(err.1 j).coeffs i| ≤ B_rgsw ∧ |(err.2 j).coeffs i| ≤ B_rgsw)
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hbudget :
      2 * p * pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) +
          (d : ℚ) * ((q % 2 : ℕ) : ℚ)) / q + (1 + ((k * β : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    (multiBitPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw kskErrLaw f m
      outMsg).succProbability = 1 := by
  let : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (multiBitPBSDecodeErrorGame_toOuterMeasure_le
    (badIn := {e | ¬ ∃ e₀, |e₀| ≤ (B_in : ℤ) ∧ e = e₀ + ((q / 2 : ℕ) : ℤ)})
    (δ_in := 0) (δ_bk := fun _ _ => 0) (δ_ksk := 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact ⟨e₀, herr_supp e₀ he₀, rfl⟩)
    (fun g v => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hbk_supp g v))
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hksk_supp)
    fun s_in S a_in e_in bk ksk he_in ⟨e₀, e₁, hbk_ok, he₀, he₁⟩ ⟨e_ksk, hksk_ok, he_ksk⟩ => ?_
    ).trans_eq (by simp)
  obtain ⟨err₀, herr₀, rfl⟩ := not_not.mp he_in
  obtain ⟨μ_ms, e_out, _, hms_bd, hph, hbd⟩ := phase_multiBitPBS b_g b_ks B_rgsw B_lweks
    hq_g hq_ks S s_in bk e₀ e₁ hbk_ok he₀ he₁ ksk e_ksk hksk_ok he_ksk f hf
    (lweEncrypt (binarySecret q s_in) a_in
      ↑(↑m.val * ↑(q / (2 * d)) + (err₀ + ((q / 2 : ℕ) : ℤ))))
    ((m.val : ℤ) * (q / (2 * d) : ℕ) + (err₀ + ((q / 2 : ℕ) : ℤ))) (phase_lweEncrypt _ _ _)
  have hwrap := exists_halfModulus_scaled_le (q := q) m herr₀
  obtain ⟨δ, hδ, hμ⟩ := exists_offset_mod_eq (M := 2 * d) μ_ms (m + (d : ZMod (2 * d)))
    ((2 * d : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + (err₀ + ((q / 2 : ℕ) : ℤ)) : ℤ) : ℚ))
    _ ((1 + (BitString.weight s_in : ℚ)) / 2) hms_bd
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hwrap)
  have hwt : (BitString.weight s_in : ℚ) ≤ ((k * β : ℕ) : ℚ) := by
    exact_mod_cast BitString.weight_le_length s_in
  have hfl : f (m + (d : ZMod (2 * d)) + (δ : ZMod (2 * d))) = -f m := by
    rw [add_right_comm, hf, hflat δ (hδ.trans (by gcongr))]
  rw [hμ, hfl, hfm] at hph
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hph,
    modulusSwitch_neg_scaled_add_eq outMsg hbd hbudget]
  exact hne.symm

/-! ### 3. Concrete Non-Degenerate Witnesses -/

private def witSign (b : Bool) : ℤ := if b then 1 else -1

private theorem abs_witSign_le (b : Bool) : |witSign b| ≤ (1 : ℤ) := by
  cases b <;> decide

private noncomputable def witBitLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witSign

private theorem witBit_supp {e : ℤ} (h : e ∈ witBitLaw.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witSign_le b

private theorem constSignLUT_flat {d q r : ℕ} (m : ℕ) (hm : r ≤ m) (hmd : m + r ≤ d)
    (hr : 1 ≤ r) (B : ℚ) (hB : B < 1 / 2) {δ : ℤ}
    (hδ : |(δ : ℚ)| ≤ B + (r : ℚ) - 1 / 2) :
    constSignLUT d q ((q / 4 : ℕ) : ZMod q) ((m : ZMod (2 * d)) + (δ : ZMod (2 * d))) =
      constSignLUT d q ((q / 4 : ℕ) : ZMod q) (m : ZMod (2 * d)) := by
  have hlt : |(δ : ℚ)| < (r : ℕ) := by linarith
  have hk : |δ| < (r : ℤ) := by exact_mod_cast hlt
  have ⟨hl, hu⟩ := abs_lt.mp hk
  have hv : ((m : ZMod (2 * d)) + (δ : ZMod (2 * d))).val = ((m : ℤ) + δ).toNat := by
    have hcast : ((m : ZMod (2 * d)) + (δ : ZMod (2 * d))) =
        ((((m : ℤ) + δ).toNat : ℕ) : ZMod (2 * d)) := by
      rw [show ((((m : ℤ) + δ).toNat : ℕ) : ZMod (2 * d)) =
          ((((m : ℤ) + δ).toNat : ℤ) : ZMod (2 * d)) from (Int.cast_natCast _).symm,
        Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_natCast]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [constSignLUT, hv, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : m < 2 * d)]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

private theorem witSubgaussian_lt_one (k β d : ℕ) (hk : k * 2 ^ β * 2 * 8 * d + d * 8 ≤ 2048) :
    Real.toNNReal (2 * Real.exp (-((1 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) +
    Real.toNNReal (((k * 2 ^ β * 2 * 8 * d : ℕ) : ℝ) *
      (2 * Real.exp (-((100 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal ((d * 8 : ℝ) *
      (2 * Real.exp (-((100 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have he2 : (3 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (x := 2) (by norm_num)]
  have he5 : (16000 : ℝ) < Real.exp 5100.5 := by
    have h := Real.add_one_lt_exp (x := (2550.25 : ℝ)) (by norm_num)
    have hsq : Real.exp 5100.5 = Real.exp 2550.25 * Real.exp 2550.25 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity),
    show -((1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -2 by norm_num,
    show -((100 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -5100.5 by norm_num,
    Real.exp_neg, Real.exp_neg]
  have h1 : 2 * (Real.exp 2)⁻¹ < 2 / 3 := by
    rw [← div_eq_mul_inv]
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) he2
  have hc : ((k * 2 ^ β * 2 * 8 * d : ℕ) : ℝ) + (d : ℝ) * 8 ≤ 2048 := by exact_mod_cast hk
  have h2 : (((k * 2 ^ β * 2 * 8 * d : ℕ) : ℝ) + (d : ℝ) * 8) * (2 * (Real.exp 5100.5)⁻¹) <
      1 / 3 := by
    calc _ ≤ 2048 * (2 * (Real.exp 5100.5)⁻¹) := by gcongr
      _ = 4096 / Real.exp 5100.5 := by ring
      _ < 4096 / 16000 := div_lt_div_of_pos_left (by norm_num) (by norm_num) he5
      _ < 1 / 3 := by norm_num
  have hsum : ((k * 2 ^ β * 2 * 8 * d : ℕ) : ℝ) * (2 * (Real.exp 5100.5)⁻¹) +
      (d : ℝ) * 8 * (2 * (Real.exp 5100.5)⁻¹) =
      (((k * 2 ^ β * 2 * 8 * d : ℕ) : ℝ) + (d : ℝ) * 8) * (2 * (Real.exp 5100.5)⁻¹) := by ring
  linarith

-- W1 (`β = 2, k = 2, n = 4, d = 8, p = 4, q = 2 ^ 32`): multi-group active regime with non-zero
-- `S = 1` and distinct input blocks (`![true, false]` vs `![false, true]`), certifying BOTH `< 1`
-- sub-Gaussian tail bound (`1088` coords) and `= 1` half-modulus shift sharpness (noise budget
-- `13056000 < 2 ^ 32`).
private example :
    let q := 2 ^ 32
    let sIn : Fin (2 * 2) → Bool := ![true, false, false, true]
    let S : Negacyclic (ZMod q) 8 := 1
    let lut := constSignLUT 8 q ((q / 4 : ℕ) : ZMod q)
    let bkLaw : Fin 2 → (Fin 2 → Bool) →
        PMF ((Fin 8 → Negacyclic ℤ 8) × (Fin 8 → Negacyclic ℤ 8)) :=
      fun _ _ => (Probability.PMF.pi fun _ : RGSWCoeffIdx 8 8 => PMF.uniformOfFintype Bool).map
        fun ω => (rgswErrPoly₀ witSign ω, rgswErrPoly₁ witSign ω)
    let kskLaw : PMF (Fin 8 → Fin 8 → ℤ) :=
      (Probability.PMF.pi fun _ : Fin 8 × Fin 8 => PMF.uniformOfFintype Bool).map
        fun ω j r => witSign (ω (j, r))
    S ≠ 0 ∧ BitString.block sIn 0 ≠ BitString.block sIn 1 ∧
    (multiBitPBSDecodeErrorGame 4 4 (PMF.pure sIn) (PMF.pure S) witBitLaw bkLaw kskLaw
      lut 4 (1 : ZMod 4)).succProbability < 1 ∧
    (multiBitPBSDecodeErrorGame 4 4 (PMF.pure sIn) (PMF.pure S)
      (witBitLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkLaw kskLaw lut 4 (1 : ZMod 4)).succProbability
      = 1 := by
  intro q sIn S lut bkLaw kskLaw
  have hflat (B : ℚ) (hB : B ≤ 16 / (2 ^ 32 : ℚ)) (δ : ℤ)
      (hδ : |(δ : ℚ)| ≤ B + (1 + ((2 * 2 : ℕ) : ℚ)) / 2) :
      lut ((4 : ZMod 16) + (δ : ZMod 16)) = lut 4 :=
    constSignLUT_flat (r := 3) 4 (by omega) (by omega) (by omega) B (by linarith) (by linarith)
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine (succProbability_multiBitPBSDecodeErrorGame_le_of_subgaussian
      (d := 8) (q := q) (ℓ := 8) (ℓ_ks := 8) (k := 2) (β := 2) (p := 4)
      4 4 1 100 100 (PMF.pure sIn) (PMF.pure S) witSign (PMF.uniformOfFintype Bool) 1
      witSign (fun _ _ _ => PMF.uniformOfFintype Bool) 1
      witSign (fun _ => PMF.uniformOfFintype Bool) 1
      Probability.PMF.hasSubgaussianMGF_fairBoolCoin
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ => by norm_num [q]) (by norm_num [q])
      lut (isNegacyclicLUT_constSignLUT _) 4 1
      (by norm_num [lut, constSignLUT, q, show (4 : ZMod 16).val = 4 from rfl,
        show (1 : ZMod 4).val = 1 from rfl])
      (by norm_num [pbsNoiseBound, q])
      (hflat _ (by norm_num [q, show (4 : ZMod 16).val = 4 from rfl]))).trans_lt
      (witSubgaussian_lt_one 2 2 8 (by decide))
  · exact succProbability_multiBitPBSDecodeErrorGame_halfModulus_eq_one
      (d := 8) (q := q) (ℓ := 8) (ℓ_ks := 8) (k := 2) (β := 2) (p := 4)
      4 4 1 100 100 (PMF.pure sIn) (PMF.pure S) witBitLaw bkLaw kskLaw
      (fun _ => by norm_num [q]) (by norm_num [q]) (fun _ h => witBit_supp h)
      (fun _ _ _ h _ _ => by
        obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        exact ⟨(abs_witSign_le _).trans (by norm_num), (abs_witSign_le _).trans (by norm_num)⟩)
      (fun _ h _ _ => by
        obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        exact (abs_witSign_le _).trans (by norm_num))
      lut (isNegacyclicLUT_constSignLUT _) 4 1
      (by norm_num [lut, constSignLUT, q, show (4 : ZMod 16).val = 4 from rfl,
        show (1 : ZMod 4).val = 1 from rfl])
      (by decide) (by norm_num [pbsNoiseBound, q])
      (hflat _ (by norm_num [q, show (4 : ZMod 16).val = 4 from rfl]))

-- W2 (`β = 1, k = 2, n = 2, d = 4, p = 4, q = 2 ^ 32`): distinct multi-group regime with non-zero
-- `S = 1` and distinct input blocks (`![true]` vs `![false]`), certifying BOTH `< 1` sub-Gaussian
-- tail bound (`288` coords) and `= 1` half-modulus shift sharpness (noise budget
-- `3456000 < 2 ^ 32`).
private example :
    let q := 2 ^ 32
    let sIn : Fin (2 * 1) → Bool := ![true, false]
    let S : Negacyclic (ZMod q) 4 := 1
    let lut := constSignLUT 4 q ((q / 4 : ℕ) : ZMod q)
    let bkLaw : Fin 2 → (Fin 1 → Bool) →
        PMF ((Fin 8 → Negacyclic ℤ 4) × (Fin 8 → Negacyclic ℤ 4)) :=
      fun _ _ => (Probability.PMF.pi fun _ : RGSWCoeffIdx 4 8 => PMF.uniformOfFintype Bool).map
        fun ω => (rgswErrPoly₀ witSign ω, rgswErrPoly₁ witSign ω)
    let kskLaw : PMF (Fin 4 → Fin 8 → ℤ) :=
      (Probability.PMF.pi fun _ : Fin 4 × Fin 8 => PMF.uniformOfFintype Bool).map
        fun ω j r => witSign (ω (j, r))
    S ≠ 0 ∧ BitString.block sIn 0 ≠ BitString.block sIn 1 ∧
    (multiBitPBSDecodeErrorGame 4 4 (PMF.pure sIn) (PMF.pure S) witBitLaw bkLaw kskLaw
      lut 2 (1 : ZMod 4)).succProbability < 1 ∧
    (multiBitPBSDecodeErrorGame 4 4 (PMF.pure sIn) (PMF.pure S)
      (witBitLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkLaw kskLaw lut 2 (1 : ZMod 4)).succProbability
      = 1 := by
  intro q sIn S lut bkLaw kskLaw
  have hflat (B : ℚ) (hB : B ≤ 8 / (2 ^ 32 : ℚ)) (δ : ℤ)
      (hδ : |(δ : ℚ)| ≤ B + (1 + ((2 * 1 : ℕ) : ℚ)) / 2) :
      lut ((2 : ZMod 8) + (δ : ZMod 8)) = lut 2 :=
    constSignLUT_flat (r := 2) 2 (by omega) (by omega) (by omega) B (by linarith) (by linarith)
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine (succProbability_multiBitPBSDecodeErrorGame_le_of_subgaussian
      (d := 4) (q := q) (ℓ := 8) (ℓ_ks := 8) (k := 2) (β := 1) (p := 4)
      4 4 1 100 100 (PMF.pure sIn) (PMF.pure S) witSign (PMF.uniformOfFintype Bool) 1
      witSign (fun _ _ _ => PMF.uniformOfFintype Bool) 1
      witSign (fun _ => PMF.uniformOfFintype Bool) 1
      Probability.PMF.hasSubgaussianMGF_fairBoolCoin
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ => by norm_num [q]) (by norm_num [q])
      lut (isNegacyclicLUT_constSignLUT _) 2 1
      (by norm_num [lut, constSignLUT, q, show (2 : ZMod 8).val = 2 from rfl,
        show (1 : ZMod 4).val = 1 from rfl])
      (by norm_num [pbsNoiseBound, q])
      (hflat _ (by norm_num [q, show (2 : ZMod 8).val = 2 from rfl]))).trans_lt
      (witSubgaussian_lt_one 2 1 4 (by decide))
  · exact succProbability_multiBitPBSDecodeErrorGame_halfModulus_eq_one
      (d := 4) (q := q) (ℓ := 8) (ℓ_ks := 8) (k := 2) (β := 1) (p := 4)
      4 4 1 100 100 (PMF.pure sIn) (PMF.pure S) witBitLaw bkLaw kskLaw
      (fun _ => by norm_num [q]) (by norm_num [q]) (fun _ h => witBit_supp h)
      (fun _ _ _ h _ _ => by
        obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        exact ⟨(abs_witSign_le _).trans (by norm_num), (abs_witSign_le _).trans (by norm_num)⟩)
      (fun _ h _ _ => by
        obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        exact (abs_witSign_le _).trans (by norm_num))
      lut (isNegacyclicLUT_constSignLUT _) 2 1
      (by norm_num [lut, constSignLUT, q, show (2 : ZMod 8).val = 2 from rfl,
        show (1 : ZMod 4).val = 1 from rfl])
      (by decide) (by norm_num [pbsNoiseBound, q])
      (hflat _ (by norm_num [q, show (2 : ZMod 8).val = 2 from rfl]))

-- W3 (Boundaries): `k = 0` with universal `bkErrLaw` and `b_g = ℓ = B_rgsw = 0` (`δ_in + δ_ksk`
-- only), plus `p = 1` giving exact failure probability `0`.
private example {β : ℕ}
    (bkErrLaw : Fin 0 → (Fin β → Bool) →
      PMF ((Fin 0 → Negacyclic ℤ 4) × (Fin 0 → Negacyclic ℤ 4)))
    (kskErrLaw : PMF (Fin 4 → Fin 4 → ℤ)) :
    (multiBitPBSDecodeErrorGame 0 4 (PMF.pure (fun i => False.elim (by simpa using i.isLt)))
      (PMF.pure 0) (PMF.pure 0) bkErrLaw kskErrLaw
      (constSignLUT 4 (2 ^ 16) (((2 ^ 16) / 4 : ℕ) : ZMod (2 ^ 16))) 2
      (1 : ZMod 4)).succProbability ≤
      (kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (1 : ℤ)}).toNNReal ∧
    (multiBitPBSDecodeErrorGame (q := 2 ^ 16) 0 4
      (PMF.pure (fun i => False.elim (by simpa using i.isLt)))
      (PMF.pure 0) (PMF.pure 0) bkErrLaw kskErrLaw (fun _ => 0) 0 (0 : ZMod 1)).succProbability
      = 0 := by
  constructor
  · have h := succProbability_multiBitPBSDecodeErrorGame_le (d := 4) (q := 2 ^ 16) (ℓ := 0)
      (ℓ_ks := 4) (k := 0) (β := β) (p := 4) 0 4 0 0 1
      (PMF.pure (fun i => False.elim (by simpa using i.isLt))) (PMF.pure 0)
      (PMF.pure 0) bkErrLaw kskErrLaw (fun hk => (hk rfl).elim) (by norm_num)
      (constSignLUT 4 (2 ^ 16) (((2 ^ 16) / 4 : ℕ) : ZMod (2 ^ 16)))
      (isNegacyclicLUT_constSignLUT _)
      2 1
      (by norm_num [constSignLUT, show (2 : ZMod 8).val = 2 from rfl,
        show (1 : ZMod 4).val = 1 from rfl])
      (by norm_num [pbsNoiseBound])
      (fun δ hδ => by
        have hlt : |(δ : ℚ)| < 1 := by
          norm_num [show (2 : ZMod 8).val = 2 from rfl] at hδ
          linarith
        have h0 : δ = 0 := by
          have := abs_lt.mp (show |δ| < 1 by exact_mod_cast hlt)
          omega
        simp [h0])
      0 (kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (1 : ℤ)}).toNNReal (fun g => g.elim0)
      (by simp) (fun g => g.elim0)
      (by rw [ENNReal.coe_toNNReal (Probability.PMF.toOuterMeasure_ne_top _ _), Nat.cast_one])
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] using h
  · simp [Game.succProbability, multiBitPBSDecodeErrorGame, Subsingleton.elim _ (0 : ZMod 1)]

end Cslib.Crypto.RLWE.TFHE
