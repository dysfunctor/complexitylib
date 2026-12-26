/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.BatchedPBS
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.MultiValue
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith

/-!
# Multi-Value PBS Shift Sharpness and Linear-Combination Decoding-Error Games

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.MultiValue` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.BatchedPBS`, extending `mvPBSDecodeErrorGame` with
single-slot exact `= 1` odd-modulus half-modulus shift sharpness and formalizing the weighted
linear-combination decoding-error game `mvPBSLinCombDecodeErrorGame` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [Hoeffding1963], [Vershynin2018]):

1. **Single-slot multi-output overflow (`succProbability_mvPBSDecodeErrorGame_shift_eq_one`)**:
   proves that shifting any `B_in`-supported input error law by `⌊q / 2⌋` forces
   `mvPBSDecodeErrorGame` (from `TFHE.BatchedPBS`) to fail with probability `1` whenever a single
   slot `r₀ : Fin k` has `outMsgs r₀ ≠ -outMsgs r₀`, `p ∣ q`, and satisfies the negacyclicity,
   flatness, and simplified strict noise-budget hypotheses (with no hypotheses on slots `r ≠ r₀`).
2. **Linear-combination game (`mvPBSLinCombDecodeErrorGame`)**: samples `(s_in, S, a_in, e_in)`
   and joint `(bk, ksk)` via `tfheEvalKeyLaw` using the same input-phase encoding as
   `mvPBSDecodeErrorGame`, evaluates `lweLinComb w (mvPBS ... gs ct_in)`, and returns `true` iff
   `ZMod.modulusSwitch p` fails to decode `outMsg`. Proves:
   - `succProbability_mvPBSLinCombDecodeErrorGame_le`: four-tail union bound gated by
     `(∃ r, w r ≠ 0) ∧ 2 ≤ p`,
   - `succProbability_mvPBSLinCombDecodeErrorGame_le_of_subgaussian`: independent sub-Gaussian
     key-tail specialization gated by `(∃ r, w r ≠ 0) ∧ 2 ≤ p`,
   - `succProbability_mvPBSLinCombDecodeErrorGame_shift_eq_one`: exact `= 1` failure under an
     odd-`q` half-modulus shift `⌊q / 2⌋` when `p ∣ q` and `outMsg ≠ -outMsg`.

## Scope

* Multi-output upper bounds for `mvPBSDecodeErrorGame` already live in
  `CslibFrontier.Crypto.Computational.RLWE.TFHE.BatchedPBS` and are not duplicated here.
* Upper bounds feed `mvPBS_linComb_correct` through `toOuterMeasure_tfheEvalKey_secret_bind_le`
  and `exists_abs_scaled_div_sub_le` from `TFHE.Noise`, reusing
  `bkErrLawOfCoeff_tail_subgaussian_le` and `kskErrLaw_tail_subgaussian_le` from `TFHE.SubGaussian`.
* Exact `= 1` shift sharpness uses `exists_halfModulus_scaled_le`,
  `Cslib.ForMathlib.ZMod.intCast_mul_div_eq_of_dvd`, and `modulusSwitch_neg_scaled_add_eq` (from
  `TFHE.Noise` and `Foundations.Data.ZMod.ModulusSwitch`). Both
  `_shift_eq_one` theorems omit `[NeZero q]` (derived from `hq_odd : Odd q`), derive `p ≠ 0` from
  `hpq : p ∣ q` and `hq_odd.pos`, and omit the zero remainder term `2 * (p - 1) * (q % p)` from the
  noise budget.
* In `succProbability_mvPBSLinCombDecodeErrorGame_le` and its sub-Gaussian specialization, no
  `0 < p` hypothesis is imposed. Key, input, odd-modulus, gadget, budget, and tail premises
  (including `hsub_bk` and `hsub_ks`) are guarded on `(∃ r, w r ≠ 0) ∧ 2 ≤ p →`, while `hgs` and
  `hflat` are further restricted to active nonzero-weight slots `2 ≤ p → ∀ r, w r ≠ 0 →`, and the
  right-hand side collapses to `0` whenever `(∃ r, w r ≠ 0) ∧ 2 ≤ p` fails (covering `k = 0`,
  `w = 0`, `p = 0`, and `p = 1`). At `p = 1`, `ZMod 1` is a `Subsingleton`, so decoding succeeds
  unconditionally. At `p = 0`, `ZMod.modulusSwitch 0` is identically `0` and `hgm.1` forces
  `outMsg = 0` without constraining `∑ r, w r * gs r m`. At `w = 0` and `2 ≤ p`, `hgm.2` forces
  `outMsg = 0`.
* **Zero-proxy convention.** The sub-Gaussian specialization imposes no positivity premise on
  `(σ_bk, σ_ks : ℝ≥0)`: at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, yielding the trivial
  per-coordinate bound `2 * exp 0 = 2`.
* All `Game` definitions are `noncomputable`. Computational hardness assumptions, circular security,
  and runtime certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.mvPBSLinCombDecodeErrorGame`: probabilistic decoding-error game for
  `lweLinComb w (mvPBS ...)`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_mvPBSDecodeErrorGame_shift_eq_one`: single-slot exact
  `= 1` failure of `mvPBSDecodeErrorGame` under an odd-`q` half-modulus shift `⌊q / 2⌋`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_mvPBSLinCombDecodeErrorGame_le`: four-tail union bound on
  `mvPBSLinCombDecodeErrorGame` gated on `(∃ r, w r ≠ 0) ∧ 2 ≤ p`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_mvPBSLinCombDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian key-tail specialization of
  `succProbability_mvPBSLinCombDecodeErrorGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_mvPBSLinCombDecodeErrorGame_shift_eq_one`: exact `= 1`
  failure of `mvPBSLinCombDecodeErrorGame` under an odd-`q` half-modulus shift `⌊q / 2⌋`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, Lecture Notes in Computer Science 10031, pp. 3--33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, Lecture Notes in Computer Science 8042, pp. 75--92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Shared Shift-Sharpness and Active-Slot Helpers -/

private theorem modulusSwitch_neg_int_mul_div_eq {q p B : ℕ} [NeZero p] (hpq : p ∣ q) {z e : ℤ}
    {out : ZMod p} (hgm : (z : ZMod p) = out) (he : |e| ≤ B) (hbudget : 2 * p * B < q) :
    ZMod.modulusSwitch p ((-(z : ZMod q)) * ((q / p : ℕ) : ZMod q) + (e : ZMod q)) = -out := by
  rw [neg_mul, ← Int.cast_natCast (R := ZMod q) (q / p), ← Int.cast_mul,
    Cslib.ForMathlib.ZMod.intCast_mul_div_eq_of_dvd hpq (b := (out.val : ℤ)) (by simpa using hgm)]
  exact modulusSwitch_neg_scaled_add_eq out he (by simpa [Nat.mod_eq_zero_of_dvd hpq] using hbudget)

private theorem mvPBS_linComb_correct_of_ne_zero {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (hq_odd : Odd q)
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ j₁ j₂ i, |(e₀ j₁ j₂).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ j₁ j₂ i, |(e₁ j₁ j₂).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (scale : ZMod q) (gs : Fin k → ZMod (2 * d) → ℤ)
    (w : Fin k → ℤ) (hgs : ∀ r, w r ≠ 0 → IsNegacyclicIntLUT d (gs r))
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ r, w r ≠ 0 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      gs r (m + (δ : ZMod (2 * d))) = gs r m) :
    ∃ e_tot : ℤ,
      (lweLinComb w (mvPBS b_g b_ks bk ksk scale gs ct_in)).phase (binarySecret q s_in) =
        ((∑ r : Fin k, w r * gs r m : ℤ) : ZMod q) * scale + (e_tot : ZMod q) ∧
      |e_tot| ≤
        (∑ r : Fin k, (w r).natAbs *
          mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks (polyL1Norm (mvFactorPoly (gs r))) :
          ℕ) := by
  let gs' : Fin k → ZMod (2 * d) → ℤ := fun r => if w r ≠ 0 then gs r else fun _ => 0
  have hgs' : ∀ r, IsNegacyclicIntLUT d (gs' r) := fun r => by
    dsimp only [gs']
    split_ifs with hr
    · exact hgs r hr
    · intro x
      simp
  have hflat' : ∀ (r : Fin k) (δ : ℤ), |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      gs' r (m + (δ : ZMod (2 * d))) = gs' r m := fun r δ hδ => by
    dsimp only [gs']
    split_ifs with hr
    · exact hflat r hr δ hδ
    · rfl
  obtain ⟨e_tot, hph, hbd⟩ := mvPBS_linComb_correct hq_odd b_g b_ks B_rgsw B_lweks hq_g hq_ks S
    s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk scale gs' hgs' w
    (fun x => ∑ r : Fin k, w r * gs' r x) ct_in m μ_q tol rfl hct htol hflat'
  have hgr : ∀ r, w r ≠ 0 → gs' r = gs r := fun r hr => by
    dsimp only [gs']
    split_ifs
    rfl
  have hphase_eq : (lweLinComb w (mvPBS b_g b_ks bk ksk scale gs ct_in)).phase
      (binarySecret q s_in) =
    (lweLinComb w (mvPBS b_g b_ks bk ksk scale gs' ct_in)).phase (binarySecret q s_in) := by
    rw [phase_lweLinComb, phase_lweLinComb]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : w r ≠ 0
    · simp only [mvPBS, hgr r hr]
    · simp only [not_not.mp hr, Int.cast_zero, zero_mul]
  have hsum_eq : ∑ r : Fin k, w r * gs' r m = ∑ r : Fin k, w r * gs r m :=
    Finset.sum_congr rfl fun r _ => by
      by_cases hr : w r ≠ 0
      · rw [hgr r hr]
      · simp only [not_not.mp hr, zero_mul]
  have hbd_eq : ∑ r : Fin k, (w r).natAbs *
      mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks (polyL1Norm (mvFactorPoly (gs' r))) =
    ∑ r : Fin k, (w r).natAbs *
      mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks (polyL1Norm (mvFactorPoly (gs r))) :=
    Finset.sum_congr rfl fun r _ => by
      by_cases hr : w r ≠ 0
      · rw [hgr r hr]
      · simp only [not_not.mp hr, Int.natAbs_zero, zero_mul]
  exact ⟨e_tot, hphase_eq.trans (hsum_eq ▸ hph), hbd_eq ▸ hbd⟩

/-! ### 2. Single-Slot Shift Sharpness for `mvPBSDecodeErrorGame` -/

private theorem succProbability_mvPBS_shift_eq_one {d q ℓ ℓ_ks n : ℕ} [NeZero q]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_odd : Odd q) (m : ZMod (2 * d))
    (hs_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (he_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (pred : (Fin n → Bool) → (Fin n → ZMod q) → ℤ → TFHEEvalKey d n q ℓ ℓ_ks → Bool)
    (hpred : ∀ (s_in : Fin n → Bool) (S : Negacyclic (ZMod q) d)
      (a_in : Fin n → ZMod q) (e₀_in : ℤ) (ek : TFHEEvalKey d n q ℓ ℓ_ks)
      (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
      (ct_in : LWECiphertext n q),
      IsBootstrappingKey b_g S s_in ek.bk e₀ e₁ →
      (∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw) →
      (∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw) →
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ek.ksk e_ksk →
      (∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ)) →
      ct_in.phase (binarySecret q s_in) =
        ((((m.val * (q / (2 * d)) : ℕ) : ℤ) + (e₀_in + ((q / 2 : ℕ) : ℤ)) : ℤ) : ZMod q) →
      (∃ k_wrap : ℤ,
        |(2 * (d : ℚ) / (q : ℚ)) *
            ((((m.val * (q / (2 * d)) : ℕ) : ℤ) + (e₀_in + ((q / 2 : ℕ) : ℤ)) : ℤ) : ℚ) -
          (((m + (d : ZMod (2 * d))).val : ℚ) + (k_wrap : ℚ) * (2 * (d : ℚ)))| ≤
          (2 * (d : ℚ) * (B_in : ℚ) + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) + (d : ℚ)) / q) →
      (∀ (g : ZMod (2 * d) → ℤ), IsNegacyclicIntLUT d g →
        (∀ δ : ℤ,
          |(δ : ℚ)| ≤
            (2 * (d : ℚ) * (B_in : ℚ) + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) + (d : ℚ)) / q +
              (1 + (W : ℚ)) / 2 → g (m + (δ : ZMod (2 * d))) = g m) →
        ∀ δ : ℤ,
          |(δ : ℚ)| ≤
            (2 * (d : ℚ) * (B_in : ℚ) + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) + (d : ℚ)) / q +
              (1 + (BitString.weight s_in : ℚ)) / 2 →
          g (m + (d : ZMod (2 * d)) + (δ : ZMod (2 * d))) = g (m + (d : ZMod (2 * d)))) →
      ct_in = lweEncrypt (binarySecret q s_in) a_in
        (((m.val : ℤ) * (q / (2 * d) : ℕ) + (e₀_in + ((q / 2 : ℕ) : ℤ)) : ℤ) : ZMod q) →
      pred s_in a_in (e₀_in + ((q / 2 : ℕ) : ℤ)) ek = true) :
    Game.succProbability (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
      let e_in ← errLaw.map (· + ((q / 2 : ℕ) : ℤ))
      let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
      pure (pred s_in a_in e_in ek) : Game) = 1 := by
  let g : Game := do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
    let e_in ← errLaw.map (· + ((q / 2 : ℕ) : ℤ))
    let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
    pure (pred s_in a_in e_in ek)
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 :=
    (toOuterMeasure_tfheEvalKey_secret_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw kskErrLaw
      {s | ¬ BitString.weight s ≤ W}
      {e | ¬ ∃ e₀, |e₀| ≤ (B_in : ℤ) ∧ e = e₀ + ((q / 2 : ℕ) : ℤ)}
      (0 : ℝ≥0) 0 0 0 {false} (fun s_in _ a_in e_in ek => pure (pred s_in a_in e_in ek))
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ hx => not_not.mpr (hs_supp _ hx)).le
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he =>
        not_not.mpr <| by
          obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
          exact ⟨e₀, he_supp e₀ he₀, rfl⟩).le
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ hx => not_not.mpr (hbk_supp _ hx)).le
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ hx => not_not.mpr (hksk_supp _ hx)).le
      fun s_in S a_in _ ek hs he ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ ⟨e_ksk, hksk_ek, he_ksk⟩ => by
        obtain ⟨e₀_in, he₀_bd, rfl⟩ := not_not.mp he
        have ht := hpred s_in S a_in e₀_in ek e₀ e₁ e_ksk
          (lweEncrypt (binarySecret q s_in) a_in
            (((m.val : ℤ) * (q / (2 * d) : ℕ) + (e₀_in + ((q / 2 : ℕ) : ℤ)) : ℤ) : ZMod q))
          hbk_ek he₀ he₁ hksk_ek he_ksk
          (by
            rw [phase_lweEncrypt]
            simp only [Nat.cast_mul])
          (by
            have hsc := exists_halfModulus_scaled_le (q := q) m he₀_bd
            rw [Nat.odd_iff.mp hq_odd, Nat.cast_one, mul_one] at hsc
            exact hsc)
          (fun g hg hfl δ hδ => by
            rw [add_right_comm, hg, hg, hfl δ (hδ.trans (add_le_add le_rfl
              (div_le_div_of_nonneg_right
                (add_le_add le_rfl (Nat.cast_le.mpr (not_not.mp hs))) (by norm_num))))])
          rfl
        rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
        simp only [Set.mem_singleton_iff, ht, Bool.true_eq_false, ↓reduceIte, le_refl]).trans
      (by simp)
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero <| by
    rw [← ENNReal.coe_toNNReal (a := g.toOuterMeasure {false}) (by
      rw [PMF.toOuterMeasure_apply_singleton]
      exact g.apply_ne_top _)]
    exact ENNReal.coe_le_coe.mpr hnn

/-- Exact `= 1` failure of `mvPBSDecodeErrorGame` under an odd-`q` half-modulus shift `⌊q / 2⌋`:
when `p ∣ q` (`p ≠ 0` derived from `hpq` and `hq_odd.pos`) and a single slot `r₀ : Fin k` satisfies
`outMsgs r₀ ≠ -outMsgs r₀`, negacyclicity, flatness, and the simplified noise budget `hbudget₀`,
shifting any `B_in`-supported input error law by `⌊q / 2⌋` forces failure with probability `1`. -/
theorem succProbability_mvPBSDecodeErrorGame_shift_eq_one {d q ℓ ℓ_ks n k p : ℕ} [NeZero d]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_odd : Odd q) (hpq : p ∣ q)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hs_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (he_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (gs : Fin k → ZMod (2 * d) → ℤ) (m : ZMod (2 * d)) (outMsgs : Fin k → ZMod p) (r₀ : Fin k)
    (hgs₀ : IsNegacyclicIntLUT d (gs r₀)) (hgm₀ : (gs r₀ m : ZMod p) = outMsgs r₀)
    (hne₀ : outMsgs r₀ ≠ -outMsgs r₀)
    (hflat₀ : ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) + (d : ℚ)) / q +
          (1 + (W : ℚ)) / 2 →
      gs r₀ (m + (δ : ZMod (2 * d))) = gs r₀ m)
    (hbudget₀ :
      2 * p * mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks
        (polyL1Norm (mvFactorPoly (gs r₀))) < q) :
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (mvPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw (errLaw.map (· + ((q / 2 : ℕ) : ℤ)))
      bkErrLaw kskErrLaw gs m outMsgs).succProbability = 1 := by
  let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
  have : NeZero p := ⟨fun hp => hq_odd.pos.ne' (zero_dvd_iff.mp (hp ▸ hpq))⟩
  refine succProbability_mvPBS_shift_eq_one b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw
    errLaw bkErrLaw kskErrLaw hq_odd m hs_supp he_supp hbk_supp hksk_supp _
    fun s_in S a_in e₀_in ek e₀ e₁ e_ksk ct_in hbk_ek he₀ he₁ hksk_ek he_ksk hph_in hsc_in hfl_in
        hct_eq => ?_
  obtain ⟨e_out, hcorr⟩ := mvPBS_correct hq_odd b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in ek.bk
    e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk ((q / p : ℕ) : ZMod q)
    (fun _ : Fin 1 => gs r₀) (fun _ => hgs₀) ct_in (m + (d : ZMod (2 * d))) _ _
    hph_in hsc_in (fun _ => hfl_in (gs r₀) hgs₀ hflat₀)
  obtain ⟨hph₀, hbd₀⟩ := hcorr 0
  have hneg : ZMod.modulusSwitch p
      ((mvPBS b_g b_ks ek.bk ek.ksk ((q / p : ℕ) : ZMod q) gs ct_in r₀).phase
        (binarySecret q s_in)) = -outMsgs r₀ := by
    change ZMod.modulusSwitch p
      ((mvPBS b_g b_ks ek.bk ek.ksk ((q / p : ℕ) : ZMod q) (fun _ : Fin 1 => gs r₀) ct_in 0).phase
        (binarySecret q s_in)) = _
    rw [hph₀, hgs₀ m, Int.cast_neg]
    exact modulusSwitch_neg_int_mul_div_eq hpq hgm₀ hbd₀ hbudget₀
  subst hct_eq
  exact decide_eq_true ⟨r₀, hneg.symm ▸ hne₀.symm⟩

/-! ### 3. Linear-Combination Decoding-Error Game and Bounds -/

/-- Probabilistic decoding-error game for `lweLinComb w (mvPBS ...)`: samples secrets `(s_in, S)`,
uniform mask `a_in`, input error `e_in`, and joint `(bk, ksk)` via `tfheEvalKeyLaw` using the same
input-phase encoding as `mvPBSDecodeErrorGame`; runs `mvPBS` at scale `q / p`, combines the `k`
outputs with integer weights `w`, and returns `true` iff `ZMod.modulusSwitch p` fails to decode
`outMsg`. -/
@[expose] noncomputable def mvPBSLinCombDecodeErrorGame {d q ℓ ℓ_ks n k p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (gs : Fin k → ZMod (2 * d) → ℤ) (w : Fin k → ℤ) (m : ZMod (2 * d)) (outMsg : ZMod p) :
    Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in
    (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
  let ct_out := lweLinComb w (mvPBS b_g b_ks ek.bk ek.ksk ((q / p : ℕ) : ZMod q) gs ct_in)
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

/-- Four-tail union bound on `mvPBSLinCombDecodeErrorGame`: key, input, odd-modulus, gadget,
budget, and tail premises are guarded on `(∃ r, w r ≠ 0) ∧ 2 ≤ p →`, `hgs` and `hflat` are guarded
on `2 ≤ p → ∀ r, w r ≠ 0 →`, and the bound collapses to `0` when `(∃ r, w r ≠ 0) ∧ 2 ≤ p` fails
(subsuming `k = 0`, `w = 0`, `p = 0`, and `p = 1`). No `0 < p` hypothesis is needed; at `p = 1`,
`ZMod 1` is a `Subsingleton` unconditionally, at `p = 0`, `ZMod.modulusSwitch 0 = 0` and `hgm.1`
forces `outMsg = 0` without constraining `∑ r, w r * gs r m`, and at `w = 0` with `2 ≤ p`, `hgm.2`
forces `outMsg = 0`. -/
theorem succProbability_mvPBSLinCombDecodeErrorGame_le {d q ℓ ℓ_ks n k p : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (gs : Fin k → ZMod (2 * d) → ℤ) (w : Fin k → ℤ) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (δ_s δ_in δ_bk δ_ksk : ℝ≥0)
    (hq_odd : (∃ r, w r ≠ 0) ∧ 2 ≤ p → Odd q)
    (hq_bg : (∃ r, w r ≠ 0) ∧ 2 ≤ p → q ≤ 2 ^ (ℓ * b_g))
    (hq_ks : (∃ r, w r ≠ 0) ∧ 2 ≤ p → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hgs : 2 ≤ p → ∀ r, w r ≠ 0 → IsNegacyclicIntLUT d (gs r))
    (hflat : 2 ≤ p → ∀ r, w r ≠ 0 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      gs r (m + (δ : ZMod (2 * d))) = gs r m)
    (hgm : (p = 0 → outMsg = 0) ∧
      (2 ≤ p → |∑ r : Fin k, w r * gs r m| ≤ ((p - 1 : ℕ) : ℤ) ∧
        ((∑ r : Fin k, w r * gs r m : ℤ) : ZMod p) = outMsg))
    (hbudget : (∃ r, w r ≠ 0) ∧ 2 ≤ p →
      2 * p * (∑ r : Fin k, (w r).natAbs *
          mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks
            (polyL1Norm (mvFactorPoly (gs r)))) +
        2 * (p - 1) * (q % p) < q)
    (hs : (∃ r, w r ≠ 0) ∧ 2 ≤ p → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : (∃ r, w r ≠ 0) ∧ 2 ≤ p → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : (∃ r, w r ≠ 0) ∧ 2 ≤ p → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bk)
    (hksk : (∃ r, w r ≠ 0) ∧ 2 ≤ p →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (mvPBSLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw gs w m
      outMsg).succProbability ≤
      if (∃ r, w r ≠ 0) ∧ 2 ≤ p then δ_s + δ_in + δ_bk + δ_ksk else 0 := by
  split_ifs with hact
  · change ((mvPBSLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw gs w m
      outMsg) true).toNNReal ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton]
    unfold mvPBSLinCombDecodeErrorGame
    refine toOuterMeasure_tfheEvalKey_secret_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
      inErrLaw bkErrLaw kskErrLaw {s | ¬ BitString.weight s ≤ W} {e | ¬ |e| ≤ (B_in : ℤ)}
      δ_s δ_in δ_bk δ_ksk {true} _ (hs hact) (hin hact) (hbk hact) (hksk hact)
      fun s_in S a_in e_in ek hs_in he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ ⟨e_ksk, hksk_ek, he_ksk⟩ => ?_
    let ct_in := lweEncrypt (binarySecret q s_in) a_in
      (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
    obtain ⟨e_tot, hph, hbd⟩ := mvPBS_linComb_correct_of_ne_zero (hq_odd hact) b_g b_ks B_rgsw
      B_lweks (hq_bg hact) (hq_ks hact) S s_in ek.bk e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek
      he_ksk ((q / p : ℕ) : ZMod q) gs w (hgs hact.2) ct_in m _ _
      (phase_lweEncrypt _ _ _)
      (exists_abs_scaled_div_sub_le (q := q) m (by exact_mod_cast not_not.mp he_in))
      (fun r hr δ hδ => hflat hact.2 r hr δ (hδ.trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right (add_le_add le_rfl
          (Nat.cast_le.mpr (not_not.mp hs_in))) (by norm_num)))))
    have hdec : ZMod.modulusSwitch p
        ((lweLinComb w (mvPBS b_g b_ks ek.bk ek.ksk ((q / p : ℕ) : ZMod q) gs ct_in)).phase
          (binarySecret q s_in)) = outMsg := by
      rw [hph, ← Int.cast_natCast (R := ZMod q) (q / p), ← Int.cast_mul, ← Int.cast_add,
        mul_comm (∑ r : Fin k, w r * gs r m),
        ZMod.modulusSwitch_scale_add_eq (hgm.2 hact.2).1 hbd
          (by linarith [hbudget hact, mul_comm (q % p) (p - 1)]),
        (hgm.2 hact.2).2]
    dsimp only [ct_in] at hdec
    rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, hdec, ne_eq, not_true_eq_false,
      ↓reduceIte, le_refl]
  · have h0 : ∀ s_in (cts : Fin k → LWECiphertext n q),
        decide (ZMod.modulusSwitch p ((lweLinComb w cts).phase (binarySecret q s_in)) ≠ outMsg) =
          false := by
      intro s_in cts
      rw [decide_eq_false_iff_not, not_not]
      by_cases hp0 : p = 0
      · subst hp0
        simp [hgm.1 rfl, ZMod.modulusSwitch]
      · by_cases hp1 : p = 1
        · subst hp1
          exact Subsingleton.elim _ _
        · have hw0 : ∀ r, w r = 0 := fun r => by_contra fun hr => hact ⟨⟨r, hr⟩, by omega⟩
          have hout0 : outMsg = 0 := by simpa [hw0] using (hgm.2 (by omega)).2.symm
          rw [hout0, phase_lweLinComb]
          simp [hw0, ZMod.modulusSwitch]
    have hgame : mvPBSLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw
        gs w m outMsg = PMF.pure false := by
      unfold mvPBSLinCombDecodeErrorGame
      have hbc : ∀ {α : Type} (μ : PMF α), (μ >>= fun _ => (pure false : PMF Bool)) = pure false :=
        fun μ => PMF.bind_const μ _
      simp only [h0, hbc]
      rfl
    change ((mvPBSLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw gs w m
      outMsg) true).toNNReal ≤ 0
    rw [hgame]
    simp

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_mvPBSLinCombDecodeErrorGame_le`: premises including `hsub_bk` and `hsub_ks` are
guarded on `(∃ r, w r ≠ 0) ∧ 2 ≤ p →` (`hgs` and `hflat` on `2 ≤ p → ∀ r, w r ≠ 0 →`), and the
right-hand side collapses to `0` when `(∃ r, w r ≠ 0) ∧ 2 ≤ p` fails. No positivity assumption is
imposed on `(σ_bk, σ_ks : ℝ≥0)`. -/
theorem succProbability_mvPBSLinCombDecodeErrorGame_le_of_subgaussian
    {d q ℓ ℓ_ks n k p : ℕ} [NeZero d] [NeZero q]
    {Ω_bk Ω_ks : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (gs : Fin k → ZMod (2 * d) → ℤ) (w : Fin k → ℤ) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (δ_s δ_in : ℝ≥0)
    (hsub_bk : (∃ r, w r ≠ 0) ∧ 2 ≤ p → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_ks : (∃ r, w r ≠ 0) ∧ 2 ≤ p → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hq_odd : (∃ r, w r ≠ 0) ∧ 2 ≤ p → Odd q)
    (hq_bg : (∃ r, w r ≠ 0) ∧ 2 ≤ p → q ≤ 2 ^ (ℓ * b_g))
    (hq_ks : (∃ r, w r ≠ 0) ∧ 2 ≤ p → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hgs : 2 ≤ p → ∀ r, w r ≠ 0 → IsNegacyclicIntLUT d (gs r))
    (hflat : 2 ≤ p → ∀ r, w r ≠ 0 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      gs r (m + (δ : ZMod (2 * d))) = gs r m)
    (hgm : (p = 0 → outMsg = 0) ∧
      (2 ≤ p → |∑ r : Fin k, w r * gs r m| ≤ ((p - 1 : ℕ) : ℤ) ∧
        ((∑ r : Fin k, w r * gs r m : ℤ) : ZMod p) = outMsg))
    (hbudget : (∃ r, w r ≠ 0) ∧ 2 ≤ p →
      2 * p * (∑ r : Fin k, (w r).natAbs *
          mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks
            (polyL1Norm (mvFactorPoly (gs r)))) +
        2 * (p - 1) * (q % p) < q)
    (hs : (∃ r, w r ≠ 0) ∧ 2 ≤ p → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : (∃ r, w r ≠ 0) ∧ 2 ≤ p → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (mvPBSLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_bk μ_bk) ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      gs w m outMsg).succProbability ≤
      if (∃ r, w r ≠ 0) ∧ 2 ≤ p then
        δ_s + δ_in +
          Real.toNNReal ((2 * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          Real.toNNReal ((d * ℓ_ks : ℝ) *
            (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
      else 0 :=
  succProbability_mvPBSLinCombDecodeErrorGame_le b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw
    inErrLaw _ _ gs w m outMsg δ_s δ_in _ _ hq_odd hq_bg hq_ks hgs hflat hgm hbudget hs hin
    (fun h => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw (hsub_bk h))
    (fun h => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks (hsub_ks h))

/-- Exact `= 1` failure of `mvPBSLinCombDecodeErrorGame` under an odd-`q` half-modulus shift
`⌊q / 2⌋`: when `p ∣ q` (`p ≠ 0` derived from `hpq` and `hq_odd.pos`) and `outMsg ≠ -outMsg`,
shifting any `B_in`-supported input error law by `⌊q / 2⌋` forces failure with probability `1`. -/
theorem succProbability_mvPBSLinCombDecodeErrorGame_shift_eq_one {d q ℓ ℓ_ks n k p : ℕ} [NeZero d]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_odd : Odd q) (hpq : p ∣ q)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hs_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (he_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (gs : Fin k → ZMod (2 * d) → ℤ) (w : Fin k → ℤ)
    (hgs : ∀ r, w r ≠ 0 → IsNegacyclicIntLUT d (gs r))
    (m : ZMod (2 * d)) (outMsg : ZMod p)
    (hgm : ((∑ r : Fin k, w r * gs r m : ℤ) : ZMod p) = outMsg)
    (hne : outMsg ≠ -outMsg)
    (hflat : ∀ r, w r ≠ 0 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) + (d : ℚ)) / q +
          (1 + (W : ℚ)) / 2 →
      gs r (m + (δ : ZMod (2 * d))) = gs r m)
    (hbudget :
      2 * p * (∑ r : Fin k, (w r).natAbs *
        mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks
          (polyL1Norm (mvFactorPoly (gs r)))) < q) :
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (mvPBSLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw (errLaw.map (· + ((q / 2 : ℕ) : ℤ)))
      bkErrLaw kskErrLaw gs w m outMsg).succProbability = 1 := by
  let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
  have : NeZero p := ⟨fun hp => hq_odd.pos.ne' (zero_dvd_iff.mp (hp ▸ hpq))⟩
  refine succProbability_mvPBS_shift_eq_one b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw
    errLaw bkErrLaw kskErrLaw hq_odd m hs_supp he_supp hbk_supp hksk_supp _
    fun s_in S a_in e₀_in ek e₀ e₁ e_ksk ct_in hbk_ek he₀ he₁ hksk_ek he_ksk hph_in hsc_in hfl_in
        hct_eq => ?_
  obtain ⟨e_tot, hph, hbd⟩ := mvPBS_linComb_correct_of_ne_zero hq_odd b_g b_ks B_rgsw B_lweks
    hq_bg hq_ks S s_in ek.bk e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk
    ((q / p : ℕ) : ZMod q) gs w hgs ct_in (m + (d : ZMod (2 * d))) _ _ hph_in hsc_in
    (fun r hr => hfl_in (gs r) (hgs r hr) (hflat r hr))
  have hsum_neg : (∑ r : Fin k, w r * gs r (m + (d : ZMod (2 * d)))) =
      -(∑ r : Fin k, w r * gs r m) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by
      by_cases hr : w r ≠ 0
      · rw [hgs r hr m, mul_neg]
      · simp [not_not.mp hr]
  have hneg : ZMod.modulusSwitch p
      ((lweLinComb w (mvPBS b_g b_ks ek.bk ek.ksk ((q / p : ℕ) : ZMod q) gs ct_in)).phase
        (binarySecret q s_in)) = -outMsg := by
    rw [hph, hsum_neg, Int.cast_neg]
    exact modulusSwitch_neg_int_mul_div_eq hpq hgm hbd hbudget
  subst hct_eq
  exact decide_eq_true (hneg.symm ▸ hne.symm)

/-! ### 4. Closed Non-Degenerate Witnesses -/

private def witMVSign (b : Bool) : ℤ := if b then 1 else -1

private theorem abs_witMVSign_le (b : Bool) : |witMVSign b| ≤ (1 : ℤ) := by
  cases b <;> decide

private noncomputable def witMVBitLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witMVSign

private noncomputable def witMVSparseLaw : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private noncomputable def witMVPolyLaw : PMF (Negacyclic (ZMod 2147483643) 4) :=
  (PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    castPoly (Negacyclic.ofCoeffs fun r => witMVSign (ω r))

private noncomputable def witMVBKLaw :=
  bkErrLawOfCoeff (n := 2) (d := 4) (ℓ := 31) witMVSign (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def witMVKSKLaw : PMF (Fin 4 → Fin 31 → ℤ) :=
  (PMF.pi fun _ : Fin 4 × Fin 31 => PMF.uniformOfFintype Bool).map fun ω j r => witMVSign (ω (j, r))

private def witMVLUTs : Fin 2 → ZMod (2 * 4) → ℤ :=
  ![fun x => if x.val < 4 then 1 else -1,
    fun x => if x.val = 0 then 0 else if x.val < 4 then 2 else if x.val = 4 then 0 else -2]

private def witMVWeights : Fin 2 → ℤ := ![1, -1]

private theorem witMVSparse_wt {s : Fin 2 → Bool} (h : s ∈ witMVSparseLaw.support) :
    BitString.weight s ≤ 1 := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  cases b <;> decide

private theorem witMVBit_bd {e : ℤ} (h : e ∈ witMVBitLaw.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witMVSign_le b

private theorem witMVBK_bd {err} (h : err ∈ witMVBKLaw.support) (i : Fin 2) (j : Fin 31)
    (r : Fin 4) : |(err.1 i j).coeffs r| ≤ (1 : ℤ) ∧ |(err.2 i j).coeffs r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨abs_witMVSign_le _, abs_witMVSign_le _⟩

private theorem witMVKSK_bd {err} (h : err ∈ witMVKSKLaw.support) (j : Fin 4) (r : Fin 31) :
    |err j r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witMVSign_le _

private theorem witMVLUTs_flat (r : Fin 2) {tol : ℚ} (htol : tol < 2) {δ : ℤ}
    (hδ : |(δ : ℚ)| ≤ tol) :
    witMVLUTs r (6 + (δ : ZMod (2 * 4))) = witMVLUTs r 6 := by
  have ⟨hlo, hhi⟩ := abs_le.mp hδ
  have hlo' : (-2 : ℤ) < δ := by exact_mod_cast (show (-2 : ℚ) < δ by linarith)
  have hhi' : δ < 2 := by exact_mod_cast (show (δ : ℚ) < 2 by linarith)
  rcases (by omega : δ = -1 ∨ δ = 0 ∨ δ = 1) with rfl | rfl | rfl <;> fin_cases r <;> decide

private theorem witMV_tail_lt_one :
    Real.toNNReal ((2 * (2 : ℕ) * (31 : ℕ) * (4 : ℕ) : ℝ) *
        (2 * Real.exp (-((89 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((4 : ℕ) * (31 : ℕ) : ℝ) *
        (2 * Real.exp (-((89 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  have hpow : (2 : ℝ) ^ (4050 : ℕ) ≤ Real.exp 4050 := by
    rw [show (4050 : ℝ) = (4050 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) h2 4050
  have hbig : (2048 : ℝ) ≤ Real.exp 4050 :=
    (show (2048 : ℝ) ≤ (2 : ℝ) ^ (4050 : ℕ) by
      exact (by norm_num : (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ)) ▸
        pow_le_pow_right₀ (by norm_num) (by decide)).trans hpow
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  rw [show -((89 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -4050 by norm_num,
    Real.exp_neg, ← div_eq_mul_inv]
  have hinv : (2 : ℝ) / Real.exp 4050 ≤ 2 / 2048 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbig
  norm_num at hinv ⊢
  linarith

-- W1: `< 1` sub-Gaussian bound and exact `= 1` odd-`q` half-modulus shift for
-- `mvPBSLinCombDecodeErrorGame` at `n = 2, d = 4, k = 2, p = 3, q = 2147483643`, fair `±1` coins,
-- weight-1 sparse `s_in`, and non-degenerate `w · gs(6) = 1 ≠ -1` in `ZMod 3`.
private example :
    (mvPBSLinCombDecodeErrorGame 1 1 witMVSparseLaw witMVPolyLaw witMVBitLaw
      witMVBKLaw witMVKSKLaw witMVLUTs witMVWeights 6 (1 : ZMod 3)).succProbability < 1 ∧
    (mvPBSLinCombDecodeErrorGame 1 1 witMVSparseLaw witMVPolyLaw
      (witMVBitLaw.map (· + ((2147483643 / 2 : ℕ) : ℤ)))
      witMVBKLaw witMVKSKLaw witMVLUTs witMVWeights 6 (1 : ZMod 3)).succProbability = 1 := by
  have hs : witMVSparseLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ 1} ≤ (0 : ℝ≥0) :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (witMVSparse_wt hx)).le
  have hin : witMVBitLaw.toOuterMeasure {e | ¬ |e| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (witMVBit_bd hx)).le
  have hneg : ∀ r : Fin 2, IsNegacyclicIntLUT 4 (witMVLUTs r) := by
    dsimp only [IsNegacyclicIntLUT]
    decide
  refine ⟨?_, ?_⟩
  · have hle := succProbability_mvPBSLinCombDecodeErrorGame_le_of_subgaussian
      (n := 2) (d := 4) (q := 2147483643) (ℓ := 31) (ℓ_ks := 31) (k := 2) (p := 3)
      1 1 1 1 89 89 witMVSparseLaw witMVPolyLaw witMVBitLaw
      witMVSign (fun _ _ => PMF.uniformOfFintype Bool) 1
      witMVSign (fun _ => PMF.uniformOfFintype Bool) 1
      witMVLUTs witMVWeights 6 (1 : ZMod 3) 0 0
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ => ⟨1073741821, by decide⟩) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ r _ => hneg r)
      (fun _ r _ _ hδ => witMVLUTs_flat r
        (by norm_num [show (6 : ZMod (2 * 4)).val = 6 by decide]) hδ)
      ⟨fun h => absurd h (by decide), fun _ => by decide⟩
      (fun _ => by decide) (fun _ => hs) (fun _ => hin)
    split_ifs at hle with hact
    · simp only [zero_add] at hle
      exact hle.trans_lt witMV_tail_lt_one
    · exact absurd ⟨⟨0, by decide⟩, by decide⟩ hact
  · exact succProbability_mvPBSLinCombDecodeErrorGame_shift_eq_one
      (n := 2) (d := 4) (q := 2147483643) (ℓ := 31) (ℓ_ks := 31) (k := 2) (p := 3)
      1 1 1 1 1 1 witMVSparseLaw witMVPolyLaw witMVBitLaw witMVBKLaw witMVKSKLaw
      ⟨1073741821, by decide⟩ ⟨715827881, by decide⟩ (by norm_num) (by norm_num)
      (fun _ => witMVSparse_wt) (fun _ => witMVBit_bd) (fun _ => witMVBK_bd) (fun _ => witMVKSK_bd)
      witMVLUTs witMVWeights (fun r _ => hneg r) 6 (1 : ZMod 3) (by decide) (by decide)
      (fun r _ _ hδ => witMVLUTs_flat r
        (by norm_num [show (6 : ZMod (2 * 4)).val = 6 by decide]) hδ)
      (by decide)

-- W2: Single-slot `= 1` overflow for `mvPBSDecodeErrorGame` at `k = 2`, specifying only failing
-- slot `r₀ = 0`; slot `1` holds a non-negacyclic dummy LUT `fun _ => 7`.
private example :
    (mvPBSDecodeErrorGame 1 1 witMVSparseLaw witMVPolyLaw
      (witMVBitLaw.map (· + ((2147483643 / 2 : ℕ) : ℤ)))
      witMVBKLaw witMVKSKLaw ![witMVLUTs 0, fun _ => 7] 6
      (![2, 0] : Fin 2 → ZMod 3)).succProbability = 1 :=
  succProbability_mvPBSDecodeErrorGame_shift_eq_one
    (n := 2) (d := 4) (q := 2147483643) (ℓ := 31) (ℓ_ks := 31) (k := 2) (p := 3)
    1 1 1 1 1 1 witMVSparseLaw witMVPolyLaw witMVBitLaw witMVBKLaw witMVKSKLaw
    ⟨1073741821, by decide⟩ ⟨715827881, by decide⟩ (by norm_num) (by norm_num)
    (fun _ => witMVSparse_wt) (fun _ => witMVBit_bd) (fun _ => witMVBK_bd) (fun _ => witMVKSK_bd)
    ![witMVLUTs 0, fun _ => 7] 6 (![2, 0] : Fin 2 → ZMod 3) 0
    (by
      dsimp only [IsNegacyclicIntLUT]
      decide)
    (by decide) (by decide)
    (fun _ hδ => witMVLUTs_flat 0
      (by norm_num [show (6 : ZMod (2 * 4)).val = 6 by decide]) hδ)
    (by decide)

-- W3: Closed `= 0` boundary witness (0 free parameters) covering all inactive regimes:
-- `w = 0` (`k = 2`, `σ = 0`, garbage error `10 ^ 9`), `k = 0`, `p = 0` (nonzero `w`, nonzero `gs`,
-- even `q = 2`, `outMsg = 0`), and `p = 1` (nonzero `w`, even `q = 2`).
private example :
    (mvPBSLinCombDecodeErrorGame (d := 2) (q := 3) (ℓ := 1) (ℓ_ks := 1) (n := 1) (k := 2) (p := 5)
      1 1 (PMF.pure fun _ => true) (PMF.pure 0) (PMF.pure (10 ^ 9))
      (PMF.pure (fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9,
        fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9))
      (PMF.pure fun _ _ => 10 ^ 9)
      (fun _ _ => 7) 0 0 (0 : ZMod 5)).succProbability ≤ 0 ∧
    (mvPBSLinCombDecodeErrorGame (d := 2) (q := 3) (ℓ := 1) (ℓ_ks := 1) (n := 1) (k := 2) (p := 5)
      1 1 (PMF.pure fun _ => true) (PMF.pure 0) (PMF.pure (10 ^ 9))
      (bkErrLawOfCoeff (fun _ : Unit => (10 ^ 9 : ℤ)) (fun _ _ => PMF.pure ()))
      ((PMF.pi (fun _ : Fin 2 × Fin 1 => PMF.pure ())).map fun _ _ _ => (10 ^ 9 : ℤ))
      (fun _ _ => 7) 0 0 (0 : ZMod 5)).succProbability ≤ 0 ∧
    (mvPBSLinCombDecodeErrorGame (d := 2) (q := 3) (ℓ := 1) (ℓ_ks := 1) (n := 1) (k := 0) (p := 5)
      1 1 (PMF.pure fun _ => true) (PMF.pure 0) (PMF.pure (10 ^ 9))
      (PMF.pure (fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9,
        fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9))
      (PMF.pure fun _ _ => 10 ^ 9)
      Fin.elim0 Fin.elim0 0 (0 : ZMod 5)).succProbability ≤ 0 ∧
    (mvPBSLinCombDecodeErrorGame (d := 2) (q := 2) (ℓ := 1) (ℓ_ks := 1) (n := 1) (k := 1) (p := 0)
      1 1 (PMF.pure fun _ => true) (PMF.pure 0) (PMF.pure (10 ^ 9))
      (PMF.pure (fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9,
        fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9))
      (PMF.pure fun _ _ => 10 ^ 9)
      (fun _ _ => 7) (fun _ => 1) 0 (0 : ZMod 0)).succProbability ≤ 0 ∧
    (mvPBSLinCombDecodeErrorGame (d := 2) (q := 2) (ℓ := 1) (ℓ_ks := 1) (n := 1) (k := 1) (p := 1)
      1 1 (PMF.pure fun _ => true) (PMF.pure 0) (PMF.pure (10 ^ 9))
      (PMF.pure (fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9,
        fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9))
      (PMF.pure fun _ _ => 10 ^ 9)
      (fun _ _ => 7) (fun _ => 1) 0 (0 : ZMod 1)).succProbability ≤ 0 := by
  have hw2 : ¬ ((∃ r : Fin 2, (0 : Fin 2 → ℤ) r ≠ 0) ∧ 2 ≤ (5 : ℕ)) := by decide
  have hw0 : ¬ ((∃ r : Fin 0, (Fin.elim0 : Fin 0 → ℤ) r ≠ 0) ∧ 2 ≤ (5 : ℕ)) := by decide
  have hp0 : ¬ ((∃ r : Fin 1, (fun _ : Fin 1 => (1 : ℤ)) r ≠ 0) ∧ 2 ≤ (0 : ℕ)) := by decide
  have hp1 : ¬ ((∃ r : Fin 1, (fun _ : Fin 1 => (1 : ℤ)) r ≠ 0) ∧ 2 ≤ (1 : ℕ)) := by decide
  have hle_inact : ∀ {k p q : ℕ} [NeZero q] (gs : Fin k → ZMod (2 * 2) → ℤ) (w : Fin k → ℤ)
      (h : ¬ ((∃ r, w r ≠ 0) ∧ 2 ≤ p))
      (hgs : 2 ≤ p → ∀ r, w r ≠ 0 → IsNegacyclicIntLUT 2 (gs r))
      (hgm : (p = 0 → (0 : ZMod p) = 0) ∧
        (2 ≤ p → |∑ r : Fin k, w r * gs r 0| ≤ ((p - 1 : ℕ) : ℤ) ∧
          ((∑ r : Fin k, w r * gs r 0 : ℤ) : ZMod p) = 0)),
      (mvPBSLinCombDecodeErrorGame (d := 2) (q := q) (ℓ := 1) (ℓ_ks := 1) (n := 1) (k := k) (p := p)
        1 1 (PMF.pure fun _ => true) (PMF.pure 0) (PMF.pure (10 ^ 9))
        (PMF.pure (fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9,
          fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9))
        (PMF.pure fun _ _ => 10 ^ 9) gs w 0 (0 : ZMod p)).succProbability ≤ 0 :=
    fun {k p q} _ gs w h hgs hgm => by
      simpa only [h, ↓reduceIte] using
        succProbability_mvPBSLinCombDecodeErrorGame_le
          (d := 2) (q := q) (ℓ := 1) (ℓ_ks := 1) (n := 1) (k := k) (p := p) 1 1 0 0 0 0
          (PMF.pure fun _ => true) (PMF.pure 0) (PMF.pure (10 ^ 9))
          (PMF.pure (fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9,
            fun _ _ => Negacyclic.ofCoeffs fun _ => 10 ^ 9))
          (PMF.pure fun _ _ => 10 ^ 9) gs w 0 (0 : ZMod p) 0 0 0 0
          (fun ha => absurd ha h) (fun ha => absurd ha h) (fun ha => absurd ha h)
          hgs (fun hp r hr => False.elim (h ⟨⟨r, hr⟩, hp⟩))
          hgm (fun ha => absurd ha h) (fun ha => absurd ha h) (fun ha => absurd ha h)
          (fun ha => absurd ha h) (fun ha => absurd ha h)
  refine ⟨hle_inact _ _ hw2 (fun _ _ h => absurd rfl h) ⟨fun h => absurd h (by decide),
      fun _ => by simp⟩,
    ?_,
    hle_inact _ _ hw0 (fun _ r => Fin.elim0 r) ⟨fun h => absurd h (by decide),
      fun _ => by simp⟩,
    hle_inact _ _ hp0 (fun h => absurd h (by decide)) ⟨fun _ => rfl,
      fun h => absurd h (by decide)⟩,
    hle_inact _ _ hp1 (fun h => absurd h (by decide)) ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩⟩
  simpa only [hw2, ↓reduceIte] using
    succProbability_mvPBSLinCombDecodeErrorGame_le_of_subgaussian
      (d := 2) (q := 3) (ℓ := 1) (ℓ_ks := 1) (n := 1) (k := 2) (p := 5) 1 1 0 0 0 0
      (PMF.pure fun _ => true) (PMF.pure 0) (PMF.pure (10 ^ 9))
      (fun _ : Unit => (10 ^ 9 : ℤ)) (fun _ _ => PMF.pure ()) 0
      (fun _ : Unit => (10 ^ 9 : ℤ)) (fun _ => PMF.pure ()) 0
      (fun _ _ => 7) 0 0 (0 : ZMod 5) 0 0
      (fun h => absurd h hw2) (fun h => absurd h hw2)
      (fun h => absurd h hw2) (fun h => absurd h hw2) (fun h => absurd h hw2)
      (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
      ⟨fun h => absurd h (by decide), fun _ => by simp⟩
      (fun h => absurd h hw2) (fun h => absurd h hw2) (fun h => absurd h hw2)

end Cslib.Crypto.RLWE.TFHE
