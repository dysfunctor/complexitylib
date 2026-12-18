/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
public import CslibFrontier.Crypto.Game

import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete Smudging, Uniform Multi-Ciphertext Bounds, and Tightness for Threshold RLWE FHE

Provides concrete `ℝ≥0` polynomial noise-smudging bounds (`smudgingError`), exact `< 1` regime
criteria (`mul_smudgingError_lt_one_iff`), uniform `Q`-ciphertext `smudgingError` simulation
corollaries over the shared-key transcript laws in
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation`, 1D exact smudging tightness, and
`B_sm = 0` exact `Game.advantage = 1` sharpness witnesses.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.smudgingError`: concrete `ℝ≥0` polynomial smudging error
  `(d * B_e) / (2 * B_sm + 1)` (with real cast `coe_smudgingError`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.mul_smudgingError_lt_one_iff`: exact `< 1` composition criterion
  `Q * (d * B_e) < 2 * B_sm + 1`.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiReplicated_closeTo`: uniform `Q * smudgingError d B_e B_sm`
  corollaries of `partialDecrypt_multi_closeTo` and `replicated_partialDecrypt_multi_closeTo` from
  `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation`.
* `Cslib.Crypto.RLWE.ThresholdFHE.polySmudging_advantage_eq_of_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.polySmudging_advantage_eq_one_of_ge`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_zeroSmudging_advantage_eq_one`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiReplicated_zeroSmudging_advantage_eq_one`: 1D exact
  tightness and `advantage = 1` breaks.

## Scope

Covers static, non-adaptive, passive (honest-but-curious) transcripts for fixed ciphertexts `cts`,
authorized coalition `S`, and unauthorized coalition `C`. The underlying `Q`-ciphertext transcript
laws (`multiAdditiveReal`, `multiAdditiveSim`, `multiReplicatedReal`, `multiReplicatedSim`) and
heterogeneous sum bounds (`partialDecrypt_multi_closeTo`, `replicated_partialDecrypt_multi_closeTo`)
live in `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation`, where the ideal
simulators are `noncomputable` `PMF`s with no PPT efficiency witness. `smudgingError`, the uniform
`smudgingError` corollaries, and the tightness / `B_sm = 0` witnesses are original formalization
infrastructure building on the cited papers; primary PDFs were not locally inspected for internal
theorem or section locators, and no `CslibFrontierResults/` entries are claimed.

## References

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [M. Ito, A. Saito, and T. Nishizeki, *Multiple Assignment Scheme for Sharing
  Secret*][ItoSaitoNishizeki1993], Journal of Cryptology 1993.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Concrete `ℝ≥0` Smudging Bounds, Multi-Ciphertext Composition, and Tightness -/

/-- Concrete `ℝ≥0` polynomial noise-smudging error `(d * B_e) / (2 * B_sm + 1)`. -/
@[expose] noncomputable def smudgingError (d B_e B_sm : ℕ) : ℝ≥0 :=
  ((d * B_e : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)

/-- Real-valued form of `smudgingError d B_e B_sm`. -/
theorem coe_smudgingError (d B_e B_sm : ℕ) :
    (smudgingError d B_e B_sm : ℝ) = ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) := by
  simp only [smudgingError, NNReal.coe_div, NNReal.coe_natCast]
  push_cast
  rfl

/-- Exact `< 1` regime criterion for `Q`-ciphertext smudging composition `Q * smudgingError`. -/
theorem mul_smudgingError_lt_one_iff (Q d B_e B_sm : ℕ) :
    (Q : ℝ≥0) * smudgingError d B_e B_sm < 1 ↔ Q * (d * B_e) < 2 * B_sm + 1 := by
  have hden : (0 : ℝ≥0) < ((2 * B_sm + 1 : ℕ) : ℝ≥0) := by positivity
  rw [smudgingError, ← mul_div_assoc, div_lt_one hden, ← Nat.cast_mul, Nat.cast_lt]

/-! #### Uniform Multi-Ciphertext (`Q`-Query) `smudgingError` Corollaries -/

/-- Uniform `Q`-ciphertext shared-key additive simulation: `CloseTo` distance is at most
`Q * smudgingError d B_e B_sm`. -/
theorem multiAdditive_closeTo {d q n Q B_e B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiAdditiveReal scale B_sm s cts C)
      (multiAdditiveSim scale B_sm cts targets C hC)
      (((Q : ℝ≥0) * smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) := by
  refine (partialDecrypt_multi_closeTo (B_sm := B_sm) scale s cts targets errs (fun _ => B_e)
    hphase he C hC).mono (le_of_eq ?_)
  simp only [← coe_smudgingError, ENNReal.ofReal_coe_nnreal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast]

/-- Uniform `Q`-ciphertext shared-key replicated-SS simulation: `CloseTo` distance is at most
`Q * smudgingError d B_e B_sm`. -/
theorem multiReplicated_closeTo {Party : Type*} [Fintype Party] [DecidableEq Party]
    {d q Q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    CloseTo (multiReplicatedReal A hempty S hS scale B_sm s cts C)
      (multiReplicatedSim A S hS scale B_sm cts targets C hC)
      (((Q : ℝ≥0) * smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) := by
  refine (replicated_partialDecrypt_multi_closeTo (B_sm := B_sm) A hempty S hS scale s cts targets
    errs (fun _ => B_e) hphase he C hC).mono (le_of_eq ?_)
  simp only [← coe_smudgingError, ENNReal.ofReal_coe_nnreal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast]

/-! #### Exact 1D Smudging Tightness and `≥ 1` Regime Break -/

private theorem polySmudging_1d_succProb_unshifted (B_sm : ℕ) :
    Game.succProbability
      ((polyUniformPMF 1 B_sm).map fun p : Negacyclic ℤ 1 => decide ((B_sm : ℤ) < p.coeffs 0)) =
      0 := by
  have hfalse : (polyUniformPMF 1 B_sm).map
      (fun p : Negacyclic ℤ 1 => decide ((B_sm : ℤ) < p.coeffs 0)) = PMF.pure false := by
    rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun p hp => ?_
    have hbd := (mem_support_polyUniformPMF 1 B_sm p).mp hp 0
    have hnot : ¬ ((B_sm : ℤ) < p.coeffs 0) := by linarith [(abs_le.mp hbd).2]
    simp [hnot]
  rw [hfalse]
  simp [Game.succProbability]

private theorem polySmudging_1d_shifted_true (B_e B_sm : ℕ) :
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let N := 2 * B_sm + 1
    Game.succProbability
      (((polyUniformPMF 1 B_sm).map (· + e)).map fun p => decide ((B_sm : ℤ) < p.coeffs 0)) =
      (((Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card : ℕ) : ℝ≥0) / (N : ℝ≥0) := by
  intro e N
  have : NeZero N := ⟨by positivity⟩
  let pred : ZMod N → Bool := fun x => decide (N ≤ x.val + B_e)
  have hlaw : ((polyUniformPMF 1 B_sm).map (· + e)).map
      (fun p => decide ((B_sm : ℤ) < p.coeffs 0)) =
      (PMF.uniformOfFintype (ZMod N)).map pred := by
    unfold polyUniformPMF sampleBox
    rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    relabel_uniform (Equiv.funUnique (Fin 1) (ZMod N)) with x
    simp only [Function.comp_apply, Equiv.funUnique_apply, Fin.default_eq_zero,
      Negacyclic.coeffs_add, Pi.add_apply, e, pred]
    congr 1
    exact propext (by omega)
  rw [hlaw]
  classical
  have hmass : ((PMF.uniformOfFintype (ZMod N)).map pred) true =
      (((Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := by
    rw [PMF.map_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
    simp only [Set.mem_ofPred_eq, mul_comm]
  ennreal_to_nnreal [Game.succProbability] using hmass

/-- Exact 1D tightness of polynomial noise smudging: for `d = 1` and `B_e ≤ 2 * B_sm + 1`, the
threshold test `p.coeffs 0 > B_sm` achieves exact `Game.advantage = smudgingError 1 B_e B_sm`. -/
theorem polySmudging_advantage_eq_of_le {B_e B_sm : ℕ} (hle : B_e ≤ 2 * B_sm + 1) :
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let test : Negacyclic ℤ 1 → Bool := fun p => decide ((B_sm : ℤ) < p.coeffs 0)
    Game.advantage ((polyUniformPMF 1 B_sm).map test)
        (((polyUniformPMF 1 B_sm).map (· + e)).map test) =
      smudgingError 1 B_e B_sm := by
  intro e test
  set N := 2 * B_sm + 1
  have : NeZero N := ⟨by positivity⟩
  have hcard : (Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card = B_e := by
    have hinj : Set.InjOn (fun x : ZMod N => x.val) (Finset.univ.filter fun x : ZMod N =>
        N ≤ x.val + B_e) := fun x _ y _ h => ZMod.val_injective N h
    have himg : (Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).image ZMod.val =
        Finset.Ico (N - B_e) N := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by omega, ZMod.val_lt x⟩
      · rintro ⟨hk1, hk2⟩
        refine ⟨(k : ZMod N), ?_, ZMod.val_natCast_of_lt hk2⟩
        rw [ZMod.val_natCast_of_lt hk2]
        omega
    rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Ico]
    omega
  rw [Game.advantage, polySmudging_1d_succProb_unshifted, polySmudging_1d_shifted_true, hcard,
    NNReal.nnDist_eq]
  simp [smudgingError]

/-- Exact `= 1` break of 1D smudging outside the `< 1` regime (`2 * B_sm + 1 ≤ B_e`): the threshold
test separates `polyUniformPMF 1 B_sm` from its `+ B_e` shift with `Game.advantage = 1`. -/
theorem polySmudging_advantage_eq_one_of_ge {B_e B_sm : ℕ} (hge : 2 * B_sm + 1 ≤ B_e) :
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let test : Negacyclic ℤ 1 → Bool := fun p => decide ((B_sm : ℤ) < p.coeffs 0)
    Game.advantage ((polyUniformPMF 1 B_sm).map test)
        (((polyUniformPMF 1 B_sm).map (· + e)).map test) = 1 := by
  intro e test
  set N := 2 * B_sm + 1
  have : NeZero N := ⟨by positivity⟩
  have hcard : (Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card = N := by
    have hall : Finset.univ.filter (fun x : ZMod N => N ≤ x.val + B_e) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [hall, Finset.card_univ, ZMod.card]
  rw [Game.advantage, polySmudging_1d_succProb_unshifted, polySmudging_1d_shifted_true, hcard,
    NNReal.nnDist_eq]
  apply NNReal.coe_injective
  push_cast
  simp [N]


/-! #### Zero-Smudging (`B_sm = 0`) Exact `Game.advantage = 1` Breaks -/

private theorem polyUniformPMF_zero_eq_pure (d : ℕ) :
    polyUniformPMF d 0 = PMF.pure 0 := by
  ext p
  rw [polyUniformPMF_apply, PMF.pure_apply]
  by_cases hp : p = 0
  · subst hp; simp
  · have hex : ∃ i : Fin d, ¬ p.coeffs i = 0 := by
      by_contra h
      push Not at h
      exact hp (Negacyclic.ext (funext h))
    simpa [hp] using hex

private theorem piFintype_polyUniformPMF_zero {ι : Type*} [Fintype ι] (d : ℕ) :
    (piFintype fun _ : ι => polyUniformPMF d 0) = PMF.pure (fun _ => 0) := by
  simp_rw [polyUniformPMF_zero_eq_pure]
  ext f
  rw [piFintype_apply, PMF.pure_apply]
  by_cases hf : f = fun _ => 0
  · subst hf; simp
  · rw [ite_eq_right hf]
    obtain ⟨i, hi⟩ : ∃ i : ι, f i ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])

private theorem piFin_pure {Q : ℕ} {α : Type*} (f : Fin Q → α) :
    (PMF.piFin fun k : Fin Q => PMF.pure (f k)) = PMF.pure f := by
  ext g
  rw [PMF.piFin_apply, PMF.pure_apply]
  by_cases h : g = f
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ : ∃ k : Fin Q, g k ≠ f k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [PMF.pure_apply, hk])

private theorem sum_sdiff_erase_pivot {ι G : Type*} [DecidableEq ι] [AddCommMonoid G]
    (D : Finset ι) {p : ι} (hp : p ∈ D) (pivot : G)
    (f : (x : ι) → x ∈ D → x ≠ p → G) :
    (∑ i : ↥D, if hi : i.val = p then pivot else f i.val i.property hi) =
      pivot + ∑ j : ↥(D.erase p),
        f j.val (Finset.mem_erase.mp j.property).2 (Finset.mem_erase.mp j.property).1 := by
  let g : ι → G := fun x => if hx : x ∈ D then if h : x = p then pivot else f x hx h else 0
  calc (∑ i : ↥D, if hi : i.val = p then pivot else f i.val i.property hi)
      = ∑ i ∈ D, g i := by
        rw [← Finset.sum_coe_sort D g]
        exact Finset.sum_congr rfl fun i _ => by simp [g, i.property]
    _ = g p + ∑ j ∈ D.erase p, g j := (Finset.add_sum_erase D g hp).symm
    _ = pivot + ∑ j : ↥(D.erase p),
          f j.val (Finset.mem_erase.mp j.property).2 (Finset.mem_erase.mp j.property).1 := by
        simp only [g, hp, ↓reduceDIte]
        refine congrArg (pivot + ·) ?_
        rw [← Finset.sum_coe_sort (D.erase p) g]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := Finset.mem_erase.mp j.property
        simp [g, hj.1, hj.2]

/-- Typed zero-smudging break for `Q`-ciphertext shared-key additive `n`-of-`n` partial decryption:
when `B_sm = 0` and `(cts k₀).phase s ≠ targets k₀` at some index `k₀ : Fin Q`, combining corrupt
shares and honest partial decryptions distinguishes real from simulated transcripts with exact
`Game.advantage = 1` for every proper coalition `C ≠ Finset.univ`. -/
theorem multiAdditive_zeroSmudging_advantage_eq_one {d q n Q : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (k₀ : Fin Q) (hk₀ : (cts k₀).phase s ≠ targets k₀)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let test : MultiAdditiveView d q Q C → Bool := fun v =>
      decide ((cts k₀).body - (∑ i : C, (cts k₀).mask * v.1 i) -
        (∑ i : ↥(Finset.univ \ C), v.2 k₀ i) ≠ targets k₀)
    Game.advantage ((multiAdditiveReal scale 0 s cts C).map test)
        ((multiAdditiveSim scale 0 cts targets C hC).map test) = 1 := by
  intro test
  have : NeZero n := ⟨fun hn => by
    subst hn
    exact hC (Finset.eq_univ_of_forall fun x => x.elim0)⟩
  have hreal : (multiAdditiveReal scale 0 s cts C).map test = PMF.pure true := by
    unfold multiAdditiveReal
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun shares hsh => ?_
    rw [PMF.pure_map]
    have hsum := ProbComp.sum_sampleAdditiveShares s hsh
    have htot : (∑ i : C, (cts k₀).mask * shares i.val) +
        (∑ i : ↥(Finset.univ \ C), partialScaled scale (cts k₀) (shares i.val) 0) =
        (cts k₀).mask * s := by
      simp_rw [fun i : ↥(Finset.univ \ C) => show partialScaled scale (cts k₀) (shares i.val) 0 =
        (cts k₀).mask * shares i.val by simp [partialScaled]]
      rw [Finset.sum_coe_sort C (fun i => (cts k₀).mask * shares i),
        Finset.sum_coe_sort (Finset.univ \ C) (fun i => (cts k₀).mask * shares i),
        add_comm, Finset.sum_sdiff (Finset.subset_univ C), ← Finset.mul_sum, hsum]
    dsimp only [test]
    rw [sub_sub, htot]
    exact congrArg PMF.pure (decide_eq_true_eq.mpr hk₀)
  have hsim : (multiAdditiveSim scale 0 cts targets C hC).map test = PMF.pure false := by
    unfold multiAdditiveSim
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s_C _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun s_rem _ => ?_
    rw [PMF.pure_map]
    have hhstar : canonicalHonest C hC ∈ Finset.univ \ C := canonicalHonest_mem_sdiff C hC
    have hsum_hon : (∑ i : ↥(Finset.univ \ C),
        if hi : i.val = canonicalHonest C hC then
          (cts k₀).body - targets k₀ - (∑ j : C, (cts k₀).mask * s_C j) -
            (∑ j : ↥((Finset.univ \ C).erase (canonicalHonest C hC)), (cts k₀).mask * s_rem j) +
            castPoly (scale • (0 : Negacyclic ℤ d))
        else partialScaled scale (cts k₀)
          (s_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩) 0) =
        (cts k₀).body - targets k₀ - (∑ j : C, (cts k₀).mask * s_C j) := by
      simp_rw [smul_zero, map_zero, add_zero]
      rw [sum_sdiff_erase_pivot (Finset.univ \ C) hhstar _
        (fun x hx hne' => partialScaled scale (cts k₀)
          (s_rem ⟨x, Finset.mem_erase.mpr ⟨hne', hx⟩⟩) 0)]
      have hrest : (∑ j : ↥((Finset.univ \ C).erase (canonicalHonest C hC)),
          partialScaled scale (cts k₀)
            (s_rem ⟨j.val, Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp j.property).1, (Finset.mem_erase.mp j.property).2⟩⟩) 0) =
          ∑ j : ↥((Finset.univ \ C).erase (canonicalHonest C hC)), (cts k₀).mask * s_rem j :=
        Finset.sum_congr rfl fun j _ => by simp [partialScaled]
      rw [hrest]; abel
    dsimp only [test]
    rw [hsum_hon]
    simp
  rw [hreal, hsim]; simp [Game.advantage, Game.succProbability]

private theorem sum_erase_eq_inter_add_sdiff {Party G : Type*} [DecidableEq Party]
    [AddCommMonoid G] (S C : Finset Party) {p : Party} (hp : p ∈ S \ C) (f : Party → G) :
    ∑ j ∈ S.erase p, f j = (∑ i ∈ S ∩ C, f i) + ∑ i ∈ (S \ C).erase p, f i := by
  rw [← Finset.sum_inter_add_sum_sdiff (S.erase p) C f, Finset.erase_inter,
    Finset.erase_eq_of_notMem fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp h).2,
    Finset.erase_sdiff_comm]

/-- Typed zero-smudging break for `Q`-ciphertext shared-key replicated-SS partial decryption:
when `B_sm = 0` and `(cts k₀).phase s ≠ targets k₀` at some index `k₀ : Fin Q`, combining corrupt
effective shares and honest partial decryptions over `S` achieves exact `Game.advantage = 1`. -/
theorem multiReplicated_zeroSmudging_advantage_eq_one {Party : Type*} [Fintype Party]
    [DecidableEq Party] {d q Q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (k₀ : Fin Q) (hk₀ : (cts k₀).phase s ≠ targets k₀)
    (C : Finset Party) (hC : ¬ A.authorized C) :
    let test : MultiReplicatedView A d q Q S C → Bool := fun v =>
      decide ((cts k₀).body - (∑ i ∈ S ∩ C, (cts k₀).mask *
        if h : i ∈ C then replicatedEffectiveShare A S hS i (v.1 ⟨i, h⟩) else 0) -
        (∑ i : ↥(S \ C), v.2 k₀ i) ≠ targets k₀)
    Game.advantage ((multiReplicatedReal A hempty S hS scale 0 s cts C).map test)
        ((multiReplicatedSim A S hS scale 0 cts targets C hC).map test) = 1 := by
  intro test
  have hreal : (multiReplicatedReal A hempty S hS scale 0 s cts C).map test = PMF.pure true := by
    unfold multiReplicatedReal
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    rw [PMF.pure_map]
    let eff : Party → Negacyclic (ZMod q) d := fun i => replicatedEffectiveShare A S hS i
      ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i)
    have h1 : (∑ i ∈ S ∩ C, (cts k₀).mask * if h : i ∈ C then eff i else 0) =
        ∑ i ∈ S ∩ C, (cts k₀).mask * eff i :=
      Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).2]
    have h2 : (∑ i : ↥(S \ C), partialScaled scale (cts k₀) (eff i.val) 0) =
        ∑ i ∈ S \ C, (cts k₀).mask * eff i := by
      rw [← Finset.sum_coe_sort (S \ C) (fun i => (cts k₀).mask * eff i)]
      exact Finset.sum_congr rfl fun i _ => by simp [partialScaled]
    have hsplit : (∑ i ∈ S ∩ C, (cts k₀).mask * if h : i ∈ C then eff i else 0) +
        (∑ i : ↥(S \ C), partialScaled scale (cts k₀) (eff i.val) 0) = (cts k₀).mask * s := by
      rw [h1, h2, Finset.sum_inter_add_sum_sdiff S C (fun i => (cts k₀).mask * eff i),
        ← Finset.mul_sum, sum_replicatedEffectiveShare A hempty S hS r s]
    dsimp only [test]; rw [sub_sub, hsplit]
    exact congrArg PMF.pure (decide_eq_true_eq.mpr hk₀)
  have hsim : (multiReplicatedSim A S hS scale 0 cts targets C hC).map test = PMF.pure false := by
    unfold multiReplicatedSim
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun vis _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun hid_rem _ => ?_
    rw [PMF.pure_map]
    let hstar := replicatedCanonicalHonest A S hS C hC
    have hhstar : hstar ∈ S \ C := replicatedCanonicalHonest_mem_sdiff A S hS C hC
    let eff := replicatedEff (G := Negacyclic (ZMod q) d) A S hS C hC vis hid_rem
    have h1 : (∑ i ∈ S ∩ C, (cts k₀).mask * if h : i ∈ C then
        replicatedEffectiveShare A S hS i (replicateView A C vis ⟨i, h⟩) else 0) =
        ∑ i ∈ S ∩ C, (cts k₀).mask * eff i := Finset.sum_congr rfl fun i hi => by
      simp only [(Finset.mem_inter.mp hi).2, ↓reduceDIte, eff,
        replicatedEff_replicateView_corrupt_eq A S hS C hC vis hid_rem (Finset.mem_inter.mp hi).2]
    have h2 : (∑ i : ↥(S \ C), if i.val = hstar then (cts k₀).body - targets k₀ -
        (∑ j ∈ S.erase hstar, (cts k₀).mask * eff j) + castPoly (scale • (0 : Negacyclic ℤ d))
        else partialScaled scale (cts k₀) (eff i.val) 0) =
        (cts k₀).body - targets k₀ - (∑ i ∈ S ∩ C, (cts k₀).mask * eff i) := by
      simp_rw [smul_zero, map_zero, add_zero, ← dite_eq_ite]
      rw [sum_sdiff_erase_pivot (S \ C) hhstar _
          (fun i _ _ => partialScaled scale (cts k₀) (eff i) 0),
        Finset.sum_coe_sort ((S \ C).erase hstar) (fun i => partialScaled scale (cts k₀) (eff i) 0),
        sum_erase_eq_inter_add_sdiff S C hhstar (fun j => (cts k₀).mask * eff j)]
      have hrest : (∑ i ∈ (S \ C).erase hstar, partialScaled scale (cts k₀) (eff i) 0) =
          ∑ i ∈ (S \ C).erase hstar, (cts k₀).mask * eff i :=
        Finset.sum_congr rfl fun _ _ => by simp [partialScaled]
      rw [hrest]
      abel
    dsimp only [test]; rw [h1, h2]; simp
  rw [hreal, hsim]; simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.ThresholdFHE
