/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete.Transfers

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.List.Sections
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security Breaks and Re-exported Transfers for RGSW

Re-exports `CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete.Transfers` (scaled CMux-tree
decryption margins, gadget-overflow necessity counterexamples, keyless bijective ciphertext shift,
and finite-control rank-1 `ModuleLWE` transfers) and proves sharp computational and statistical
breaks for base-`2^b` RGSW encryption over `Negacyclic (ZMod q) d`:

* **Strict-PPT noiseless even-modulus parity break** (`rgswNoiselessParityDistinguisher`,
  `isPPT_rgswNoiselessParityDistinguisher`, `succProbability_rgswNoiselessParity_zero`,
  `succProbability_rgswNoiselessParity_one`, `succProbability_rgswNoiselessParity_uniform_le`,
  `advantage_rgswNoiselessParity_zero_one`, `advantage_rgswNoiselessParity_uniform_ge`,
  `not_rgsw_controlWithin_of_noiseless`, `not_rgsw_indistinguishable_of_noiseless`): a uniform
  strict-PPT `ModuleLWE.evalMod2` (`X = 1 mod 2`) parity distinguisher breaks noiseless RGSW for
  even `q` (`2 ∣ q`) and `0 < d` with exact advantage `1 - (1 / 2) ^ (2 * ℓ)` between `0` and
  `1` (and advantage `≥ 1 - 2 * (1 / 2) ^ (2 * ℓ)` against `ModuleLWE.uniformEnsemble`), refuting
  `WithinDistinguisherControl` for an explicit `PolynomiallyBounded` `ControlProfile` and refuting
  asymptotic `ComputationallyIndistinguishable` whenever `∃ᶠ κ, 0 < d κ ∧ 0 < ℓ κ ∧ 2 ∣ q κ`.
* **Exhaustive-search bounded-noise statistical break** (`rgswSecretSearchDistinguisher`,
  `succProbability_rgswSecretSearch_eq_one`, `succProbability_rgswSecretSearch_uniform_le`,
  `advantage_rgswSecretSearch_ge`): a Lean-computable unbounded exhaustive-search distinguisher over
  `(ZMod q)^d` (without any TM/Word-RAM running-time bound) lower-bounds the statistical
  distinguishing advantage between `B_e`-bounded-error RGSW encryptions of `0` and
  `ModuleLWE.uniformEnsemble` by `1 - (((2 * B_e κ + 1) ^ (2 * ℓ κ)) / q κ ^ (2 * ℓ κ - 1)) ^ d κ`
  whenever `0 < ℓ κ`.

## Main definitions

* `Cslib.Crypto.RLWE.rgswNoiselessParityDistinguisher`: uniform strict-PPT noiseless
  even-modulus `X = 1 (mod 2)` parity distinguisher.
* `Cslib.Crypto.RLWE.rgswSecretSearchDistinguisher`: unbounded exhaustive-search bounded-noise
  secret-search distinguisher (no TM running-time bound is proved).

## Main results

* `Cslib.Crypto.RLWE.isPPT_rgswNoiselessParityDistinguisher`,
  `Cslib.Crypto.RLWE.succProbability_rgswNoiselessParity_zero`,
  `Cslib.Crypto.RLWE.succProbability_rgswNoiselessParity_one`,
  `Cslib.Crypto.RLWE.succProbability_rgswNoiselessParity_uniform_le`,
  `Cslib.Crypto.RLWE.advantage_rgswNoiselessParity_zero_one`,
  `Cslib.Crypto.RLWE.advantage_rgswNoiselessParity_uniform_ge`,
  `Cslib.Crypto.RLWE.not_rgsw_controlWithin_of_noiseless`,
  `Cslib.Crypto.RLWE.not_rgsw_indistinguishable_of_noiseless`: strict-PPT noiseless even-modulus
  breaks on RGSW.
* `Cslib.Crypto.RLWE.succProbability_rgswSecretSearch_eq_one`,
  `Cslib.Crypto.RLWE.succProbability_rgswSecretSearch_uniform_le`,
  `Cslib.Crypto.RLWE.advantage_rgswSecretSearch_ge`: exhaustive-search bounded-noise statistical
  lower bounds against `ModuleLWE.uniformEnsemble`.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### Strict-PPT Noiseless Parity Break and Exhaustive Secret-Search Break -/

private def rgswParityWord (ℓ d : ℕ) (sw : List Bool) : Bool :=
  let p := ModuleLWE.sampleDecoder.decode sw
  let aRes := ModuleLWE.entryResidues (2 * ℓ) 1 d
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let bRes := ModuleLWE.chunkResidues (2 * ℓ) d p.2
  let oddSum (cs : List ℕ) : Bool := (cs.countP (fun v => decide (v % 2 = 1))) % 2 == 1
  let allZero := (List.range (2 * ℓ)).all fun k => !oddSum (bRes.getD k [])
  let allEq := (List.range (2 * ℓ)).all fun k =>
    oddSum (bRes.getD k []) == oddSum ((aRes.getD k []).getD 0 [])
  allZero || allEq

/-- Family-indexed strict-PPT RGSW parity distinguisher for noiseless even-modulus instances. -/
def rgswNoiselessParityDistinguisher (ℓ d : ℕ → ℕ) : Crypto.Distinguisher :=
  fun κ sw => pure (rgswParityWord (ℓ κ) (d κ) sw)

private theorem oddSum_polyResidues {d q : ℕ} [NeZero q] (hq2 : 2 ∣ q) (f : Fin d → ZMod q) :
    ((polyResidues f).countP (fun v => decide (v % 2 = 1)) % 2 == 1) =
      decide (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) = 1) := by
  have hcount : ((polyResidues f).countP (fun v => decide (v % 2 = 1)) : ZMod 2) =
      ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) := by
    rw [polyResidues, List.countP_ofFn, Finset.card_filter, Nat.cast_sum, ModuleLWE.evalMod2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ((f i).val : ZMod 2) = ZMod.castHom hq2 (ZMod 2) (f i) := by
      rw [← map_natCast (ZMod.castHom hq2 (ZMod 2)), ZMod.natCast_zmod_val]
    rcases Nat.mod_two_eq_zero_or_one (f i).val with h0 | h1
    · have hc : ((f i).val : ZMod 2) = 0 := by rw [← ZMod.natCast_mod, h0]; rfl
      simp [h0, ← hcast, hc]
    · have hc : ((f i).val : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
      simp [h1, ← hcast, hc]
  have heq : ((polyResidues f).countP (fun v => decide (v % 2 = 1)) % 2 == 1) =
      decide (((polyResidues f).countP (fun v => decide (v % 2 = 1)) : ZMod 2) = 1) := by
    rcases Nat.mod_two_eq_zero_or_one ((polyResidues f).countP (fun v => decide (v % 2 = 1)))
        with hm | hm <;>
      simp [hm, ← ZMod.natCast_mod]
  rw [heq, hcount]

private theorem polyVecResidues_getD {d q m : ℕ} (v : Fin m → Fin d → ZMod q)
    {k : ℕ} (hk : k < m) :
    (polyVecResidues v).getD k [] = polyResidues (v ⟨k, hk⟩) := by
  simp [polyVecResidues, List.getD_eq_getElem?_getD, hk]

private theorem encodeMatrix_col0_getD {d q m : ℕ} (A : Matrix (Fin m) (Fin 1) (Fin d → ZMod q))
    {k : ℕ} (hk : k < m) :
    ((List.ofFn fun i : Fin m => polyVecResidues (A i)).getD k []).getD 0 [] =
      polyResidues (A ⟨k, hk⟩ 0) := by
  simp [List.getD_eq_getElem?_getD, hk, polyVecResidues]

private theorem rgswParityWord_encodeSample {d q ℓ : ℕ} [NeZero q] (hq2 : 2 ∣ q)
    (A : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q))
    (v : Fin (2 * ℓ) → Fin d → ZMod q) :
    rgswParityWord ℓ d (ModuleLWE.encodeSample (A, v)) =
      decide ((∀ k : Fin (2 * ℓ), ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (v k)) = 0) ∨
        (∀ k : Fin (2 * ℓ), ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (v k)) =
          ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (A k 0)))) := by
  unfold rgswParityWord ModuleLWE.encodeSample
  dsimp only
  rw [ModuleLWE.sampleDecoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    ModuleLWE.chunkResidues_flattenPolyVec]
  have hz : ∀ (k : Fin (2 * ℓ)),
      !(((polyResidues (v k)).countP (fun n => decide (n % 2 = 1)) % 2 == 1)) = true ↔
        ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (v k)) = 0 := fun k => by
    rw [oddSum_polyResidues hq2]
    rcases ZMod.eq_zero_or_one (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (v k))) with
        hx | hx <;>
      simp [hx]
  have heq : ∀ (k : Fin (2 * ℓ)),
      ((((polyResidues (v k)).countP (fun n => decide (n % 2 = 1)) % 2 == 1) ==
        ((polyResidues (A k 0)).countP (fun n => decide (n % 2 = 1)) % 2 == 1)) = true) ↔
        ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (v k)) =
          ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (A k 0)) := fun k => by
    rw [oddSum_polyResidues hq2, oddSum_polyResidues hq2]
    rcases ZMod.eq_zero_or_one (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (v k))) with
        hx | hx <;>
      rcases ZMod.eq_zero_or_one (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (A k 0))) with
        hy | hy <;>
      simp [hx, hy]
  refine Bool.eq_iff_iff.mpr ?_
  rw [Bool.or_eq_true, List.all_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · refine Or.inl fun k => (hz k).mp ?_
      have hk := h k.val (List.mem_range.mpr k.isLt)
      rwa [polyVecResidues_getD v k.isLt] at hk
    · refine Or.inr fun k => (heq k).mp ?_
      have hk := h k.val (List.mem_range.mpr k.isLt)
      rwa [polyVecResidues_getD v k.isLt, encodeMatrix_col0_getD A k.isLt] at hk
  · rintro (h | h)
    · refine Or.inl fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [polyVecResidues_getD v hk']
      exact (hz ⟨k, hk'⟩).mpr (h ⟨k, hk'⟩)
    · refine Or.inr fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [polyVecResidues_getD v hk', encodeMatrix_col0_getD A hk']
      exact (heq ⟨k, hk'⟩).mpr (h ⟨k, hk'⟩)

/-- `rgswNoiselessParityDistinguisher` is uniform strict PPT whenever `ℓ` and `d` are unary
polynomial-time computable. -/
theorem isPPT_rgswNoiselessParityDistinguisher {ℓ d : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    IsPPTOn (encProd encUnary encBits) encBool
      fun x => rgswNoiselessParityDistinguisher ℓ d x.1 x.2 := by
  have _ := ModuleLWE.sampleDecoder.computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have _ := hℓ.comp (ComputableInPolyTime.fst encUnary encBits)
  have _ := hd.comp (ComputableInPolyTime.fst encUnary encBits)
  have hword : ComputableInPolyTime (fun x : ℕ × List Bool => rgswParityWord (ℓ x.1) (d x.1) x.2)
      (encProd encUnary encBits) encBool := by
    realize_ppt [rgswParityWord]
  exact hword.isPPTOn

/-- On noiseless (`0` error) RGSW encryptions of `0` with an even modulus `2 ∣ q`,
`rgswNoiselessParityDistinguisher` accepts with probability `1`. -/
theorem succProbability_rgswNoiselessParity_zero (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hq2 : 2 ∣ q κ) :
    Game.succProbability (distinguishingGame
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0) κ)
      (rgswNoiselessParityDistinguisher ℓ d κ)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [distinguishingGame_eq_bind, rgswEncodedEnsemble, rgswCiphertextLaw,
    rgswNoiselessParityDistinguisher, pmf_norm]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₀ _ =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ => ?_
  let C : RGSWCiphertext (d κ) (q κ) (ℓ κ) :=
    ⟨fun j => ⟨a₀ j, a₀ j * s + (2 ^ (j.val * b κ) : ZMod (q κ)) • (-(0 : Negacyclic _ _) * s) + 0⟩,
     fun j => ⟨a₁ j, a₁ j * s + (2 ^ (j.val * b κ) : ZMod (q κ)) • 0 + 0⟩⟩
  change ProbComp.eval (pure (rgswParityWord (ℓ κ) (d κ) (encodeRGSW C))) = PMF.pure true
  rw [ProbComp.eval_pure, encodeRGSW]
  set p := (pairToRGSWEquiv (d κ) (q κ) (ℓ κ)).symm C
  rw [show ModuleLWE.encodeSample p = ModuleLWE.encodeSample (p.1, p.2) from rfl,
    rgswParityWord_encodeSample hq2]
  have hval : ∀ k : Fin (2 * ℓ κ),
      ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) =
        ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.1 k 0)) *
          ModuleLWE.evalMod2 (q κ) (d κ) hq2 s := by
    intro k
    by_cases hk : k.val < ℓ κ
    · have hm : Negacyclic.ofCoeffs (p.2 k) = a₀ ⟨k.val, hk⟩ * s := by
        ext i
        simp [p, C, pairToRGSWEquiv, hk, Negacyclic.coeffs_mul]
      have ha : Negacyclic.ofCoeffs (p.1 k 0) = a₀ ⟨k.val, hk⟩ := by
        simp [p, C, pairToRGSWEquiv, hk]
      rw [hm, ha, ModuleLWE.evalMod2_mul]
    · have hm : Negacyclic.ofCoeffs (p.2 k) = a₁ ⟨k.val - ℓ κ, by omega⟩ * s := by
        ext i
        simp [p, C, pairToRGSWEquiv, hk, Negacyclic.coeffs_mul]
      have ha : Negacyclic.ofCoeffs (p.1 k 0) = a₁ ⟨k.val - ℓ κ, by omega⟩ := by
        simp [p, C, pairToRGSWEquiv, hk]
      rw [hm, ha, ModuleLWE.evalMod2_mul]
  have hor : (∀ k : Fin (2 * ℓ κ),
        ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) = 0) ∨
      (∀ k : Fin (2 * ℓ κ),
        ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) =
          ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.1 k 0))) := by
    rcases ZMod.eq_zero_or_one (ModuleLWE.evalMod2 (q κ) (d κ) hq2 s) with hs | hs
    · exact Or.inl fun k => by rw [hval k, hs, mul_zero]
    · exact Or.inr fun k => by rw [hval k, hs, mul_one]
  simp [hor]

private theorem prob_uniform_forall_eq {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq ι] (P : ι → α → Bool) :
    ((PMF.uniformOfFintype (ι → α)).map fun w => decide (∀ i : ι, P i (w i) = true)) true =
      ∏ i : ι, ((PMF.uniformOfFintype α).map (P i)) true := by
  have hfun : (fun w : ι → α => decide (∀ i : ι, P i (w i) = true)) =
      (fun g : ι → Bool => decide (g = fun _ => true)) ∘ (fun w i => P i (w i)) := by
    funext w
    simp [funext_iff]
  rw [hfun, ← PMF.map_comp, Probability.PMF.map_decide_eq_apply_true,
    ← Probability.PMF.pi_uniformOfFintype, ← Probability.PMF.pi_map, Probability.PMF.pi_apply]

private theorem prob_evalMod2_uniform_eq_half {d q : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (target : ZMod 2) :
    ((PMF.uniformOfFintype (Fin d → ZMod q)).map fun f =>
      decide (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) = target)) true = 1 / 2 := by
  have hre : (PMF.uniformOfFintype (Fin d → ZMod q)).map
      (fun f => decide (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) = target)) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map
        fun a => decide (ModuleLWE.evalMod2 q d hq2 a = target) := by
    relabel_uniform Negacyclic.coeffsEquiv.symm
  rw [hre]
  rcases ZMod.eq_zero_or_one target with rfl | rfl
  · simpa [PMF.map] using ModuleLWE.uniform_evalMod2_zero_prob d q hd hq2
  · have hshift : (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map
        (fun a => decide (ModuleLWE.evalMod2 q d hq2 a = 1)) =
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map
          (fun a => decide (ModuleLWE.evalMod2 q d hq2 a = 0)) := by
      relabel_uniform (Equiv.addRight (1 : Negacyclic (ZMod q) d)) with a
      refine Bool.eq_iff_iff.mpr ?_
      simp only [Equiv.coe_addRight, decide_eq_true_eq, ModuleLWE.evalMod2_add,
        ModuleLWE.evalMod2_one q d hd hq2]
      rcases ZMod.eq_zero_or_one (ModuleLWE.evalMod2 q d hq2 a) with h | h
      · rw [h]; decide
      · rw [h]; decide
    rw [hshift]
    simpa [PMF.map] using ModuleLWE.uniform_evalMod2_zero_prob d q hd hq2

private theorem prob_uniform_all_evalMod2_eq {d q m : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (g : Fin m → ZMod 2) :
    ((PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).map fun v =>
      decide (∀ k : Fin m, ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (v k)) = g k)) true =
      (1 / 2 : ℝ≥0∞) ^ m := by
  have hfac := prob_uniform_forall_eq (fun k (f : Fin d → ZMod q) =>
    decide (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) = g k))
  simp only [decide_eq_true_eq] at hfac
  rw [hfac]
  calc (∏ k : Fin m, ((PMF.uniformOfFintype (Fin d → ZMod q)).map
        fun f => decide (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) = g k)) true)
      = ∏ _k : Fin m, (1 / 2 : ℝ≥0∞) :=
        Finset.prod_congr rfl fun k _ => prob_evalMod2_uniform_eq_half hd hq2 (g k)
    _ = (1 / 2 : ℝ≥0∞) ^ m := by simp

private theorem evalMod2_smul {d q : ℕ} (hq2 : 2 ∣ q) (c : ZMod q)
    (p : Negacyclic (ZMod q) d) :
    ModuleLWE.evalMod2 q d hq2 (c • p) =
      ZMod.castHom hq2 (ZMod 2) c * ModuleLWE.evalMod2 q d hq2 p := by
  simp only [ModuleLWE.evalMod2, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    ← Finset.mul_sum]

private theorem rgswNoiselessOne_parity_body {d q b ℓ : ℕ} (hd : 0 < d) (hq2 : 2 ∣ q)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (s₀ : Negacyclic (ZMod q) d) (k : Fin (2 * ℓ)) :
    let C : RGSWCiphertext d q ℓ :=
      ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (-(1 : Negacyclic _ _) * s₀)⟩,
       fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (1 : Negacyclic _ _)⟩⟩
    ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (((pairToRGSWEquiv d q ℓ).symm C).2 k)) =
      if h : k.val < ℓ then
        (ModuleLWE.evalMod2 q d hq2 (a₀ ⟨k.val, h⟩) +
          ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)) *
            ModuleLWE.evalMod2 q d hq2 s₀
      else
        ModuleLWE.evalMod2 q d hq2 (a₁ ⟨k.val - ℓ, by omega⟩) *
            ModuleLWE.evalMod2 q d hq2 s₀ +
          ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q) := by
  intro C
  by_cases hk : k.val < ℓ
  · have hm : Negacyclic.ofCoeffs (((pairToRGSWEquiv d q ℓ).symm C).2 k) =
        a₀ ⟨k.val, hk⟩ * s₀ + (2 ^ (k.val * b) : ZMod q) • (-s₀) := by
      ext i
      simp [C, pairToRGSWEquiv, hk, Negacyclic.coeffs_mul, Negacyclic.coeffs_smul]
    have hneg : ModuleLWE.evalMod2 q d hq2 (-s₀) = ModuleLWE.evalMod2 q d hq2 s₀ := by
      have hm1 : ZMod.castHom hq2 (ZMod 2) (-1 : ZMod q) = 1 := by rw [map_neg, map_one]; decide
      simpa [hm1, neg_one_smul] using evalMod2_smul hq2 (-1 : ZMod q) s₀
    rw [hm, ModuleLWE.evalMod2_add, ModuleLWE.evalMod2_mul, evalMod2_smul hq2, hneg,
      dite_eq_left hk, add_mul]
  · have hm : Negacyclic.ofCoeffs (((pairToRGSWEquiv d q ℓ).symm C).2 k) =
        a₁ ⟨k.val - ℓ, by omega⟩ * s₀ + (2 ^ ((k.val - ℓ) * b) : ZMod q) • 1 := by
      ext i
      simp [C, pairToRGSWEquiv, hk, Negacyclic.coeffs_mul, Negacyclic.coeffs_smul]
    rw [hm, ModuleLWE.evalMod2_add, ModuleLWE.evalMod2_mul, evalMod2_smul hq2,
      ModuleLWE.evalMod2_one q d hd hq2, mul_one, dite_eq_right hk]

private theorem rgswNoiselessOne_parity_event {d q b ℓ : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (s₀ : Negacyclic (ZMod q) d) :
    let C : RGSWCiphertext d q ℓ :=
      ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (-(1 : Negacyclic _ _) * s₀)⟩,
       fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (1 : Negacyclic _ _)⟩⟩
    rgswParityWord ℓ d (encodeRGSW C) =
      decide (∀ k : Fin (2 * ℓ),
        ModuleLWE.evalMod2 q d hq2
            (Negacyclic.ofCoeffs ((rgswVecSplitEquiv d q ℓ).symm (a₀, a₁) k)) =
          if _ : k.val < ℓ then
            if ModuleLWE.evalMod2 q d hq2 s₀ = 0 then 0
            else ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)
          else ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q)) := by
  intro C
  set p := (pairToRGSWEquiv d q ℓ).symm C
  rw [encodeRGSW, show ModuleLWE.encodeSample p = ModuleLWE.encodeSample (p.1, p.2) from rfl,
    rgswParityWord_encodeSample hq2]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · have hp1 : ∀ k : Fin (2 * ℓ), Negacyclic.ofCoeffs (p.1 k 0) =
        Negacyclic.ofCoeffs ((rgswVecSplitEquiv d q ℓ).symm (a₀, a₁) k) := fun k => by
      by_cases hk : k.val < ℓ <;> simp [p, C, pairToRGSWEquiv, rgswVecSplitEquiv, hk]
    have hpow0 : ZMod.castHom hq2 (ZMod 2) (2 ^ (0 * b) : ZMod q) = 1 := by
      rw [zero_mul, pow_zero, map_one]
    have h0iff : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
    have h1ne : ∀ x : ZMod 2, x + 1 ≠ x := by decide
    refine Bool.eq_iff_iff.mpr ?_
    rcases ZMod.eq_zero_or_one (ModuleLWE.evalMod2 q d hq2 s₀) with hσ | hσ
    · have hnotz : ¬ ∀ k : Fin (2 * ℓ),
          ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (p.2 k)) = 0 := by
        intro hz
        have hz0 := hz ⟨ℓ, by omega⟩
        rw [rgswNoiselessOne_parity_body (b := b) hd hq2 a₀ a₁ s₀,
          dite_eq_right (Nat.lt_irrefl ℓ), hσ, mul_zero, zero_add, Nat.sub_self, hpow0] at hz0
        exact one_ne_zero hz0
      simp only [decide_eq_true_eq, hnotz, false_or, hσ, ite_true]
      refine forall_congr' fun k => ?_
      rw [hp1 k, rgswNoiselessOne_parity_body (b := b) hd hq2 a₀ a₁ s₀]
      by_cases hlt : k.val < ℓ <;> simp [hlt, hσ, eq_comm]
    · have hnoteq : ¬ ∀ k : Fin (2 * ℓ),
          ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (p.2 k)) =
            ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (p.1 k 0)) := by
        intro heq
        have heq0 := heq ⟨0, by omega⟩
        rw [rgswNoiselessOne_parity_body (b := b) hd hq2 a₀ a₁ s₀, hp1,
          rgswVecSplitEquiv, Equiv.coe_fn_symm_mk, dite_eq_left hℓ, dite_eq_left hℓ, hσ,
          mul_one, hpow0] at heq0
        exact h1ne _ heq0
      simp only [decide_eq_true_eq, hnoteq, or_false, hσ,
        ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
      refine forall_congr' fun k => ?_
      rw [rgswNoiselessOne_parity_body (b := b) hd hq2 a₀ a₁ s₀]
      by_cases hlt : k.val < ℓ <;> simp [rgswVecSplitEquiv, hlt, hσ, h0iff]

private theorem prob_rgswNoiselessOne_fixed_secret {d q b ℓ : ℕ} [NeZero q] (hd : 0 < d)
    (hq2 : 2 ∣ q) (s₀ : Negacyclic (ZMod q) d) :
    ((PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₀ =>
      (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₁ =>
        PMF.pure (rgswParityWord ℓ d (encodeRGSW
          ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
              (-(1 : Negacyclic _ _) * s₀)⟩,
           fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
              (1 : Negacyclic _ _)⟩⟩))) true =
      (1 / 2 : ℝ≥0∞) ^ (2 * ℓ) := by
  let target : Fin (2 * ℓ) → ZMod 2 := fun k =>
    if _ : k.val < ℓ then
      if ModuleLWE.evalMod2 q d hq2 s₀ = 0 then 0
      else ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)
    else ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q)
  have hsplit :
      ((PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₀ =>
        (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₁ =>
          PMF.pure (rgswParityWord ℓ d (encodeRGSW
            ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
                (-(1 : Negacyclic _ _) * s₀)⟩,
             fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
                (1 : Negacyclic _ _)⟩⟩))) =
      (PMF.uniformOfFintype (Fin (2 * ℓ) → Fin d → ZMod q)).map
        fun v => decide (∀ k : Fin (2 * ℓ),
          ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (v k)) = target k) := by
    relabel_uniform (rgswVecSplitEquiv d q ℓ).symm with p
    rcases p with ⟨a₀, a₁⟩
    exact congrArg PMF.pure (rgswNoiselessOne_parity_event (b := b) hd hq2 a₀ a₁ s₀)
  rw [hsplit, prob_uniform_all_evalMod2_eq hd hq2]

/-- On noiseless (`0` error) RGSW encryptions of `1` with `0 < d` and an even modulus `2 ∣ q`,
`rgswNoiselessParityDistinguisher` accepts with exact probability `(1 / 2) ^ (2 * ℓ)` (and `1`
when `ℓ = 0`). -/
theorem succProbability_rgswNoiselessParity_one (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    Game.succProbability (distinguishingGame
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1) κ)
      (rgswNoiselessParityDistinguisher ℓ d κ)) = (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) := by
  have htrue :
      (distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 1) κ)
        (rgswNoiselessParityDistinguisher ℓ d κ)) true = (1 / 2 : ℝ≥0∞) ^ (2 * ℓ κ) := by
    simp only [distinguishingGame_eq_bind, rgswEncodedEnsemble, rgswCiphertextLaw,
      rgswNoiselessParityDistinguisher, ProbComp.eval_pure, pmf_norm, Pi.zero_apply, add_zero]
    exact Probability.PMF.bind_apply_of_forall _ fun s =>
      prob_rgswNoiselessOne_fixed_secret (b := b κ) hd hq2 s
  ennreal_to_nnreal [Game.succProbability] using htrue

/-- On `ModuleLWE.uniformEnsemble` with `0 < d` and an even modulus `2 ∣ q`,
`rgswNoiselessParityDistinguisher` accepts with probability at most `2 * (1 / 2) ^ (2 * ℓ)`. -/
theorem succProbability_rgswNoiselessParity_uniform_le (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    Game.succProbability (distinguishingGame
      (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
      (rgswNoiselessParityDistinguisher ℓ d κ)) ≤ 2 * (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) := by
  have hle :
      (distinguishingGame (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
        (rgswNoiselessParityDistinguisher ℓ d κ)) true ≤ 2 * (1 / 2 : ℝ≥0∞) ^ (2 * ℓ κ) := by
    rw [distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble]
    simp only [pmf_norm, rgswNoiselessParityDistinguisher, ProbComp.eval_pure]
    have hrw : ∀ p : Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
        (Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ)),
        rgswParityWord (ℓ κ) (d κ) (ModuleLWE.encodeSample p) =
          decide ((∀ k : Fin (2 * ℓ κ),
              ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) = 0) ∨
            (∀ k : Fin (2 * ℓ κ),
              ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) =
                ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.1 k 0)))) :=
      fun ⟨A, v⟩ => rgswParityWord_encodeSample hq2 A v
    simp_rw [hrw]
    let Mat := Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ))
    let Vec := Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ)
    let pairLaw := PMF.uniformOfFintype (Mat × Vec)
    have hbranch (g : Mat → Fin (2 * ℓ κ) → ZMod 2) :
        (pairLaw.map fun p => decide (∀ k : Fin (2 * ℓ κ),
          ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) = g p.1 k)) true =
          (1 / 2 : ℝ≥0∞) ^ (2 * ℓ κ) := by
      dsimp only [pairLaw]
      rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
      refine Probability.PMF.bind_apply_of_forall _ fun A => ?_
      rw [PMF.map_comp]
      exact prob_uniform_all_evalMod2_eq hd hq2 (g A)
    have h1 := hbranch fun _ _ => 0
    have h2 := hbranch fun A k =>
      ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (A k 0))
    have hunion :
        (pairLaw.map fun p => decide ((∀ k : Fin (2 * ℓ κ),
            ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) = 0) ∨
          (∀ k : Fin (2 * ℓ κ),
            ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) =
              ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.1 k 0))))) true ≤
          (pairLaw.map fun p => decide (∀ k : Fin (2 * ℓ κ),
            ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) = 0)) true +
            (pairLaw.map fun p => decide (∀ k : Fin (2 * ℓ κ),
              ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) =
                ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.1 k 0)))) true :=
      Cslib.Probability.PMF.map_true_le_add pairLaw fun p _ hp => by simpa using hp
    exact hunion.trans (by rw [h1, h2, ← two_mul])
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Exact distinguishing advantage `1 - (1 / 2) ^ (2 * ℓ κ)` of
`rgswNoiselessParityDistinguisher` between noiseless encryptions of `0` and `1` for `0 < d κ`
and even modulus `2 ∣ q κ` (evaluating to `0` at `ℓ κ = 0`). -/
theorem advantage_rgswNoiselessParity_zero_one (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 0) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ))
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 1) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ)) =
      1 - (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) := by
  have h0 := succProbability_rgswNoiselessParity_zero d q b ℓ secret hq2
  have h1 := succProbability_rgswNoiselessParity_one d q b ℓ secret hd hq2
  rw [Game.succProbability_eq_one_iff] at h0
  rw [h0, Game.advantage_pure_true_left, Game.failProbability_eq, h1]

/-- Lower bound `1 - 2 * (1 / 2) ^ (2 * ℓ κ)` on the distinguishing advantage of
`rgswNoiselessParityDistinguisher` between noiseless encryptions of `0` and
`ModuleLWE.uniformEnsemble` (truncated to `0` in `ℝ≥0` when `ℓ κ = 0`). -/
theorem advantage_rgswNoiselessParity_uniform_ge (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    1 - 2 * (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) ≤
      Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 0) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ))
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
          (rgswNoiselessParityDistinguisher ℓ d κ)) := by
  have h0 := succProbability_rgswNoiselessParity_zero d q b ℓ secret hq2
  have hu := succProbability_rgswNoiselessParity_uniform_le d q ℓ hd hq2
  rw [Game.succProbability_eq_one_iff] at h0
  rw [h0, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hu 1

/-- Single schedule-fixed polynomial `ControlProfile` refuting `WithinDistinguisherControl` on
noiseless RGSW encryptions of `0` vs `1` whenever `0 < d κ`, `2 ∣ q κ`, and
`ε κ B < 1 - (1 / 2) ^ (2 * ℓ κ)`. -/
theorem not_rgsw_controlWithin_of_noiseless {ℓ d : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (q b : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
        {κ : ℕ} (_hd_pos : 0 < d κ) (_hq2 : 2 ∣ q κ) {ε : ℕ → ControlProfile → ℝ≥0},
        ε κ B < 1 - (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) →
        ¬ Game.IndistinguishableWithin
          (fun D k => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
              (fun _ => 0) k) (D k))
          (fun D k => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
              (fun _ => 1) k) (D k))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_rgswNoiselessParityDistinguisher hℓ hd)
  exact ⟨B, hB, fun q b _ secret κ hd_pos hq2 ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B (rgswNoiselessParityDistinguisher ℓ d)
      (hw κ) (by rwa [advantage_rgswNoiselessParity_zero_one d q b ℓ secret hd_pos hq2])⟩

/-- Asymptotic noiseless even-modulus RGSW refutation: for unary-polytime `ℓ` and `d` with
infinitely many `κ` satisfying `0 < d κ`, `0 < ℓ κ`, and `2 ∣ q κ`, noiseless RGSW encryptions of
`0` and `1` are not `ComputationallyIndistinguishable` (for any secret law). -/
theorem not_rgsw_indistinguishable_of_noiseless (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < d κ ∧ 0 < ℓ κ ∧ 2 ∣ q κ) :
    ¬ ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0))
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1)) := by
  intro hind
  have hnegl := hind (rgswNoiselessParityDistinguisher ℓ d)
    (isPPT_rgswNoiselessParityDistinguisher hℓ hd)
  refine not_negligible_of_frequently_ge (c := (3 / 4 : ℝ≥0)) (by norm_num) ?_ hnegl
  refine hfreq.mono fun κ ⟨hd_pos, hℓ_pos, hqk⟩ => ?_
  rw [advantage_rgswNoiselessParity_zero_one d q b ℓ secret hd_pos hqk]
  have hpow : (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) ≤ 1 / 4 := by
    have hexp : 2 ≤ 2 * ℓ κ := by omega
    calc (1 / 2 : ℝ≥0) ^ (2 * ℓ κ)
        ≤ (1 / 2 : ℝ≥0) ^ 2 := pow_le_pow_of_le_one zero_le (by norm_num) hexp
      _ = 1 / 4 := by norm_num
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have h34 : (1 : ℝ≥0) - 1 / 4 = 3 / 4 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub h14]
    norm_num
  exact h34 ▸ tsub_le_tsub_left hpow 1

private def inZModBall (B q : ℕ) (z : ZMod q) : Bool :=
  decide (|z.valMinAbs| ≤ B)

private theorem inZModBall_intCast {B q : ℕ} [NeZero q] {e : ℤ} (he : |e| ≤ B) :
    inZModBall B q (e : ZMod q) = true :=
  decide_eq_true ((ZMod.abs_valMinAbs_intCast_le e).trans he)

private theorem card_filter_inZModBall_le (B q : ℕ) [NeZero q] :
    (Finset.univ.filter fun z : ZMod q => inZModBall B q z = true).card ≤ 2 * B + 1 := by
  have hsub : (Finset.univ.filter fun z : ZMod q => inZModBall B q z = true) ⊆
      (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (Int.cast : ℤ → ZMod q) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inZModBall, decide_eq_true_eq] at hz
    exact Finset.mem_image.mpr
      ⟨z.valMinAbs, Finset.mem_Icc.mpr (abs_le.mp hz), ZMod.coe_valMinAbs z⟩
  have hcard : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card ≤ 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard)

private def matchesSecretRow (d q B_e : ℕ) (a b s : List ℕ) : Bool :=
  let diff := subResidues q b (negacyclicMulResidues d q a s)
  (List.range d).all fun i => decide (|valMinAbsResidue q (diff.getD i 0)| ≤ B_e)

private def rgswSecretSearchWord (ℓ d q B_e : ℕ) (sw : List Bool) : Bool :=
  let p := ModuleLWE.sampleDecoder.decode sw
  let aRes := ModuleLWE.entryResidues (2 * ℓ) 1 d
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let bRes := ModuleLWE.chunkResidues (2 * ℓ) d p.2
  (List.replicate d (List.range q)).sections.any fun s =>
    (List.range (2 * ℓ)).all fun k =>
      matchesSecretRow d q B_e ((aRes.getD k []).getD 0 []) (bRes.getD k []) s

/-- Unbounded exhaustive-search bounded-noise RGSW statistical distinguisher parameterized by
`(ℓ, d, q, B_e)` (no TM/Word-RAM running-time bound is proved). -/
def rgswSecretSearchDistinguisher (ℓ d q B_e : ℕ → ℕ) : Crypto.Distinguisher :=
  fun κ sw => pure (rgswSecretSearchWord (ℓ κ) (d κ) (q κ) (B_e κ) sw)

private theorem matchesSecretRow_polyResidues {d q B_e : ℕ} [NeZero q]
    (a v s : Fin d → ZMod q) :
    matchesSecretRow d q B_e (polyResidues a) (polyResidues v) (polyResidues s) =
      decide (∀ i : Fin d, inZModBall B_e q (v i - negacyclicMul a s i) = true) := by
  have ha : polyResidues a = List.ofFn fun i => (a i).val := rfl
  have hs : polyResidues s = List.ofFn fun i => (s i).val := rfl
  have hp : polyResidues (negacyclicMul a s) = List.ofFn fun i => (negacyclicMul a s i).val := rfl
  rw [matchesSecretRow]
  dsimp only
  rw [ha, hs, negacyclicMulResidues_ofFn (NeZero.pos q), ← hp, subResidues_polyResidues]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, inZModBall]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    have hget : (polyResidues (v - negacyclicMul a s)).getD i.val 0 =
        (v i - negacyclicMul a s i).val := by
      simp [polyResidues, List.getD_eq_getElem?_getD, i.isLt]
    rwa [hget, valMinAbsResidue_val] at hi
  · intro h i hi
    have hget : (polyResidues (v - negacyclicMul a s)).getD i 0 =
        (v ⟨i, hi⟩ - negacyclicMul a s ⟨i, hi⟩).val := by
      simp [polyResidues, List.getD_eq_getElem?_getD, hi]
    rw [hget, valMinAbsResidue_val]
    exact h ⟨i, hi⟩

private theorem rgswSecretSearchWord_encodeSample {d q ℓ B_e : ℕ} [NeZero q]
    (A : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q))
    (v : Fin (2 * ℓ) → Fin d → ZMod q) :
    rgswSecretSearchWord ℓ d q B_e (ModuleLWE.encodeSample (A, v)) =
      decide (∃ s : Fin d → ZMod q, ∀ (k : Fin (2 * ℓ)) (i : Fin d),
        inZModBall B_e q (v k i - negacyclicMul (A k 0) s i) = true) := by
  unfold rgswSecretSearchWord ModuleLWE.encodeSample
  dsimp only
  rw [ModuleLWE.sampleDecoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    ModuleLWE.chunkResidues_flattenPolyVec]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Cslib.ForMathlib.List.mem_sections_replicate]
  constructor
  · rintro ⟨sL, ⟨hlen, hlt⟩, hall⟩
    let s : Fin d → ZMod q := fun i => (sL[i.val]'(by omega) : ZMod q)
    have hsRes : polyResidues s = sL := by
      refine List.ext_getElem (by simp [polyResidues, hlen]) fun i hi _ => ?_
      have hi' : i < d := by simpa [polyResidues] using hi
      simp only [polyResidues, List.getElem_ofFn, s]
      exact ZMod.val_natCast_of_lt (hlt _ (List.getElem_mem _))
    refine ⟨s, fun k i => ?_⟩
    have hk := hall k.val k.isLt
    rw [encodeMatrix_col0_getD A k.isLt, polyVecResidues_getD v k.isLt, ← hsRes,
      matchesSecretRow_polyResidues] at hk
    exact (of_decide_eq_true hk) i
  · rintro ⟨s, hs⟩
    refine ⟨polyResidues s, ⟨by simp [polyResidues], fun x hx => ?_⟩, fun k hk => ?_⟩
    · simp only [polyResidues, List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact ZMod.val_lt _
    · rw [encodeMatrix_col0_getD A hk, polyVecResidues_getD v hk, matchesSecretRow_polyResidues]
      exact decide_eq_true fun i => hs ⟨k, hk⟩ i

/-- On `B_e`-bounded-error RGSW encryptions of `0`, `rgswSecretSearchDistinguisher` accepts with
probability `1`. -/
theorem succProbability_rgswSecretSearch_eq_one (d q b ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (errInt₀ errInt₁ : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic ℤ (d κ)))
    {κ : ℕ}
    (he₀ : ∀ e₀ ∈ (errInt₀ κ).support, ∀ j i, |(e₀ j).coeffs i| ≤ B_e κ)
    (he₁ : ∀ e₁ ∈ (errInt₁ κ).support, ∀ j i, |(e₁ j).coeffs i| ≤ B_e κ) :
    Game.succProbability (distinguishingGame
      (rgswEncodedEnsemble d q b ℓ secret
        (fun k => (errInt₀ k).map fun e j => castPoly (e j))
        (fun k => (errInt₁ k).map fun e j => castPoly (e j))
        (fun _ => 0) κ)
      (rgswSecretSearchDistinguisher ℓ d q B_e κ)) = 1 := by
  rw [Game.succProbability_eq_one_iff, distinguishingGame_eq_bind, rgswEncodedEnsemble,
    rgswCiphertextLaw_eq_rgswEncrypt]
  simp only [pmf_norm, rgswSecretSearchDistinguisher, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₀ _ =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ =>
        Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₀ he0 =>
          Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₁ he1 => ?_
  set C := rgswEncrypt (b κ) s (0 : Negacyclic (ZMod (q κ)) (d κ)) a₀ a₁ e₀ e₁
  set p := (pairToRGSWEquiv (d κ) (q κ) (ℓ κ)).symm C
  rw [encodeRGSW, show ModuleLWE.encodeSample p = ModuleLWE.encodeSample (p.1, p.2) from rfl,
    rgswSecretSearchWord_encodeSample]
  congr 1
  refine decide_eq_true ⟨s.coeffs, fun k i => ?_⟩
  by_cases hk : k.val < ℓ κ
  · have hdiff : p.2 k i - negacyclicMul (p.1 k 0) s.coeffs i =
        ((e₀ ⟨k.val, hk⟩).coeffs i : ZMod (q κ)) := by
      have hm : p.2 k = (a₀ ⟨k.val, hk⟩ * s + castPoly (e₀ ⟨k.val, hk⟩)).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, rgswEncrypt_maskPart]
      have ha : p.1 k 0 = (a₀ ⟨k.val, hk⟩).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, rgswEncrypt_maskPart]
      rw [hm, ha, Negacyclic.coeffs_add, Negacyclic.coeffs_mul]
      simp [castPoly]
    rw [hdiff]
    exact inZModBall_intCast (he₀ e₀ he0 ⟨k.val, hk⟩ i)
  · have hdiff : p.2 k i - negacyclicMul (p.1 k 0) s.coeffs i =
        ((e₁ ⟨k.val - ℓ κ, by omega⟩).coeffs i : ZMod (q κ)) := by
      have hm : p.2 k = (a₁ ⟨k.val - ℓ κ, by omega⟩ * s +
          castPoly (e₁ ⟨k.val - ℓ κ, by omega⟩)).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, rgswEncrypt_bodyPart]
      have ha : p.1 k 0 = (a₁ ⟨k.val - ℓ κ, by omega⟩).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, rgswEncrypt_bodyPart]
      rw [hm, ha, Negacyclic.coeffs_add, Negacyclic.coeffs_mul]
      simp [castPoly]
    rw [hdiff]
    exact inZModBall_intCast (he₁ e₁ he1 ⟨k.val - ℓ κ, by omega⟩ i)

private theorem prob_uniform_inZModBall_le {q B_e : ℕ} [NeZero q] :
    ((PMF.uniformOfFintype (ZMod q)).map (inZModBall B_e q)) true ≤
      ((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) := by
  rw [Probability.PMF.uniformOfFintype_map_apply, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  gcongr
  exact card_filter_inZModBall_le B_e q

private theorem prob_uniform_inZModBall_rows_le {d q ℓ B_e : ℕ} [NeZero q]
    (s : Fin d → ZMod q) :
    ((PMF.uniformOfFintype
        (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))).map
      fun p => decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
        inZModBall B_e q (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true ≤
      (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) ^ (2 * ℓ * d) := by
  let Mat := Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q)
  let Vec := Fin (2 * ℓ) → Fin d → ZMod q
  change ((PMF.uniformOfFintype (Mat × Vec)).map fun p =>
    decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
      inZModBall B_e q (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true ≤ _
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun A => ?_
  rw [PMF.map_comp]
  let shift : Vec ≃ Vec := Equiv.subRight (fun k i => negacyclicMul (A k 0) s i)
  have hshift :
      ((PMF.uniformOfFintype Vec).map (fun p => decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
        inZModBall B_e q (p k i - negacyclicMul (A k 0) s i) = true))) =
      (PMF.uniformOfFintype (Fin (2 * ℓ) × Fin d → ZMod q)).map fun w =>
        decide (∀ idx : Fin (2 * ℓ) × Fin d, inZModBall B_e q (w idx) = true) := by
    relabel_uniform (shift.trans (Equiv.curry (Fin (2 * ℓ)) (Fin d) (ZMod q)).symm) with v
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq, Equiv.trans_apply, shift, Equiv.subRight_apply, Prod.forall]
    rfl
  change ((PMF.uniformOfFintype Vec).map (fun v => decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
    inZModBall B_e q (v k i - negacyclicMul (A k 0) s i) = true))) true ≤ _
  rw [hshift, prob_uniform_forall_eq (fun (_ : Fin (2 * ℓ) × Fin d) z => inZModBall B_e q z)]
  calc (∏ _idx : Fin (2 * ℓ) × Fin d,
        ((PMF.uniformOfFintype (ZMod q)).map (inZModBall B_e q)) true)
      ≤ ∏ _idx : Fin (2 * ℓ) × Fin d, (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) :=
        Finset.prod_le_prod fun _ _ => prob_uniform_inZModBall_le
    _ = (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) ^ (2 * ℓ * d) := by
        simp [Fintype.card_prod]

/-- On `ModuleLWE.uniformEnsemble`, `rgswSecretSearchDistinguisher` accepts with probability at
most `(q κ ^ d κ) * (((2 * B_e κ + 1) / q κ) ^ (2 * ℓ κ * d κ))`. -/
theorem succProbability_rgswSecretSearch_uniform_le (d q ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) :
    Game.succProbability (distinguishingGame
      (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
      (rgswSecretSearchDistinguisher ℓ d q B_e κ)) ≤
      (q κ : ℝ≥0) ^ d κ * (((2 * B_e κ + 1 : ℕ) : ℝ≥0) / (q κ : ℝ≥0)) ^ (2 * ℓ κ * d κ) := by
  have hle :
      (distinguishingGame (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
        (rgswSecretSearchDistinguisher ℓ d q B_e κ)) true ≤
      ((q κ : ℝ≥0) ^ d κ : ℝ≥0∞) *
        ((((2 * B_e κ + 1 : ℕ) : ℝ≥0∞) / (q κ : ℝ≥0∞)) ^ (2 * ℓ κ * d κ)) := by
    rw [distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble]
    simp only [pmf_norm, rgswSecretSearchDistinguisher, ProbComp.eval_pure]
    have hrw : ∀ p : Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
        (Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ)),
        rgswSecretSearchWord (ℓ κ) (d κ) (q κ) (B_e κ) (ModuleLWE.encodeSample p) =
          decide (∃ s : Fin (d κ) → ZMod (q κ), ∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
            inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true) :=
      fun ⟨A, v⟩ => rgswSecretSearchWord_encodeSample A v
    simp_rw [hrw]
    let pairLaw := PMF.uniformOfFintype
      (Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
        (Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ)))
    have hunion := Cslib.Probability.PMF.map_true_le_sum pairLaw
      (Finset.univ : Finset (Fin (d κ) → ZMod (q κ)))
      (E := fun p => decide (∃ s : Fin (d κ) → ZMod (q κ),
        ∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
          inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true))
      (F := fun s p => decide (∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
        inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true))
      fun p _ hp => by
        obtain ⟨s, hs⟩ := of_decide_eq_true hp
        exact ⟨s, Finset.mem_univ s, decide_eq_true hs⟩
    calc (pairLaw.map fun p => decide (∃ s : Fin (d κ) → ZMod (q κ),
          ∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
            inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true
        ≤ ∑ s : Fin (d κ) → ZMod (q κ),
            (pairLaw.map fun p => decide (∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
              inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true :=
          hunion
      _ ≤ ∑ _s : Fin (d κ) → ZMod (q κ),
            (((2 * B_e κ + 1 : ℕ) : ℝ≥0∞) / (q κ : ℝ≥0∞)) ^ (2 * ℓ κ * d κ) :=
          Finset.sum_le_sum fun s _ => prob_uniform_inZModBall_rows_le s
      _ = ((q κ : ℝ≥0) ^ d κ : ℝ≥0∞) *
            ((((2 * B_e κ + 1 : ℕ) : ℝ≥0∞) / (q κ : ℝ≥0∞)) ^ (2 * ℓ κ * d κ)) := by
          simp [ZMod.card]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Simplified exhaustive-search statistical advantage lower bound for `0 < ℓ κ`: the advantage
of `rgswSecretSearchDistinguisher` distinguishing `B_e`-bounded-error RGSW encryptions of `0`
against `ModuleLWE.uniformEnsemble` is at least
`1 - (((2 * B_e κ + 1) ^ (2 * ℓ κ)) / q κ ^ (2 * ℓ κ - 1)) ^ d κ`. -/
theorem advantage_rgswSecretSearch_ge (d q b ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (errInt₀ errInt₁ : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic ℤ (d κ)))
    {κ : ℕ} (hℓ : 0 < ℓ κ)
    (he₀ : ∀ e₀ ∈ (errInt₀ κ).support, ∀ j i, |(e₀ j).coeffs i| ≤ B_e κ)
    (he₁ : ∀ e₁ ∈ (errInt₁ κ).support, ∀ j i, |(e₁ j).coeffs i| ≤ B_e κ) :
    1 - (((2 * B_e κ + 1 : ℕ) : ℝ≥0) ^ (2 * ℓ κ) / (q κ : ℝ≥0) ^ (2 * ℓ κ - 1)) ^ d κ ≤
      Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret
            (fun k => (errInt₀ k).map fun e j => castPoly (e j))
            (fun k => (errInt₁ k).map fun e j => castPoly (e j))
            (fun _ => 0) κ)
          (rgswSecretSearchDistinguisher ℓ d q B_e κ))
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
          (rgswSecretSearchDistinguisher ℓ d q B_e κ)) := by
  have h1 := succProbability_rgswSecretSearch_eq_one d q b ℓ B_e secret errInt₀ errInt₁ he₀ he₁
  have hu := succProbability_rgswSecretSearch_uniform_le d q ℓ B_e κ
  have hq0 : (q κ : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (q κ))
  have hrw : (q κ : ℝ≥0) ^ d κ * (((2 * B_e κ + 1 : ℕ) : ℝ≥0) / (q κ : ℝ≥0)) ^ (2 * ℓ κ * d κ) =
      (((2 * B_e κ + 1 : ℕ) : ℝ≥0) ^ (2 * ℓ κ) / (q κ : ℝ≥0) ^ (2 * ℓ κ - 1)) ^ d κ := by
    have hexp : 2 * ℓ κ * d κ = (2 * ℓ κ - 1) * d κ + d κ := by
      cases h2 : 2 * ℓ κ with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    have hqpow : (q κ : ℝ≥0) ^ (2 * ℓ κ * d κ) =
        (q κ : ℝ≥0) ^ ((2 * ℓ κ - 1) * d κ) * (q κ : ℝ≥0) ^ d κ := by
      rw [hexp, pow_add]
    have hne : (q κ : ℝ≥0) ^ d κ ≠ 0 := pow_ne_zero _ hq0
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, hqpow, mul_comm ((q κ : ℝ≥0) ^ d κ),
      ← div_div, div_mul_cancel₀ _ hne]
  rw [hrw] at hu
  rw [Game.succProbability_eq_one_iff] at h1
  rw [h1, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hu 1

end Cslib.Crypto.RLWE
