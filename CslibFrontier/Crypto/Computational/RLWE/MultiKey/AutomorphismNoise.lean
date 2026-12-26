/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Automorphism
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Multi-Key Galois Automorphisms

Extends `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Automorphism.lean` with probabilistic
1-round smudged decoding-error games, union bounds, independent sub-Gaussian key/error-tail
specializations, exact `= 1` noise-shift and target-mismatch sharpness, and packed SIMD slot
rotation/swap game equivalences for `n`-party non-interactive multi-key Galois automorphisms over
BFV, BGV, and CKKS (background: [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [Hoeffding1963], [SmartVercauteren2014],
[Vershynin2018]):

1. **Shared automorphism key-sampling law (`mkAutKeysLaw`)**: draws uniform key-switching masks
   `a_rot` and party rotation-key error tables `e_rot ← rotErrLaw`, scales each error polynomial by
   `(η : ℤ)`, and forms each party's key-switching key from `τ_g(s i)` to `s i` via `kskEncrypt`.
2. **Multi-key BFV automorphism error game (`mkAutBFVDecodeErrorGame`)**: proves the `d = 0 ∨ t = 1`
   and `t = 1` zero-failure theorems, guarded two-tail union bound
   (`if d = 0 ∨ t = 1 then 0 else (if n = 0 then 0 else δ_rot) + δ_e`), sub-Gaussian
   specialization, exact `= 1` overflow-shift sharpness, and `RingEquiv` game equalities for packed
   SIMD row rotation (`SlotBatching.batchEquiv_galois_five_pow`) and conjugation swap
   (`SlotBatching.batchEquiv_galois_swap`).
3. **Multi-key BGV automorphism error game (`mkAutBGVDecodeErrorGame`)**: proves the `d = 0 ∨ t = 1`
   and `t = 1` zero-failure theorems, guarded two-tail union bound
   (`if d = 0 ∨ t = 1 then 0 else (if n = 0 then 0 else δ_rot) + δ_e`), sub-Gaussian
   specialization, exact `= 1` overflow-shift sharpness, and `RingEquiv` game equalities for packed
   SIMD row rotation and conjugation swap.
4. **Multi-key CKKS slot-rotation error game (`mkAutCKKSDecodeErrorGame`)**: proves the `m = 0`
   zero-failure theorem, guarded two-tail union bound, sub-Gaussian specialization, and exact `= 1`
   target-mismatch sharpness for `g = Nat.powMod 5 step (2 * 2 ^ m)`.

## Scope

* All decoding-error games draw key-switching masks and `n`-party ciphertext masks uniformly from
  `Negacyclic (ZMod q) d` (requiring `[NeZero q]`), independent per-party smudging polynomials from
  `PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n`, and arbitrary caller-supplied secret, rotation
  key-error, and ciphertext-error `PMF`s.
* Reuses `mkAutomorphKeySwitch`, `mkAutomorphNoiseBound`, `mkAutomorphKeySwitch_bfvDecrypt_eq`,
  `mkAutomorphKeySwitch_bgvDecrypt_eq`, and `mkAutomorphKeySwitch_ckksDecrypt_error_le` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Automorphism.lean`,
  `galoisAutomorph_injective` from `CslibFrontier/Crypto/Computational/RLWE/Automorphism.lean`,
  `Negacyclic.abs_one_coeffs_le` from `CslibFrontier/Foundations/Algebra/Negacyclic.lean`,
  `mem_support_iid_polyUniform` from `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Noise.lean`,
  `ThresholdFHE.toOuterMeasure_bind_tail_le`, `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp`
  from `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Noise.lean`, and
  `RLWE.toOuterMeasure_polyOfCoeffLaw_le` / `RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le` from
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`.
* Coprimality, budget, `0 < t` (for both BFV and BGV), and error-tail/sub-Gaussian premises are
  guarded by `d ≠ 0 → t ≠ 1 →` for BFV/BGV and `m ≠ 0 →` for CKKS (except `hM` and `hE`, which
  quantify over `Fin (2 ^ m / 2)` and are vacuous at `m = 0`), with the upper bounds collapsing to
  `0` on `d = 0 ∨ t = 1` and `m = 0`. Decomposition (`q ≤ 2 ^ (ℓ * b)`) and rotation-key
  tail/sub-Gaussian premises are additionally guarded on `n ≠ 0 →`, with `δ_rot` omitted at
  `n = 0`. Sub-Gaussian corollaries require no positivity premise on `σ_rot, σ_e : ℝ≥0`: at `σ = 0`,
  Lean's real division yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial
  upper bound.
* Computational RLWE key-hiding, adaptive `IND-CPA^D` queries, RNS decompositions, and multi-key
  bootstrapping are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkAutKeysLaw`: sampling law for `n`-party non-interactive Galois
  automorphism key-switching keys at noise scale `η` with uniform masks.
* `Cslib.Crypto.RLWE.MultiKey.mkAutBFVDecodeErrorGame`: 1-round smudged decoding-error game for
  `mkAutomorphKeySwitch` on a joint fresh `n`-party multi-key BFV ciphertext.
* `Cslib.Crypto.RLWE.MultiKey.mkAutBGVDecodeErrorGame`: 1-round smudged decoding-error game for
  `mkAutomorphKeySwitch` on a joint fresh `n`-party multi-key BGV ciphertext.
* `Cslib.Crypto.RLWE.MultiKey.mkAutCKKSDecodeErrorGame`: 1-round smudged approximate
  decoding-error game for multi-key CKKS slot rotation `g = Nat.powMod 5 step (2 * 2 ^ m)` on a
  joint fresh `n`-party ciphertext.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBFVDecodeErrorGame_eq_zero_of_deg`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBFVDecodeErrorGame_t_one`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBFVDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBFVDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBFVDecodeErrorGame_shift_eq_one`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutBFVDecodeErrorGame_batchEquiv_rot_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutBFVDecodeErrorGame_batchEquiv_swap_eq`: boundary, union-bound,
  sub-Gaussian, shift-sharpness, and SIMD rotation/swap game results for multi-key BFV.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBGVDecodeErrorGame_eq_zero_of_deg`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBGVDecodeErrorGame_t_one`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBGVDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBGVDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutBGVDecodeErrorGame_shift_eq_one`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutBGVDecodeErrorGame_batchEquiv_rot_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkAutBGVDecodeErrorGame_batchEquiv_swap_eq`: boundary, union-bound,
  sub-Gaussian, shift-sharpness, and SIMD rotation/swap game results for multi-key BGV.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutCKKSDecodeErrorGame_zero`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutCKKSDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutCKKSDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkAutCKKSDecodeErrorGame_eq_one`: boundary,
  union-bound, sub-Gaussian, and exact `= 1` target-mismatch results for multi-key CKKS.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
  Variables*][Hoeffding1963], Journal of the American Statistical Association 58(301), pp. 13–30,
  1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, 71(1), pp. 57–81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Shared Automorphism Key-Sampling Law and Tail Helper -/

/-- Sampling law for `n`-party non-interactive Galois automorphism keys at noise scale `η`: draws
uniform key-switching masks `a_rot` and error tables `e_rot ← rotErrLaw`, scales each error
polynomial by `(η : ℤ)`, and forms each party's key from `τ_g(s i)` to `s i` via `kskEncrypt`. -/
@[expose] noncomputable def mkAutKeysLaw {n d q ℓ : ℕ} [NeZero q] (η b g : ℕ) (hg : Odd g)
    (s : Fin n → Negacyclic (ZMod q) d)
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) :
    PMF (Fin n → KeySwitchKey d q ℓ) :=
  (Probability.PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)).bind fun a_rot =>
    rotErrLaw.map fun e_rot i =>
      kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i) fun j => (η : ℤ) • e_rot i j

private theorem mkAutKeysLaw_bind {n d q ℓ : ℕ} [NeZero q] (η b g : ℕ) (hg : Odd g)
    (s : Fin n → Negacyclic (ZMod q) d) (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    {β : Type*} (k : (Fin n → KeySwitchKey d q ℓ) → PMF β) :
    (mkAutKeysLaw η b g hg s rotErrLaw).bind k =
      (Probability.PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)).bind
        fun a_rot => rotErrLaw.bind fun e_rot =>
          k fun i => kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i)
            fun j => (η : ℤ) • e_rot i j := by
  simp only [mkAutKeysLaw, pmf_norm, Function.comp_def]

private theorem toOuterMeasure_mkAut_bind_le {n d q ℓ B_rot B_e B_sm : ℕ} [NeZero q]
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (errLaw : PMF (Negacyclic ℤ d))
    (ev : Set Bool) (δ_rot δ_e : ℝ≥0)
    (hδrot : n ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e)
    (f : (Fin n → Negacyclic (ZMod q) d) → (Fin n → Fin ℓ → Negacyclic (ZMod q) d) →
      (Fin n → Fin ℓ → Negacyclic ℤ d) → (Fin n → Negacyclic (ZMod q) d) → Negacyclic ℤ d →
      (Fin n → Negacyclic ℤ d) → Bool)
    (hgood : ∀ s a_rot e_rot a e e_sm,
      (∀ i j r, |(e_rot i j).coeffs r| ≤ (B_rot : ℤ)) →
      (∀ l, |e.coeffs l| ≤ (B_e : ℤ)) → (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      f s a_rot e_rot a e e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (Probability.PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)).bind
        fun a_rot => rotErrLaw.bind fun e_rot =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) d)).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
                _root_.PMF.pure (f s a_rot e_rot a e e_sm)).toOuterMeasure ev ≤
      (((if n = 0 then 0 else δ_rot) + δ_e : ℝ≥0) : ℝ≥0∞) := by
  have hinner : ∀ s a_rot e_rot,
      (∀ i j r, |(e_rot i j).coeffs r| ≤ (B_rot : ℤ)) →
      ((Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
            _root_.PMF.pure (f s a_rot e_rot a e e_sm)).toOuterMeasure ev ≤ (δ_e : ℝ≥0∞) :=
    fun s a_rot e_rot hrot =>
      Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le errLaw _
          (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) ev (err := 0) hδe fun e he => by
          have hzero := ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp
            (p := (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (f s a_rot e_rot a e e_sm)) (good := fun b => b ∉ ev) fun b hb => by
            obtain ⟨e_sm, hsm, hbe⟩ := (_root_.PMF.mem_support_bind_iff _ _ _).mp hb
            rw [_root_.PMF.mem_support_pure_iff] at hbe
            exact hbe ▸ hgood s a_rot e_rot a e e_sm hrot he (mem_support_iid_polyUniform hsm)
          rwa [show {x | ¬ x ∉ ev} = ev from Set.ext fun _ => not_not] at hzero).trans (by simp)
  refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ ev fun s =>
    Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a_rot => ?_
  by_cases hn : n = 0
  · subst hn
    simpa only [↓reduceIte, zero_add] using
      Probability.PMF.toOuterMeasure_bind_le rotErrLaw _ ev fun e_rot =>
        hinner s a_rot e_rot fun i => Fin.elim0 i
  · simpa only [hn, ↓reduceIte] using
      ThresholdFHE.toOuterMeasure_bind_tail_le rotErrLaw _
        (fun e_rot => ∀ i j r, |(e_rot i j).coeffs r| ≤ (B_rot : ℤ)) ev (err := δ_e) (hδrot hn)
        (hinner s a_rot)

private theorem mkAut_batchEquiv_ne_iff {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (g : ℕ) (hg : Odd g)
    (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (htarg : ∀ row col, SlotBatching.batchEquiv hm ζ hprim
      (galoisAutomorph g hg ((SlotBatching.batchEquiv hm ζ hprim).symm u)) row col = u' row col)
    (x : Negacyclic (ZMod t) (2 ^ m)) :
    x ≠ galoisAutomorph g hg ((SlotBatching.batchEquiv hm ζ hprim).symm u) ↔
      ∃ row col, SlotBatching.batchEquiv hm ζ hprim x row col ≠ u' row col := by
  have heq : galoisAutomorph g hg ((SlotBatching.batchEquiv hm ζ hprim).symm u) =
      (SlotBatching.batchEquiv hm ζ hprim).symm u' :=
    (SlotBatching.batchEquiv hm ζ hprim).injective (by
      rw [RingEquiv.apply_symm_apply]
      funext row col
      exact htarg row col)
  rw [heq]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    exact hne ((SlotBatching.batchEquiv hm ζ hprim).injective (by
      rw [RingEquiv.apply_symm_apply]
      funext row col
      exact hall row col))
  · rintro ⟨row, col, hne⟩ hx
    rw [hx, RingEquiv.apply_symm_apply] at hne
    exact hne rfl

/-! ### 2. Multi-Key BFV Automorphism Decoding-Error Games -/

/-- Probabilistic 1-round smudged decoding-error game for `mkAutomorphKeySwitch` on a joint fresh
`n`-party multi-key BFV ciphertext: draws party secrets `s ← secretLaw`, rotation keys
`rks ← mkAutKeysLaw 1 b g hg s rotErrLaw`, uniform per-party masks `a : Fin n → _`, input error
`e ← errLaw`, and `n` independent smudging polynomials, and tests whether `bfvDecrypt` fails to
recover `τ_g(m)`. -/
@[expose] noncomputable def mkAutBFVDecodeErrorGame {n d t q ℓ : ℕ} [NeZero q] (b B_sm g : ℕ)
    (hg : Odd g) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (mkAutKeysLaw 1 b g hg s rotErrLaw).bind fun rks =>
      (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
            let ct : MKCiphertext n d q :=
              ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e)⟩
            let ct' := mkAutomorphKeySwitch b ℓ g hg rks ct
            _root_.PMF.pure (decide
              (bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i)) ≠
                galoisAutomorph g hg m))

private theorem succProbability_mkAut_subsingleton_eq_zero {n d t q ℓ : ℕ} [NeZero q]
    (η b B_sm g : ℕ) (hg : Odd g) (hdeg : d = 0 ∨ t = 1)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (f : (Fin n → Negacyclic (ZMod q) d) → (Fin n → KeySwitchKey d q ℓ) →
      (Fin n → Negacyclic (ZMod q) d) → Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) →
      Negacyclic (ZMod t) d) (target : Negacyclic (ZMod t) d) :
    Game.succProbability (secretLaw.bind fun s =>
      (mkAutKeysLaw η b g hg s rotErrLaw).bind fun rks =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) d)).bind fun a =>
          errLaw.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (decide (f s rks a e e_sm ≠ target))) = 0 := by
  have hne : ∀ x : Negacyclic (ZMod t) d, x ≠ target → False := fun x h => h (by
    ext i
    rcases hdeg with rfl | rfl
    · exact Fin.elim0 i
    · exact Subsingleton.elim _ _)
  simp only [Game.succProbability, decide_eq_false (fun h => hne _ h), _root_.PMF.bind_const,
    _root_.PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

private theorem succProbability_mkAut_le_of_deg_or_good {n d t q ℓ B_rot B_e B_sm : ℕ} [NeZero q]
    (η b g : ℕ) (hg : Odd g)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (errLaw : PMF (Negacyclic ℤ d))
    (f : (Fin n → Negacyclic (ZMod q) d) → (Fin n → KeySwitchKey d q ℓ) →
      (Fin n → Negacyclic (ZMod q) d) → Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) →
      Negacyclic (ZMod t) d) (target : Negacyclic (ZMod t) d)
    {δ_rot δ_e : ℝ≥0}
    (hδrot : d ≠ 0 → t ≠ 1 → n ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : d ≠ 0 → t ≠ 1 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e)
    (hgood : d ≠ 0 → t ≠ 1 → ∀ s (a_rot : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
      (e_rot : Fin n → Fin ℓ → Negacyclic ℤ d) a e e_sm,
      (∀ i j r, |(e_rot i j).coeffs r| ≤ (B_rot : ℤ)) →
      (∀ l, |e.coeffs l| ≤ (B_e : ℤ)) → (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      f s (fun i => kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i)
        fun j => (η : ℤ) • e_rot i j) a e e_sm = target) :
    Game.succProbability (secretLaw.bind fun s =>
      (mkAutKeysLaw η b g hg s rotErrLaw).bind fun rks =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) d)).bind fun a =>
          errLaw.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (decide (f s rks a e e_sm ≠ target))) ≤
      if d = 0 ∨ t = 1 then 0 else (if n = 0 then 0 else δ_rot) + δ_e := by
  by_cases hdeg : d = 0 ∨ t = 1
  · simp only [hdeg, ↓reduceIte]
    exact (succProbability_mkAut_subsingleton_eq_zero η b B_sm g hg hdeg secretLaw rotErrLaw
      errLaw f target).le
  push Not at hdeg
  obtain ⟨hd0, ht1⟩ := hdeg
  simp only [hd0, ht1, or_self, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [mkAutKeysLaw_bind]
  refine toOuterMeasure_mkAut_bind_le (B_rot := B_rot) (B_e := B_e) (B_sm := B_sm)
    secretLaw rotErrLaw errLaw {true} δ_rot δ_e (hδrot hd0 ht1) (hδe hd0 ht1) _
    fun s a_rot e_rot a e e_sm hrot he hsm => ?_
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, hgood hd0 ht1 s a_rot e_rot a e e_sm
    hrot he hsm, ne_eq, not_true_eq_false, not_false_eq_true]

/-- On subsingleton plaintexts (`d = 0 ∨ t = 1`), `mkAutBFVDecodeErrorGame` fails with probability
`0`. -/
theorem succProbability_mkAutBFVDecodeErrorGame_eq_zero_of_deg {n d t q ℓ : ℕ} [NeZero q]
    (b B_sm g : ℕ) (hg : Odd g) (hdeg : d = 0 ∨ t = 1)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    (mkAutBFVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw m).succProbability = 0 :=
  succProbability_mkAut_subsingleton_eq_zero 1 b B_sm g hg hdeg secretLaw rotErrLaw errLaw _ _

/-- At `t = 1`, `Negacyclic (ZMod 1) d` is a subsingleton, so `mkAutBFVDecodeErrorGame` fails with
probability `0`. -/
theorem succProbability_mkAutBFVDecodeErrorGame_t_one {n d q ℓ : ℕ} [NeZero q] (b B_sm g : ℕ)
    (hg : Odd g) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod 1) d) :
    (mkAutBFVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw m).succProbability = 0 :=
  succProbability_mkAutBFVDecodeErrorGame_eq_zero_of_deg b B_sm g hg (Or.inr rfl) secretLaw
    rotErrLaw errLaw m

/-- Guarded two-tail union bound for `mkAutBFVDecodeErrorGame`: coprimality, budget, `0 < t`, and
error-tail premises are guarded on `d ≠ 0 → t ≠ 1 →`, decomposition and `hδrot` are additionally
guarded on `n ≠ 0 →`, and the bound collapses to `0` on `d = 0 ∨ t = 1` (omitting `δ_rot` at
`n = 0`). -/
theorem succProbability_mkAutBFVDecodeErrorGame_le {n d t q ℓ b B_rot B_e B_sm g : ℕ}
    [NeZero q] (ht : d ≠ 0 → t ≠ 1 → 0 < t) (hg : Odd g)
    (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime g d)
    (hq_decomp : d ≠ 0 → t ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t * (B_e + mkAutomorphNoiseBound n d b ℓ B_rot + n * B_sm) +
        (q % t) * (t - 1)) < q)
    {δ_rot δ_e : ℝ≥0}
    (hδrot : d ≠ 0 → t ≠ 1 → n ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : d ≠ 0 → t ≠ 1 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkAutBFVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else (if n = 0 then 0 else δ_rot) + δ_e :=
  succProbability_mkAut_le_of_deg_or_good (B_rot := B_rot) (B_e := B_e) (B_sm := B_sm)
    1 b g hg secretLaw rotErrLaw errLaw _ _ hδrot hδe
    fun hd0 ht1 s a_rot e_rot a e e_sm hrot he hsm => by
      have : NeZero t := ⟨(ht hd0 ht1).ne'⟩
      simpa only [Nat.cast_one, one_smul] using
        mkAutomorphKeySwitch_bfvDecrypt_eq b ℓ B_rot B_e B_sm g hg (hcop hd0 ht1)
          (hq_decomp hd0 ht1) s
          (fun i => kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i)
            fun j => ((1 : ℕ) : ℤ) • e_rot i j)
          e_rot
          (fun i => by
            simpa only [Nat.cast_one, one_smul] using
              isKSK_kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i) (e_rot i))
          hrot ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e)⟩
          m e e_sm (by simp [MKCiphertext.phase]) he hsm (hbudget hd0 ht1)

/-- Sub-Gaussian decoding-failure upper bound for `mkAutBFVDecodeErrorGame` under independent
sub-Gaussian coordinate laws for rotation keys (`σ_rot`, guarded on `n ≠ 0 →`) and input errors
(`σ_e`). -/
theorem succProbability_mkAutBFVDecodeErrorGame_le_of_subgaussian
    {n d t q ℓ b B_rot B_e B_sm g : ℕ} [NeZero q]
    {Ω_rot Ω_e : Type*} [Finite Ω_rot] [Finite Ω_e]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (ht : d ≠ 0 → t ≠ 1 → 0 < t) (hg : Odd g)
    (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime g d)
    (hq_decomp : d ≠ 0 → t ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (val_rot : Ω_rot → ℤ) (μ_rot : (Fin n × Fin ℓ) × Fin d → PMF Ω_rot) (σ_rot : ℝ≥0)
    (hsub_rot : d ≠ 0 → t ≠ 1 → n ≠ 0 → ∀ ikr,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot ikr).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin d → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : d ≠ 0 → t ≠ 1 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t * (B_e + mkAutomorphNoiseBound n d b ℓ B_rot + n * B_sm) +
        (q % t) * (t - 1)) < q) :
    Game.succProbability (mkAutBFVDecodeErrorGame b B_sm g hg secretLaw
      ((Probability.PMF.pi μ_rot).map fun ω i k =>
        Negacyclic.ofCoeffs fun r => val_rot (ω ((i, k), r)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l)) m) ≤
      if d = 0 ∨ t = 1 then 0 else
        (if n = 0 then 0 else Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_rot + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) :=
  succProbability_mkAutBFVDecodeErrorGame_le ht hg hcop hq_decomp secretLaw _ _ m hbudget
    (fun hd0 ht1 hn0 => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le μ_rot val_rot σ_rot B_rot
          (hsub_rot hd0 ht1 hn0))
    (fun hd0 ht1 => RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hd0 ht1))

/-- Exact `= 1` overflow-shift sharpness for `mkAutBFVDecodeErrorGame`: shifting `errLaw` by
`(BFV.delta q t : ℤ) • BFV.plainLift δm` with `δm ≠ 0` forces every supported sample to decrypt to
`τ_g(m + δm) ≠ τ_g(m)`. -/
theorem succProbability_mkAutBFVDecodeErrorGame_shift_eq_one
    {n d t q ℓ b B_rot B_e B_sm g : ℕ} [NeZero t] [NeZero q]
    (hg : Odd g) (hcop : Nat.Coprime g d) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m δm : Negacyclic (ZMod t) d) (hδm : δm ≠ 0)
    (hbudget : 2 * (t * (B_e + q % t + mkAutomorphNoiseBound n d b ℓ B_rot + n * B_sm) +
      (q % t) * (t - 1)) < q)
    (hδrot : n ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_rot : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (mkAutBFVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw
      (errLaw.map (· + e_shift)) m).succProbability = 1 := by
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkAutBFVDecodeErrorGame
  simp only [mkAutKeysLaw_bind, Nat.cast_one, one_smul, _root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkAut_bind_le (B_rot := B_rot) (B_e := B_e) (B_sm := B_sm)
    secretLaw rotErrLaw errLaw {false} 0 0 hδrot hδe _
    fun s a_rot e_rot a e e_sm hrot he hsm => ?_).trans (by simp)
  obtain ⟨hv_ph, hv_bd⟩ := BFV.phase_encrypt_add_shift (0 : Negacyclic (ZMod q) d) 0 e he m δm
  have hdec := mkAutomorphKeySwitch_bfvDecrypt_eq b ℓ B_rot (B_e + q % t) B_sm g hg hcop
    hq_decomp s
    (fun i => kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i) (e_rot i))
    e_rot (fun i => isKSK_kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i) (e_rot i))
    hrot
    ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + (e + e_shift))⟩
    (m + δm) _ e_sm
    (by simpa [e_shift, MKCiphertext.phase, BFV.encrypt, Ciphertext.phase] using hv_ph) hv_bd hsm
    hbudget
  have hne : galoisAutomorph g hg (m + δm) ≠ galoisAutomorph g hg m := fun h =>
    hδm (add_eq_left.mp (galoisAutomorph_injective hg hcop h))
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec, ne_eq, hne,
    not_false_eq_true]

/-- Exact game equality linking `mkAutBFVDecodeErrorGame` at `g = Nat.powMod 5 step (2 * 2 ^ m)` to
the SIMD row-rotation failure event `∃ row col, batchEquiv (bfvDecrypt ...) row col ≠ u row (rotCol
step col)`. -/
theorem mkAutBFVDecodeErrorGame_batchEquiv_rot_eq {n m t q ℓ : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b B_sm step : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    let g := Nat.powMod 5 step (2 * 2 ^ m)
    let hg := odd_powMod_five m step
    let mU := (SlotBatching.batchEquiv hm ζ hprim).symm u
    mkAutBFVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw mU =
      secretLaw.bind fun s =>
        (mkAutKeysLaw 1 b g hg s rotErrLaw).bind fun rks =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                let ct : MKCiphertext n (2 ^ m) q :=
                  ⟨a, (∑ i, a i * s i) +
                    castPoly ((BFV.delta q t : ℤ) • BFV.plainLift mU + e)⟩
                let ct' := mkAutomorphKeySwitch b ℓ g hg rks ct
                _root_.PMF.pure (decide (∃ row col,
                  SlotBatching.batchEquiv hm ζ hprim
                    (bfvDecrypt t ct' fun i => mkPartial 1 ct' i (s i) (e_sm i)) row col ≠
                      u row (SlotBatching.rotCol step col))) := by
  intro g hg mU
  have hiff := mkAut_batchEquiv_ne_iff hm ζ hprim g hg u
    (fun row col => u row (SlotBatching.rotCol step col)) fun row col => by
      rw [galoisAutomorph_powMod_five, SlotBatching.batchEquiv_galois_five_pow,
        RingEquiv.apply_symm_apply]
  simp only [mkAutBFVDecodeErrorGame, mU, hiff]

/-- Exact game equality linking `mkAutBFVDecodeErrorGame` at `g = 2 * 2 ^ m - 1` to the SIMD
row-swap failure event `∃ row col, batchEquiv (bfvDecrypt ...) row col ≠ u row.rev col`. -/
theorem mkAutBFVDecodeErrorGame_batchEquiv_swap_eq {n m t q ℓ : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b B_sm : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    let g := 2 * 2 ^ m - 1
    let hg := odd_two_mul_two_pow_sub_one m
    let mU := (SlotBatching.batchEquiv hm ζ hprim).symm u
    mkAutBFVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw mU =
      secretLaw.bind fun s =>
        (mkAutKeysLaw 1 b g hg s rotErrLaw).bind fun rks =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                let ct : MKCiphertext n (2 ^ m) q :=
                  ⟨a, (∑ i, a i * s i) +
                    castPoly ((BFV.delta q t : ℤ) • BFV.plainLift mU + e)⟩
                let ct' := mkAutomorphKeySwitch b ℓ g hg rks ct
                _root_.PMF.pure (decide (∃ row col,
                  SlotBatching.batchEquiv hm ζ hprim
                    (bfvDecrypt t ct' fun i => mkPartial 1 ct' i (s i) (e_sm i)) row col ≠
                      u row.rev col)) := by
  intro g hg mU
  have hiff := mkAut_batchEquiv_ne_iff hm ζ hprim g hg u
    (fun row col => u row.rev col) fun row col => by
      rw [SlotBatching.batchEquiv_galois_swap, RingEquiv.apply_symm_apply]
  simp only [mkAutBFVDecodeErrorGame, mU, hiff]

/-! ### 3. Multi-Key BGV Automorphism Decoding-Error Games -/

/-- Probabilistic 1-round smudged decoding-error game for `mkAutomorphKeySwitch` on a joint fresh
`n`-party multi-key BGV ciphertext: draws party secrets `s ← secretLaw`, `η = t` rotation keys
`rks ← mkAutKeysLaw t b g hg s rotErrLaw`, uniform per-party masks `a : Fin n → _`, input error
`e ← errLaw`, and `n` independent smudging polynomials, and tests whether `bgvDecrypt` fails to
recover `τ_g(m)`. -/
@[expose] noncomputable def mkAutBGVDecodeErrorGame {n d t q ℓ : ℕ} [NeZero q] (b B_sm g : ℕ)
    (hg : Odd g) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (mkAutKeysLaw t b g hg s rotErrLaw).bind fun rks =>
      (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
            let ct : MKCiphertext n d q :=
              ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly m + (t : ℤ) • e)⟩
            let ct' := mkAutomorphKeySwitch b ℓ g hg rks ct
            _root_.PMF.pure (decide
              (bgvDecrypt t ct' (fun i => mkPartial t ct' i (s i) (e_sm i)) ≠
                galoisAutomorph g hg m))

/-- On subsingleton plaintexts (`d = 0 ∨ t = 1`), `mkAutBGVDecodeErrorGame` fails with probability
`0`. -/
theorem succProbability_mkAutBGVDecodeErrorGame_eq_zero_of_deg {n d t q ℓ : ℕ} [NeZero q]
    (b B_sm g : ℕ) (hg : Odd g) (hdeg : d = 0 ∨ t = 1)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    (mkAutBGVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw m).succProbability = 0 :=
  succProbability_mkAut_subsingleton_eq_zero t b B_sm g hg hdeg secretLaw rotErrLaw errLaw _ _

/-- At `t = 1`, `Negacyclic (ZMod 1) d` is a subsingleton, so `mkAutBGVDecodeErrorGame` fails with
probability `0`. -/
theorem succProbability_mkAutBGVDecodeErrorGame_t_one {n d q ℓ : ℕ} [NeZero q] (b B_sm g : ℕ)
    (hg : Odd g) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod 1) d) :
    (mkAutBGVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw m).succProbability = 0 :=
  succProbability_mkAutBGVDecodeErrorGame_eq_zero_of_deg b B_sm g hg (Or.inr rfl) secretLaw
    rotErrLaw errLaw m

/-- Guarded two-tail union bound for `mkAutBGVDecodeErrorGame`: coprimality, budget, `0 < t`, and
error-tail premises are guarded on `d ≠ 0 → t ≠ 1 →`, decomposition and `hδrot` are additionally
guarded on `n ≠ 0 →`, and the bound collapses to `0` on `d = 0 ∨ t = 1` (omitting `δ_rot` at
`n = 0`). -/
theorem succProbability_mkAutBGVDecodeErrorGame_le {n d t q ℓ b B_rot B_e B_sm g : ℕ}
    [NeZero q] (ht : d ≠ 0 → t ≠ 1 → 0 < t) (hg : Odd g)
    (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime g d)
    (hq_decomp : d ≠ 0 → t ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * ((t / 2 + t * B_e) + t * mkAutomorphNoiseBound n d b ℓ B_rot + t * n * B_sm) < q)
    {δ_rot δ_e : ℝ≥0}
    (hδrot : d ≠ 0 → t ≠ 1 → n ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : d ≠ 0 → t ≠ 1 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkAutBGVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else (if n = 0 then 0 else δ_rot) + δ_e :=
  succProbability_mkAut_le_of_deg_or_good (B_rot := B_rot) (B_e := B_e) (B_sm := B_sm)
    t b g hg secretLaw rotErrLaw errLaw _ _ hδrot hδe
    fun hd0 ht1 s a_rot e_rot a e e_sm hrot he hsm => by
      have : NeZero t := ⟨(ht hd0 ht1).ne'⟩
      exact mkAutomorphKeySwitch_bgvDecrypt_eq b ℓ B_rot (t / 2 + t * B_e) B_sm g hg
        (hcop hd0 ht1) (hq_decomp hd0 ht1) s
        (fun i => kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i)
          fun j => (t : ℤ) • e_rot i j)
        e_rot
        (fun i => isKSK_kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i)
          fun j => (t : ℤ) • e_rot i j)
        hrot ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly m + (t : ℤ) • e)⟩
        (centerLiftPoly m + (t : ℤ) • e) m e_sm (by simp [MKCiphertext.phase])
        (by simp only [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
        (BGV.abs_encrypt_phase_le m he) hsm (hbudget hd0 ht1)

/-- Sub-Gaussian decoding-failure upper bound for `mkAutBGVDecodeErrorGame` under independent
sub-Gaussian coordinate laws for rotation keys (`σ_rot`, guarded on `n ≠ 0 →`) and input errors
(`σ_e`). -/
theorem succProbability_mkAutBGVDecodeErrorGame_le_of_subgaussian
    {n d t q ℓ b B_rot B_e B_sm g : ℕ} [NeZero q]
    {Ω_rot Ω_e : Type*} [Finite Ω_rot] [Finite Ω_e]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (ht : d ≠ 0 → t ≠ 1 → 0 < t) (hg : Odd g)
    (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime g d)
    (hq_decomp : d ≠ 0 → t ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (val_rot : Ω_rot → ℤ) (μ_rot : (Fin n × Fin ℓ) × Fin d → PMF Ω_rot) (σ_rot : ℝ≥0)
    (hsub_rot : d ≠ 0 → t ≠ 1 → n ≠ 0 → ∀ ikr,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot ikr).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin d → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : d ≠ 0 → t ≠ 1 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * ((t / 2 + t * B_e) + t * mkAutomorphNoiseBound n d b ℓ B_rot + t * n * B_sm) < q) :
    Game.succProbability (mkAutBGVDecodeErrorGame b B_sm g hg secretLaw
      ((Probability.PMF.pi μ_rot).map fun ω i k =>
        Negacyclic.ofCoeffs fun r => val_rot (ω ((i, k), r)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l)) m) ≤
      if d = 0 ∨ t = 1 then 0 else
        (if n = 0 then 0 else Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_rot + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) :=
  succProbability_mkAutBGVDecodeErrorGame_le ht hg hcop hq_decomp secretLaw _ _ m hbudget
    (fun hd0 ht1 hn0 => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le μ_rot val_rot σ_rot B_rot
          (hsub_rot hd0 ht1 hn0))
    (fun hd0 ht1 => RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hd0 ht1))

/-- Exact `= 1` overflow-shift sharpness for `mkAutBGVDecodeErrorGame`: shifting `errLaw` by
`((q / t : ℕ) : ℤ) • 1` when `0 < d` and `¬ t ∣ q` (`0 < t` derived from `hbudget`) forces every
supported sample to decrypt to `τ_g(m) - (q : ZMod t) • 1 ≠ τ_g(m)`. -/
theorem succProbability_mkAutBGVDecodeErrorGame_shift_eq_one
    {n d t q ℓ b B_rot B_e B_sm g : ℕ} [NeZero q]
    (hd : 0 < d) (hdvd : ¬ t ∣ q) (hg : Odd g) (hcop : Nat.Coprime g d)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * ((t / 2 + t * B_e + q % t) + t * mkAutomorphNoiseBound n d b ℓ B_rot +
      t * n * B_sm) < q)
    (hδrot : n ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_rot : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    (mkAutBGVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw
      (errLaw.map (· + e_shift)) m).succProbability = 1 := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun ht0 => by
    subst ht0
    simp only [Nat.zero_div, zero_mul, Nat.zero_add, Nat.mod_zero] at hbudget
    omega
  have : NeZero t := ⟨ht.ne'⟩
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkAutBGVDecodeErrorGame
  simp only [mkAutKeysLaw_bind, _root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkAut_bind_le (B_rot := B_rot) (B_e := B_e) (B_sm := B_sm)
    secretLaw rotErrLaw errLaw {false} 0 0 hδrot hδe _
    fun s a_rot e_rot a e e_sm hrot he hsm => ?_).trans (by simp)
  obtain ⟨hph0, hmv, hvb⟩ := BGV.phase_encrypt_add_shift (0 : Negacyclic (ZMod q) d) 0 e 1 he
    Negacyclic.abs_one_coeffs_le m
  have hdec := mkAutomorphKeySwitch_bgvDecrypt_eq b ℓ B_rot (t / 2 + t * B_e + q % t) B_sm g hg
    hcop hq_decomp s
    (fun i => kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i)
      fun j => (t : ℤ) • e_rot i j)
    e_rot
    (fun i => isKSK_kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i)
      fun j => (t : ℤ) • e_rot i j)
    hrot ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly m + (t : ℤ) • (e + e_shift))⟩ _ _ e_sm
    (by
      rw [MKCiphertext.phase]
      dsimp only
      rw [add_sub_cancel_left]
      exact (BGV.phase_encrypt t (0 : Negacyclic (ZMod q) d) 0 (e + e_shift) m).symm.trans
        hph0) hmv hvb hsm hbudget
  have hne : galoisAutomorph g hg (m - (q : ZMod t) • castPoly (1 : Negacyclic ℤ d)) ≠
      galoisAutomorph g hg m := by
    rw [map_sub, galoisAutomorph_smul, map_one, map_one]
    exact BGV.sub_natSmul_ne_self_of_not_dvd (q := q) (galoisAutomorph g hg m)
      (1 : Negacyclic (ZMod t) d) ⟨0, hd⟩ (by simp [Negacyclic.coeffs_one]) hdvd
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec, ne_eq, hne,
    not_false_eq_true]

/-- Exact game equality linking `mkAutBGVDecodeErrorGame` at `g = Nat.powMod 5 step (2 * 2 ^ m)` to
the SIMD row-rotation failure event. -/
theorem mkAutBGVDecodeErrorGame_batchEquiv_rot_eq {n m t q ℓ : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b B_sm step : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    let g := Nat.powMod 5 step (2 * 2 ^ m)
    let hg := odd_powMod_five m step
    let mU := (SlotBatching.batchEquiv hm ζ hprim).symm u
    mkAutBGVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw mU =
      secretLaw.bind fun s =>
        (mkAutKeysLaw t b g hg s rotErrLaw).bind fun rks =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                let ct : MKCiphertext n (2 ^ m) q :=
                  ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly mU + (t : ℤ) • e)⟩
                let ct' := mkAutomorphKeySwitch b ℓ g hg rks ct
                _root_.PMF.pure (decide (∃ row col,
                  SlotBatching.batchEquiv hm ζ hprim
                    (bgvDecrypt t ct' fun i => mkPartial t ct' i (s i) (e_sm i)) row col ≠
                      u row (SlotBatching.rotCol step col))) := by
  intro g hg mU
  have hiff := mkAut_batchEquiv_ne_iff hm ζ hprim g hg u
    (fun row col => u row (SlotBatching.rotCol step col)) fun row col => by
      rw [galoisAutomorph_powMod_five, SlotBatching.batchEquiv_galois_five_pow,
        RingEquiv.apply_symm_apply]
  simp only [mkAutBGVDecodeErrorGame, mU, hiff]

/-- Exact game equality linking `mkAutBGVDecodeErrorGame` at `g = 2 * 2 ^ m - 1` to the SIMD
row-swap failure event. -/
theorem mkAutBGVDecodeErrorGame_batchEquiv_swap_eq {n m t q ℓ : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b B_sm : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    let g := 2 * 2 ^ m - 1
    let hg := odd_two_mul_two_pow_sub_one m
    let mU := (SlotBatching.batchEquiv hm ζ hprim).symm u
    mkAutBGVDecodeErrorGame b B_sm g hg secretLaw rotErrLaw errLaw mU =
      secretLaw.bind fun s =>
        (mkAutKeysLaw t b g hg s rotErrLaw).bind fun rks =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                let ct : MKCiphertext n (2 ^ m) q :=
                  ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly mU + (t : ℤ) • e)⟩
                let ct' := mkAutomorphKeySwitch b ℓ g hg rks ct
                _root_.PMF.pure (decide (∃ row col,
                  SlotBatching.batchEquiv hm ζ hprim
                    (bgvDecrypt t ct' fun i => mkPartial t ct' i (s i) (e_sm i)) row col ≠
                      u row.rev col)) := by
  intro g hg mU
  have hiff := mkAut_batchEquiv_ne_iff hm ζ hprim g hg u
    (fun row col => u row.rev col) fun row col => by
      rw [SlotBatching.batchEquiv_galois_swap, RingEquiv.apply_symm_apply]
  simp only [mkAutBGVDecodeErrorGame, mU, hiff]

/-! ### 4. Multi-Key CKKS Slot-Rotation Decoding-Error Game -/

open Classical in
/-- Probabilistic 1-round smudged approximate decoding-error game for multi-key CKKS slot rotation
by `step` (`g = Nat.powMod 5 step (2 * 2 ^ m)`) on a joint fresh `n`-party ciphertext: returns
`true` iff some slot `j` of `mkCKKSDecrypt` deviates from `z ⟨(j.val + step) % (2 ^ m / 2), _⟩` by
strictly more than `ε_target`. -/
@[expose] noncomputable def mkAutCKKSDecodeErrorGame {n m q ℓ : ℕ} [NeZero q] (b B_sm step : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_pt : Negacyclic ℤ (2 ^ m)) (Δ : ℝ)
    (z : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game :=
  let g := Nat.powMod 5 step (2 * 2 ^ m)
  let hg := odd_powMod_five m step
  secretLaw.bind fun s =>
    (mkAutKeysLaw 1 b g hg s rotErrLaw).bind fun rks =>
      (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        errLaw.bind fun e =>
          (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
            let ct : MKCiphertext n (2 ^ m) q := ⟨a, (∑ i, a i * s i) + castPoly (m_pt + e)⟩
            let ct' := mkAutomorphKeySwitch b ℓ g hg rks ct
            let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
              (fun i => mkPartial 1 ct' i (s i) (e_sm i))
            _root_.PMF.pure (decide (∃ j : Fin (2 ^ m / 2),
              ε_target < ‖dec j - z ⟨(j.val + step) % (2 ^ m / 2),
                Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩‖))

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `mkAutCKKSDecodeErrorGame` fails with probability
`0`. -/
theorem succProbability_mkAutCKKSDecodeErrorGame_zero {n q ℓ : ℕ} [NeZero q] (b B_sm step : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ 0)))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ 0)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ 0))) (m_pt : Negacyclic ℤ (2 ^ 0)) (Δ : ℝ)
    (z : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (mkAutCKKSDecodeErrorGame b B_sm step secretLaw rotErrLaw errLaw m_pt Δ z
      ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [mkAutCKKSDecodeErrorGame, mkAutKeysLaw, Game.succProbability, hfalse, decide_false,
    _root_.PMF.bind_const, _root_.PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte, ENNReal.toNNReal_zero]

private theorem mkAutCKKS_approx_le {n m q ℓ b B_rot B_e B_sm step : ℕ} (hm : 1 ≤ m)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin n → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (a : Fin n → Negacyclic (ZMod q) (2 ^ m)) (m_pt e : Negacyclic ℤ (2 ^ m))
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    {Δ M ε_in : ℝ} (hΔ : 0 < Δ) (z : Fin (2 ^ m / 2) → ℂ)
    (hrot : ∀ i j r, |(e_rot i j).coeffs r| ≤ (B_rot : ℤ))
    (he : ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hM : ∀ j, ‖z j‖ ≤ M)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m_pt j - (Δ : ℂ) * z j‖ ≤ ε_in)
    (hnowrap : Δ * M + (ε_in + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
      (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot : ℝ) + (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let g := Nat.powMod 5 step (2 * 2 ^ m)
    let hg := odd_powMod_five m step
    let rks : Fin n → KeySwitchKey (2 ^ m) q ℓ := fun i =>
      kskEncrypt b (s i) (galoisAutomorph g hg (s i)) (a_rot i) (e_rot i)
    let ct' := mkAutomorphKeySwitch b ℓ g hg rks ⟨a, (∑ i, a i * s i) + castPoly (m_pt + e)⟩
    ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
        (fun i => mkPartial 1 ct' i (s i) (e_sm i)) j -
      z ⟨(j.val + step) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩‖ ≤
      ((ε_in + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) + ((2 ^ m : ℕ) : ℝ) *
        ((mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot : ℝ) + (n : ℝ) * (B_sm : ℝ))) / Δ := by
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hE' : ∀ r, ‖embedInt hd (m_pt + e) r - (Δ : ℂ) * z r‖ ≤
      ε_in + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ) := fun r => by
    rw [show embedInt hd (m_pt + e) r - (Δ : ℂ) * z r =
        (embedInt hd m_pt r - (Δ : ℂ) * z r) + embedInt hd e r by
      simp only [map_add, Pi.add_apply]
      ring]
    exact (norm_add_le _ _).trans (add_le_add (hE r) (norm_embedInt_le hd e
      (fun l => by simpa only [Int.cast_abs, Int.cast_natCast] using
        Int.cast_le (R := ℝ).mpr (he l)) r))
  exact mkAutomorphKeySwitch_ckksDecrypt_error_le hm b ℓ B_rot B_sm step hΔ hq_decomp
    s _ e_rot
    (fun i => isKSK_kskEncrypt b _ _ _ _) hrot _ (m_pt + e) z e_sm
    (by simp [MKCiphertext.phase]) hM hE' hsm hnowrap j

/-- Guarded two-tail union bound for `mkAutCKKSDecodeErrorGame`: all premises except `hM` and `hE`
(which quantify over `Fin (2 ^ m / 2)` and are vacuous at `m = 0`) are guarded on `m ≠ 0 →`,
decomposition and `hδrot` are additionally guarded on `n ≠ 0 →`, and the bound collapses to `0` at
`m = 0` (omitting `δ_rot` at `n = 0`). -/
theorem succProbability_mkAutCKKSDecodeErrorGame_le {n m q ℓ b B_rot B_e B_sm step : ℕ} [NeZero q]
    (hq_decomp : m ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_pt : Negacyclic ℤ (2 ^ m))
    {Δ M ε_in ε_target : ℝ} (hΔ : m ≠ 0 → 0 < Δ) (z : Fin (2 ^ m / 2) → ℂ)
    (hM : ∀ j, ‖z j‖ ≤ M)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m_pt j - (Δ : ℂ) * z j‖ ≤ ε_in)
    (hnowrap : m ≠ 0 → Δ * M + (ε_in + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
      (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot : ℝ) + (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hε : m ≠ 0 → ((ε_in + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) + ((2 ^ m : ℕ) : ℝ) *
      ((mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot : ℝ) + (n : ℝ) * (B_sm : ℝ))) / Δ ≤ ε_target)
    {δ_rot δ_e : ℝ≥0}
    (hδrot : m ≠ 0 → n ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : m ≠ 0 → errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkAutCKKSDecodeErrorGame b B_sm step secretLaw rotErrLaw errLaw m_pt Δ z
      ε_target).succProbability ≤
      if m = 0 then 0 else (if n = 0 then 0 else δ_rot) + δ_e := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [↓reduceIte, succProbability_mkAutCKKSDecodeErrorGame_zero, le_refl]
  have hm0 : m ≠ 0 := hm.ne'
  simp only [hm0, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold mkAutCKKSDecodeErrorGame
  simp only [mkAutKeysLaw_bind, Nat.cast_one, one_smul]
  refine toOuterMeasure_mkAut_bind_le (B_rot := B_rot) (B_e := B_e) (B_sm := B_sm)
    secretLaw rotErrLaw errLaw {true} δ_rot δ_e (hδrot hm0) (hδe hm0) _
    fun s a_rot e_rot a e e_sm hrot he hsm => ?_
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
  exact fun j => (mkAutCKKS_approx_le hm (hq_decomp hm0) s a_rot e_rot a m_pt e e_sm
    (hΔ hm0) z hrot he hsm hM hE (hnowrap hm0) j).trans (hε hm0)

/-- Sub-Gaussian approximate decoding-failure upper bound for `mkAutCKKSDecodeErrorGame` under
independent sub-Gaussian coordinate laws for rotation keys (`σ_rot`, guarded on `n ≠ 0 →`) and
input errors (`σ_e`). -/
theorem succProbability_mkAutCKKSDecodeErrorGame_le_of_subgaussian
    {n m q ℓ b B_rot B_e B_sm step : ℕ} [NeZero q]
    {Ω_rot Ω_e : Type*} [Finite Ω_rot] [Finite Ω_e]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (hq_decomp : m ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_rot : Ω_rot → ℤ) (μ_rot : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (hsub_rot : m ≠ 0 → n ≠ 0 → ∀ ikr,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot ikr).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : m ≠ 0 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (m_pt : Negacyclic ℤ (2 ^ m)) {Δ M ε_in ε_target : ℝ} (hΔ : m ≠ 0 → 0 < Δ)
    (z : Fin (2 ^ m / 2) → ℂ) (hM : ∀ j, ‖z j‖ ≤ M)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m_pt j - (Δ : ℂ) * z j‖ ≤ ε_in)
    (hnowrap : m ≠ 0 → Δ * M + (ε_in + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
      (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot : ℝ) + (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hε : m ≠ 0 → ((ε_in + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) + ((2 ^ m : ℕ) : ℝ) *
      ((mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot : ℝ) + (n : ℝ) * (B_sm : ℝ))) / Δ ≤ ε_target) :
    (mkAutCKKSDecodeErrorGame b B_sm step secretLaw
      ((Probability.PMF.pi μ_rot).map fun ω i k =>
        Negacyclic.ofCoeffs fun r => val_rot (ω ((i, k), r)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      m_pt Δ z ε_target).succProbability ≤
      if m = 0 then 0 else
        (if n = 0 then 0 else Real.toNNReal (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_rot + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2))))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) :=
  succProbability_mkAutCKKSDecodeErrorGame_le hq_decomp secretLaw _ _ m_pt hΔ z hM hE hnowrap
    hε (fun hm0 hn0 => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le μ_rot val_rot σ_rot B_rot
          (hsub_rot hm0 hn0))
    (fun hm0 => RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hm0))

/-- Exact `= 1` target-mismatch theorem for `mkAutCKKSDecodeErrorGame`: if `m_pt` encodes `z_bad`
within `ε_in` and the rotated slot `j₀` separates `z_bad ⟨(j₀ + step) % (2^m / 2), _⟩` from
`z ⟨(j₀ + step) % (2^m / 2), _⟩` by strictly more than `ε_target` plus the worst-case decryption
error, failure probability is `1`. -/
theorem succProbability_mkAutCKKSDecodeErrorGame_eq_one {n m q ℓ b B_rot B_e B_sm step : ℕ}
    [NeZero q] (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_pt : Negacyclic ℤ (2 ^ m))
    {Δ M ε_in ε_target : ℝ} (hΔ : 0 < Δ) (z z_bad : Fin (2 ^ m / 2) → ℂ)
    (j₀ : Fin (2 ^ m / 2)) (hM : ∀ j, ‖z_bad j‖ ≤ M)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m_pt j - (Δ : ℂ) * z_bad j‖ ≤ ε_in)
    (hnowrap : Δ * M + (ε_in + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
      (mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot : ℝ) + (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hmis : ε_target + ((ε_in + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) + ((2 ^ m : ℕ) : ℝ) *
      ((mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot : ℝ) + (n : ℝ) * (B_sm : ℝ))) / Δ <
        ‖z_bad ⟨(j₀.val + step) % (2 ^ m / 2),
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt)⟩ -
          z ⟨(j₀.val + step) % (2 ^ m / 2),
            Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt)⟩‖)
    (hδrot : n ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_rot : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    (mkAutCKKSDecodeErrorGame b B_sm step secretLaw rotErrLaw errLaw m_pt Δ z
      ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    Fin.elim0 (cast (congrArg (fun k => Fin (2 ^ k / 2)) h0) j₀)
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkAutCKKSDecodeErrorGame
  simp only [mkAutKeysLaw_bind, Nat.cast_one, one_smul]
  refine (toOuterMeasure_mkAut_bind_le (B_rot := B_rot) (B_e := B_e) (B_sm := B_sm)
    secretLaw rotErrLaw errLaw {false} 0 0 hδrot hδe _
    fun s a_rot e_rot a e e_sm hrot he hsm => ?_).trans (by simp)
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  refine ⟨j₀, ?_⟩
  have hdec := mkAutCKKS_approx_le (step := step) hm hq_decomp s a_rot e_rot a m_pt e e_sm hΔ
    z_bad hrot he hsm hM hE hnowrap j₀
  set idx : Fin (2 ^ m / 2) := ⟨(j₀.val + step) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩
  set dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ
    (mkAutomorphKeySwitch b ℓ (Nat.powMod 5 step (2 * 2 ^ m)) (odd_powMod_five m step)
      (fun i => kskEncrypt b (s i) _ (a_rot i) (e_rot i))
      ⟨a, (∑ i, a i * s i) + castPoly (m_pt + e)⟩)
    (fun i => mkPartial 1 _ i (s i) (e_sm i)) j₀
  have htri := norm_sub_le_norm_sub_add_norm_sub (z_bad idx) dec (z idx)
  rw [norm_sub_rev (z_bad idx) dec] at htri
  linarith

/-! ### 5. Non-Degenerate Witnesses and Boundary Checks -/

private def witCoinVal (x : Bool) : ℤ := if x = true then 1 else -1

private theorem witCoinPoly_tail_zero {d : ℕ} :
    ((Probability.PMF.pi fun _ : Fin d => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun l => witCoinVal (ω l)).toOuterMeasure
        {e | ¬ ∀ l, |e.coeffs l| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
    obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
    exact fun l => by cases h : ω l <;> simp [witCoinVal, h]

private theorem witCoinMat_tail_zero {n ℓ d : ℕ} :
    ((Probability.PMF.pi fun _ : (Fin n × Fin ℓ) × Fin d =>
        Probability.PMF.uniformOfFintype Bool).map
      fun ω i k => Negacyclic.ofCoeffs fun r => witCoinVal (ω ((i, k), r))).toOuterMeasure
        {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
    obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
    exact fun i j r => by cases h : ω ((i, j), r) <;> simp [witCoinVal, h]

private theorem witAut_twoTail_lt_one {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : 2 * (a + c) < (2 : ℝ) ^ 18) :
    Real.toNNReal (a * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (c * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) <
      1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  have hexp : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 := by
    rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -(((18 : ℕ) : ℝ) * 1) by
        norm_num,
      Real.exp_neg, Real.exp_natCast_mul, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 18)
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  simp only [NNReal.coe_one] at hexp ⊢
  have h1 : a * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) ≤
      a * (2 * (1 / 2 : ℝ) ^ 18) := mul_le_mul_of_nonneg_left (by linarith) ha
  have h2' : c * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) ≤
      c * (2 * (1 / 2 : ℝ) ^ 18) := mul_le_mul_of_nonneg_left (by linarith) hc
  have hsum : (a + c) * (2 * (1 / 2 : ℝ) ^ 18) < 1 := by
    norm_num at hac ⊢
    linarith
  linarith

-- W1: 2-party Multi-Key BFV `2 × 2` CRT row rotation (`m = 2, d = 4, t = 17, ζ = 2, q = 2^21,
-- b = 4, ℓ = 6, B_sm = 1, step = 1`, `q % 17 ≠ 0`) with non-constant `A = ![![1, 2], ![3, 0]]`,
-- fair `±1` coin keys/errors (`σ = 1`), proving `< 1` failure, `= 1` shift sharpness, and exact
-- SIMD row-rotation game equality.
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q : ℕ := 2 ^ 21
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 2))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 6) × Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun r => witCoinVal (ω ((i, k), r))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witCoinVal (ω l)
    let A : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 2], ![3, 0]]
    let mA := (SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim).symm A
    let δm : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, 0, 0]
    let e_shift : Negacyclic ℤ (2 ^ 2) := (BFV.delta q 17 : ℤ) • BFV.plainLift δm
    let g := Nat.powMod 5 1 (2 * 2 ^ 2)
    q % 17 ≠ 0 ∧ A 0 ⟨0, by decide⟩ ≠ A 0 ⟨1, by decide⟩ ∧
      Game.succProbability (mkAutBFVDecodeErrorGame 4 1 g (odd_powMod_five 2 1)
        sLaw rLaw eLaw mA) < 1 ∧
      Game.succProbability (mkAutBFVDecodeErrorGame 4 1 g (odd_powMod_five 2 1)
        sLaw rLaw (eLaw.map (· + e_shift)) mA) = 1 ∧
      mkAutBFVDecodeErrorGame 4 1 g (odd_powMod_five 2 1) sLaw rLaw eLaw mA =
        sLaw.bind fun s =>
          (mkAutKeysLaw 1 4 g (odd_powMod_five 2 1) s rLaw).bind fun rks =>
            (Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 2))).bind
              fun a => eLaw.bind fun e =>
                (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ 2) 1) 2).bind
                  fun e_sm =>
                    let ct : MKCiphertext 2 (2 ^ 2) q :=
                      ⟨a, (∑ i, a i * s i) +
                        castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + e)⟩
                    let ct' := mkAutomorphKeySwitch 4 6 g (odd_powMod_five 2 1) rks ct
                    _root_.PMF.pure (decide (∃ row col,
                      SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim
                        (bfvDecrypt 17 ct' fun i => mkPartial 1 ct' i (s i) (e_sm i)) row col ≠
                          A row (SlotBatching.rotCol 1 col))) := by
  intro _ hprim q sLaw rLaw eLaw A mA δm e_shift g
  have hle := succProbability_mkAutBFVDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 4) (t := 17) (q := q) (ℓ := 6) (b := 4) (B_rot := 5) (B_e := 5) (B_sm := 1)
    (g := g) (fun _ _ => by decide) (odd_powMod_five 2 1)
    (fun _ _ => (Nat.coprime_two_right.mpr (odd_powMod_five 2 1)).pow_right 2)
    (fun _ _ _ => by decide) sLaw
    witCoinVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witCoinVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) mA
    (fun _ _ => by decide)
  have hlt := witAut_twoTail_lt_one (a := ((2 * 6 * 4 : ℕ) : ℝ)) (c := (4 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  simp only [show ¬ ((4 : ℕ) = 0 ∨ (17 : ℕ) = 1) by decide,
    show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hle
  exact ⟨by decide, by decide, hle.trans_lt hlt,
    succProbability_mkAutBFVDecodeErrorGame_shift_eq_one
      (n := 2) (d := 4) (t := 17) (q := q) (ℓ := 6) (b := 4) (B_rot := 1) (B_e := 1) (B_sm := 1)
      (g := g) (odd_powMod_five 2 1)
      ((Nat.coprime_two_right.mpr (odd_powMod_five 2 1)).pow_right 2)
      (fun _ => by decide) sLaw rLaw eLaw mA δm (by decide) (by decide)
      (fun _ => witCoinMat_tail_zero) witCoinPoly_tail_zero,
    mkAutBFVDecodeErrorGame_batchEquiv_rot_eq (by decide) 2 hprim 4 1 1
      sLaw rLaw eLaw A⟩

-- W2: 2-party Multi-Key BGV conjugation row swap (`m = 2, d = 4, t = 17, ζ = 2, q = 2^21,
-- b = 4, ℓ = 6, B_sm = 1`, `¬ 17 ∣ q`) with fair `±1` coin keys/errors (`σ = 1`), proving `< 1`
-- failure and `= 1` shift sharpness.
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q : ℕ := 2 ^ 21
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 2))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 6) × Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun r => witCoinVal (ω ((i, k), r))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witCoinVal (ω l)
    let A : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 2], ![3, 0]]
    let mA := (SlotBatching.batchEquiv (m := 2) (by decide) 2 hprim).symm A
    let e_shift : Negacyclic ℤ (2 ^ 2) := ((q / 17 : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))
    let g := 2 * 2 ^ 2 - 1
    ¬ 17 ∣ q ∧
      Game.succProbability (mkAutBGVDecodeErrorGame 4 1 g (odd_two_mul_two_pow_sub_one 2)
        sLaw rLaw eLaw mA) < 1 ∧
      Game.succProbability (mkAutBGVDecodeErrorGame 4 1 g (odd_two_mul_two_pow_sub_one 2)
        sLaw rLaw (eLaw.map (· + e_shift)) mA) = 1 := by
  intro _ hprim q sLaw rLaw eLaw A mA e_shift g
  have hcop : Nat.Coprime g 4 :=
    (Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one 2)).pow_right 2
  have hle := succProbability_mkAutBGVDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 4) (t := 17) (q := q) (ℓ := 6) (b := 4) (B_rot := 5) (B_e := 5) (B_sm := 1)
    (g := g) (fun _ _ => by decide) (odd_two_mul_two_pow_sub_one 2) (fun _ _ => hcop)
    (fun _ _ _ => by decide) sLaw
    witCoinVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witCoinVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) mA
    (fun _ _ => by decide)
  have hlt := witAut_twoTail_lt_one (a := ((2 * 6 * 4 : ℕ) : ℝ)) (c := (4 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  simp only [show ¬ ((4 : ℕ) = 0 ∨ (17 : ℕ) = 1) by decide,
    show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hle
  exact ⟨by decide, hle.trans_lt hlt,
    succProbability_mkAutBGVDecodeErrorGame_shift_eq_one
      (n := 2) (d := 4) (t := 17) (q := q) (ℓ := 6) (b := 4) (B_rot := 1) (B_e := 1) (B_sm := 1)
      (g := g) (by decide) (by decide) (odd_two_mul_two_pow_sub_one 2) hcop
      (fun _ => by decide) sLaw rLaw eLaw mA (by decide)
      (fun _ => witCoinMat_tail_zero) witCoinPoly_tail_zero⟩

-- W3: 2-party Multi-Key CKKS slot rotation (`m = 2, d = 4, q = 2^34, b = 4, ℓ = 9, Δ = 2^20,
-- B_sm = 1, step = 1, ε_target = 1`) on `z = ![3, -1]` (`z 0 ≠ z 1`) with fair `±1` coin keys and
-- errors (`σ = 1`), proving `< 1` failure and `= 1` mismatch against `z_wrong = ![3, 10]`.
private example :
    let q : ℕ := 2 ^ 34
    let Δ : ℝ := 2 ^ 20
    let z : Fin (2 ^ 2 / 2) → ℂ := ![3, -1]
    let z_wrong : Fin (2 ^ 2 / 2) → ℂ := ![3, 10]
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 2))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 9) × Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun r => witCoinVal (ω ((i, k), r))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witCoinVal (ω l)
    let m_pt := encode (m := 2) (by decide) Δ z
    z ⟨0, by decide⟩ ≠ z ⟨1, by decide⟩ ∧
      Game.succProbability (mkAutCKKSDecodeErrorGame 4 1 1
        sLaw rLaw eLaw m_pt Δ z 1) < 1 ∧
      Game.succProbability (mkAutCKKSDecodeErrorGame 4 1 1
        sLaw rLaw eLaw m_pt Δ z_wrong 1) = 1 := by
  intro q Δ z z_wrong sLaw rLaw eLaw m_pt
  have hM : ∀ j : Fin (2 ^ 2 / 2), ‖z j‖ ≤ 3 := fun j => by
    fin_cases j <;> simp [z]
  have hE : ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) m_pt j - (Δ : ℂ) * z j‖ ≤ 4 := fun j =>
    (norm_embedInt_encode_sub_le (by decide) Δ z j).trans (by norm_num)
  have hle := succProbability_mkAutCKKSDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 2) (q := q) (ℓ := 9) (b := 4) (B_rot := 5) (B_e := 5) (B_sm := 1) (step := 1)
    (fun _ _ => by decide) sLaw
    witCoinVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witCoinVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    m_pt (Δ := Δ) (M := 3) (ε_in := 4) (ε_target := 1) (fun _ => by norm_num [Δ]) z hM hE
    (fun _ => by norm_num [Δ, mkAutomorphNoiseBound])
    (fun _ => by norm_num [Δ, mkAutomorphNoiseBound])
  have hlt := witAut_twoTail_lt_one (a := ((2 * 9 * 2 ^ 2 : ℕ) : ℝ)) (c := ((2 ^ 2 : ℕ) : ℝ))
    (by positivity) (by positivity) (by norm_num)
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hle
  have hmis : (1 : ℝ) + ((4 + ((2 ^ 2 : ℕ) : ℝ) * (1 : ℝ)) + ((2 ^ 2 : ℕ) : ℝ) *
      ((mkAutomorphNoiseBound 2 (2 ^ 2) 4 9 1 : ℝ) + (2 : ℝ) * (1 : ℝ))) / Δ <
        ‖z ⟨((⟨0, by decide⟩ : Fin (2 ^ 2 / 2)).val + 1) % (2 ^ 2 / 2), by decide⟩ -
          z_wrong ⟨((⟨0, by decide⟩ : Fin (2 ^ 2 / 2)).val + 1) % (2 ^ 2 / 2), by decide⟩‖ := by
    norm_num [Δ, mkAutomorphNoiseBound, z, z_wrong]
  exact ⟨by
    change (3 : ℂ) ≠ -1
    norm_num, hle.trans_lt hlt,
    succProbability_mkAutCKKSDecodeErrorGame_eq_one
      (n := 2) (m := 2) (q := q) (ℓ := 9) (b := 4) (B_rot := 1) (B_e := 1) (B_sm := 1) (step := 1)
      (fun _ => by decide) sLaw rLaw eLaw m_pt (by norm_num [Δ]) z_wrong z
      ⟨0, by decide⟩ hM hE (by norm_num [Δ, mkAutomorphNoiseBound])
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hmis)
      (fun _ => witCoinMat_tail_zero) witCoinPoly_tail_zero⟩

-- W4: Boundary checks exercising `t = 1` and `d = 0` (`t = 17, g = 5`, where `¬ Nat.Coprime 5 0`)
-- on BFV/BGV, `m = 0` on CKKS (`n = 1`), and `n = 0` (`b = 0, ℓ = 0, q = 2 ^ 10`, where
-- `¬ q ≤ 2 ^ (0 * 0)`) on non-degenerate BFV/BGV/CKKS omitting `hq_decomp` and `δ_rot`.
private example :
    ∀ (sLaw : PMF (Fin 1 → Negacyclic (ZMod 1) 4))
      (rLaw : PMF (Fin 1 → Fin 0 → Negacyclic ℤ 4)) (eLaw : PMF (Negacyclic ℤ 4))
      (mBFV : Negacyclic (ZMod 1) 4)
      (sZero : PMF (Fin 1 → Negacyclic (ZMod 1) 0))
      (rZero : PMF (Fin 1 → Fin 0 → Negacyclic ℤ 0)) (eZero : PMF (Negacyclic ℤ 0))
      (mZero : Negacyclic (ZMod 17) 0)
      (sCKKS : PMF (Fin 1 → Negacyclic (ZMod 1) (2 ^ 0)))
      (rCKKS : PMF (Fin 1 → Fin 0 → Negacyclic ℤ (2 ^ 0)))
      (eCKKS : PMF (Negacyclic ℤ (2 ^ 0))) (mCKKS : Negacyclic ℤ (2 ^ 0))
      (z0 : Fin (2 ^ 0 / 2) → ℂ)
      (mN0 : Negacyclic (ZMod 17) 4)
      (rN0 : PMF (Fin 0 → Fin 0 → Negacyclic ℤ 4))
      (zN0 : Fin (2 ^ 2 / 2) → ℂ)
      (hzN0 : ∀ j, ‖zN0 j‖ ≤ 1)
      (mCN0 : Negacyclic ℤ (2 ^ 2))
      (hECN0 : ∀ j, ‖embedInt (pow_ne_zero 2 two_ne_zero) mCN0 j - (16 : ℂ) * zN0 j‖ ≤ 0),
      let sN0 := PMF.pure (Fin.elim0 : Fin 0 → Negacyclic (ZMod (2 ^ 10)) 4)
      let eN0 := PMF.pure (0 : Negacyclic ℤ 4)
      ¬ (2 ^ 10 ≤ 2 ^ (0 * 0)) ∧
      (mkAutBFVDecodeErrorGame 0 0 5 (by decide) sLaw rLaw eLaw mBFV).succProbability = 0 ∧
      (mkAutBGVDecodeErrorGame 0 0 5 (by decide) sLaw rLaw eLaw mBFV).succProbability = 0 ∧
      (mkAutBFVDecodeErrorGame 0 0 5 (by decide) sZero rZero eZero mZero).succProbability = 0 ∧
      (mkAutBGVDecodeErrorGame 0 0 5 (by decide) sZero rZero eZero mZero).succProbability = 0 ∧
      (mkAutCKKSDecodeErrorGame 0 0 0 sCKKS rCKKS eCKKS mCKKS 1 z0 0).succProbability = 0 ∧
      (mkAutBFVDecodeErrorGame 0 0 5 (by decide) sN0 rN0 eN0 mN0).succProbability ≤ 0 ∧
      (mkAutBGVDecodeErrorGame 0 0 5 (by decide) sN0 rN0 eN0 mN0).succProbability ≤ 0 ∧
      (mkAutCKKSDecodeErrorGame 0 0 1 sN0 rN0 eN0 mCN0 16 zN0 0).succProbability ≤ 0 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ mN0 rN0 zN0 hzN0 mCN0 hECN0 =>
    let he0 : (PMF.pure (0 : Negacyclic ℤ 4)).toOuterMeasure
        {e | ¬ ∀ l, |e.coeffs l| ≤ (0 : ℤ)} ≤ 0 :=
      ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ he => by
        rw [_root_.PMF.support_pure, Set.mem_singleton_iff] at he
        subst he
        simp
    ⟨by decide,
     succProbability_mkAutBFVDecodeErrorGame_t_one 0 0 5 (by decide) _ _ _ _,
     succProbability_mkAutBGVDecodeErrorGame_t_one 0 0 5 (by decide) _ _ _ _,
     succProbability_mkAutBFVDecodeErrorGame_eq_zero_of_deg 0 0 5 (by decide) (Or.inl rfl)
       _ _ _ _,
     succProbability_mkAutBGVDecodeErrorGame_eq_zero_of_deg 0 0 5 (by decide) (Or.inl rfl)
       _ _ _ _,
     succProbability_mkAutCKKSDecodeErrorGame_zero 0 0 0 _ _ _ _ 1 _ 0,
     by
       simpa only [show ¬ ((4 : ℕ) = 0 ∨ (17 : ℕ) = 1) by decide, ↓reduceIte, zero_add] using
         succProbability_mkAutBFVDecodeErrorGame_le (B_rot := 0) (B_e := 0) (B_sm := 0)
           (δ_rot := 0) (δ_e := 0) (fun _ _ => by decide) (by decide) (fun _ _ => by decide)
           (fun _ _ h => absurd rfl h) _ rN0 _ mN0
           (fun _ _ => by norm_num [mkAutomorphNoiseBound])
           (fun _ _ h => absurd rfl h) (fun _ _ => he0),
     by
       simpa only [show ¬ ((4 : ℕ) = 0 ∨ (17 : ℕ) = 1) by decide, ↓reduceIte, zero_add] using
         succProbability_mkAutBGVDecodeErrorGame_le (B_rot := 0) (B_e := 0) (B_sm := 0)
           (δ_rot := 0) (δ_e := 0) (fun _ _ => by decide) (by decide) (fun _ _ => by decide)
           (fun _ _ h => absurd rfl h) _ rN0 _ mN0
           (fun _ _ => by norm_num [mkAutomorphNoiseBound])
           (fun _ _ h => absurd rfl h) (fun _ _ => he0),
     by
       simpa only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add, Nat.cast_ofNat] using
         succProbability_mkAutCKKSDecodeErrorGame_le (B_rot := 0) (B_e := 0) (B_sm := 0)
           (δ_rot := 0) (δ_e := 0) (Δ := (16 : ℝ)) (fun _ h => absurd rfl h) _ rN0 _ mCN0
           (fun _ => by norm_num) zN0 hzN0 hECN0
           (fun _ => by norm_num [mkAutomorphNoiseBound])
           (fun _ => by norm_num [mkAutomorphNoiseBound])
           (fun _ h => absurd rfl h) (fun _ => he0)⟩

end Cslib.Crypto.RLWE.MultiKey
