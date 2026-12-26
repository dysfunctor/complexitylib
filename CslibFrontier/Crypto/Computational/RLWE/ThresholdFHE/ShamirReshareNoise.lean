/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNoise
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirReshare
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Decryption-Error Games for Dynamic-Committee and Proactive Shamir Threshold FHE

Companion to `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirReshare` and
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNoise`, providing probabilistic
decryption-failure games, tail union bounds, sub-Gaussian exponential tail bounds, and exact `= 1`
overflow-shift sharpness theorems for both dynamic-committee `(k, n) → (k', n')` Shamir re-sharing
(`shamirReshare`) and proactive multi-epoch Shamir share refreshing (`shamirFHEEpochShares`) over
`Negacyclic (ZMod q) d` (prime `q`, `k < n < q`, `Nat.Coprime (Nat.factorial n) t`, and for the
re-sharing games `k' < n' < q`, `Nat.Coprime (Nat.factorial n') t`). Background:
Shamir secret sharing [Shamir1979], integer `n!` denominator clearing [Shoup2000Threshold],
proactive zero-share refreshing [HerzbergJareckiKrawczykYung1995], 1-round threshold decryption with
noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012, BonehGennaroGoldfederJainKimRasmussenSahai2018],
BFV/BGV encryption [BrakerskiGentryVaikuntanathan2014, FanVercauteren2012], and sub-Gaussian tail
bounds [Hoeffding1963, Vershynin2018].

1. **Dynamic-committee `(k, n) → (k', n')` Shamir re-sharing games**
   (`shamirReshareBfvDecryptErrorGame`, `shamirReshareBgvDecryptErrorGame`): draw `s ← secretLaw`,
   uniform old sharing randomness `r`, uniform honest dealer randomness `r_h` (with fixed
   adversarial randomness `r_adv` for `i ≠ h`), uniform mask `a`, ciphertext error `e ← errLaw`,
   and new-committee smudging `e_sm' ← smudgLaw'`, then run `shamirReshare` and threshold BFV/BGV
   decryption over `S_new`. By `shamirReshare_dist_eq`, both games equal the fresh `(k', n')` games
   `shamirBfvDecryptErrorGame` and `shamirBgvDecryptErrorGame` from `ShamirNoise`
   (`shamirReshareBfvDecryptErrorGame_eq`, `shamirReshareBgvDecryptErrorGame_eq`), yielding guarded
   2-tail bounds, sub-Gaussian tail corollaries, and exact `= 1` shift-failure sharpness directly
   from `ShamirNoise`.
2. **Proactive multi-epoch Shamir refresh games** (`shamirEpochBfvDecryptErrorGame`,
   `shamirEpochBgvDecryptErrorGame`): draw `s ← secretLaw`, uniform initial randomness `r₀`,
   uniform refresh randomness `δ : Fin E → ...`, uniform mask `a`, ciphertext error `er ← errLaw`,
   and independent per-epoch smudging `e_sm ← PMF.piFin smudgLaw`, failing iff some epoch
   `e : Fin (E + 1)` fails to decrypt `m` over `S e`. At `E = 0` both games equal the single-epoch
   games in `ShamirNoise` (`shamirEpochBfvDecryptErrorGame_zero_eq`,
   `shamirEpochBgvDecryptErrorGame_zero_eq`). General theorems prove guarded union bounds
   `if d = 0 ∨ t = 1 then 0 else δ_e + ∑ e, δ_sm e` via `succProbability_twoTail_le_of_clean` and
   `shamir{Bfv,Bgv}Decrypt_epoch_correct`, sub-Gaussian exponential tail corollaries via
   `RLWE.toOuterMeasure_polyOfCoeffLaw_le` and `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_subset_le`,
   and exact `= 1` shift-failure sharpness whenever a single epoch `e₀ : Fin (E + 1)` meets the
   shifted noise budget (reusing `ShamirNoise`'s `= 1` theorems directly).

## Scope

All games integrate over independent key, uniform Shamir/refresh/honest-dealer randomness, uniform
RLWE-mask, ciphertext-noise, and smudging laws (`PMF`). All `Game` definitions are `noncomputable`.
Dealer and reconstruction coalitions (`S_dealer`, `S_new`, `S e`) (and honest-randomness index `h`)
and adversarial dealer randomness `r_adv` are fixed non-adaptively; active/malicious corruptions,
VSS/complaints, update-phase sub-share traffic, and PPT witnesses are outside scope. In the `_le`
and `_le_of_subgaussian` theorems, `d = 0 ∨ t = 1`
makes `Negacyclic (ZMod t) d` subsingleton so the RHS collapses to `0` and all non-definitional
premises are guarded on `d ≠ 0 → t ≠ 1 →`; the positivity guard `ht : d ≠ 0 → 0 < t` permits
`d = 0, t = 0` while excluding degenerate `t = 0` when `d ≠ 0`. In BGV `_shift_eq_one` theorems,
`t ≠ 0` is derived from `hq` and omitted as a hypothesis. In sub-Gaussian corollaries, `σ = 0`
gives `-(B + 1)² / 0 = 0`, so `2 * exp 0 = 2` yields a valid trivial upper bound. For transcript
simulation of these protocols, see `multiEpochShamir_closeTo` and `crossCommitteeShamir_closeTo` in
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirReshare`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshareBfvDecryptErrorGame`: failure-event `Game` for
  dynamic-committee `(k, n) → (k', n')` Shamir threshold BFV decryption over `S_new`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshareBgvDecryptErrorGame`: failure-event `Game` for
  dynamic-committee `(k, n) → (k', n')` Shamir threshold BGV decryption over `S_new`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirEpochBfvDecryptErrorGame`: any-epoch failure-event `Game`
  for proactive `(E + 1)`-epoch Shamir threshold BFV decryption over `S`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirEpochBgvDecryptErrorGame`: any-epoch failure-event `Game`
  for proactive `(E + 1)`-epoch Shamir threshold BGV decryption over `S`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshareBfvDecryptErrorGame_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshareBgvDecryptErrorGame_eq`: exact distribution
  reductions to `shamirBfvDecryptErrorGame` and `shamirBgvDecryptErrorGame` on `(k', n', S_new)`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirReshareBfvDecryptErrorGame_le`,
  `succProbability_shamirReshareBfvDecryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirReshareBfvDecryptErrorGame_shift_eq_one`:
  2-tail bound, sub-Gaussian tail corollary, and exact `= 1` shift failure for reshared BFV.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirReshareBgvDecryptErrorGame_le`,
  `succProbability_shamirReshareBgvDecryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirReshareBgvDecryptErrorGame_shift_eq_one`:
  2-tail bound, sub-Gaussian tail corollary, and exact `= 1` wrap-around failure for reshared BGV.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirEpochBfvDecryptErrorGame_zero_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirEpochBgvDecryptErrorGame_zero_eq`: `E = 0` game equalities
  to `ShamirNoise`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirEpochBfvDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirEpochBfvDecryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirEpochBfvDecryptErrorGame_shift_eq_one`:
  all-epoch union bound, sub-Gaussian tail corollary, and exact `= 1` shift failure for proactive
  BFV.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirEpochBgvDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirEpochBgvDecryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirEpochBgvDecryptErrorGame_shift_eq_one`:
  all-epoch union bound, sub-Gaussian tail corollary, and exact `= 1` wrap-around failure for
  proactive BGV.

## References

Background references only.

* [Gilad Asharov, Abhishek Jain, Adriana López-Alt, Eran Tromer, Vinod Vaikuntanathan, and Daniel
  Wichs, *Multiparty Computation with Low Communication, Computation and Interaction via Threshold
  FHE*, Advances in Cryptology -- EUROCRYPT 2012, Lecture Notes in Computer Science, vol. 7237,
  pp. 483--501, Springer, 2012][AsharovJainLopezAltTromerVaikuntanathanWichs2012].
* [Dan Boneh, Rosario Gennaro, Steven Goldfeder, Aayush Jain, Sam Kim, Peter M. R. Rasmussen, and
  Amit Sahai, *Threshold Cryptosystems from Threshold Fully Homomorphic Encryption*, Advances in
  Cryptology -- CRYPTO 2018, Lecture Notes in Computer Science, vol. 10991, pp. 565--596,
  Springer, 2018][BonehGennaroGoldfederJainKimRasmussenSahai2018].
* [Zvika Brakerski, Craig Gentry, and Vinod Vaikuntanathan, *(Leveled) Fully Homomorphic
  Encryption without Bootstrapping*, ACM Transactions on Computation Theory, vol. 6, no. 3,
  pp. 1--36, 2014][BrakerskiGentryVaikuntanathan2014].
* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
* [Amir Herzberg, Stanislaw Jarecki, Hugo Krawczyk, and Moti Yung, *Proactive Secret Sharing Or:
  How to Cope With Perpetual Leakage*, Advances in Cryptology -- CRYPTO '95, Lecture Notes in
  Computer Science, Springer, 1995][HerzbergJareckiKrawczykYung1995].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Adi Shamir, *How to Share a Secret*, Communications of the ACM, vol. 22, no. 11, pp. 612--613,
  1979][Shamir1979].
* [Victor Shoup, *Practical Threshold Signatures*, Advances in Cryptology -- EUROCRYPT 2000,
  Lecture Notes in Computer Science, vol. 1807, pp. 207--220, Springer, 2000][Shoup2000Threshold].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF ProbabilityTheory
open scoped NNReal

/-! ### Private Helpers -/

private theorem negacyclic_zmod_eq_of_deg_zero_or_mod_one {d t : ℕ}
    (h : d = 0 ∨ t = 1) (x y : Negacyclic (ZMod t) d) : x = y := by
  ext j
  rcases h with rfl | rfl
  · exact j.elim0
  · exact Subsingleton.elim _ _

private theorem shamirCombine_partial_eq_of_card {d q k' n' : ℕ} [Fact q.Prime]
    (hkn' : k' < n') (hnq' : n' < q) (scale : ℤ)
    (S_new : Finset (Fin n')) (hS_new : k' + 1 ≤ S_new.card)
    (r₁ r₂ : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (e_sm' : Fin n' → Negacyclic ℤ d) :
    shamirCombine S_new ct
        (fun j => shamirPartial n' scale ct (shamirShare hkn' hnq' r₁ s j) (e_sm' j)) =
      shamirCombine S_new ct
        (fun j => shamirPartial n' scale ct (shamirShare hkn' hnq' r₂ s j) (e_sm' j)) := by
  rw [shamirCombine_scaled_eq scale hkn' hnq' r₁ s S_new hS_new ct e_sm',
    shamirCombine_scaled_eq scale hkn' hnq' r₂ s S_new hS_new ct e_sm']

private theorem shamirReshare_bind_eq {d q k n k' n' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (S_dealer : Finset (Fin n)) (hDealer : k + 1 ≤ S_dealer.card)
    (h : Fin n) {P : Prop} (hh : h ∈ S_dealer ∨ P)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (s : Negacyclic (ZMod q) d)
    (kObs : (Fin n' → Negacyclic (ZMod q) d) → PMF Bool)
    (hinv : P → ∀ r₁ r₂, kObs (shamirShare hkn' hnq' r₁ s) = kObs (shamirShare hkn' hnq' r₂ s)) :
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind (fun r =>
      (PMF.uniformOfFintype
        (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))).bind fun r_h =>
        kObs (shamirReshare hkn' hnq' S_dealer (Function.update r_adv h r_h)
          (shamirShare hkn hnq r s))) =
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))).bind fun r' =>
      kObs (shamirShare hkn' hnq' r' s) := by
  rcases hh with hh | hP
  · have hinner : ∀ r,
        (PMF.uniformOfFintype _).bind (fun r_h =>
          kObs (shamirReshare hkn' hnq' S_dealer (Function.update r_adv h r_h)
            (shamirShare hkn hnq r s))) =
        (PMF.uniformOfFintype _).bind (fun r' => kObs (shamirShare hkn' hnq' r' s)) := fun r => by
      have hdist := shamirReshare_dist_eq hkn hnq hkn' hnq' S_dealer hDealer h hh r r_adv s
      calc _ = ((PMF.uniformOfFintype _).map (fun r_h =>
              shamirReshare hkn' hnq' S_dealer (Function.update r_adv h r_h)
                (shamirShare hkn hnq r s))).bind kObs := (PMF.bind_map _ _ _).symm
        _ = ((PMF.uniformOfFintype _).map (fun r' => shamirShare hkn' hnq' r' s)).bind kObs := by
              rw [hdist]
        _ = _ := PMF.bind_map _ _ _
    simp_rw [hinner, PMF.bind_const]
  · simp_rw [shamirReshare_eq_shamirShare hkn hnq hkn' hnq' S_dealer hDealer _ _ s,
      hinv hP _ (fun _ => 0), PMF.bind_const]

private theorem succProbability_shamirReshare_eq_zero_of_deg {d t q k n k' n' : ℕ}
    [Fact q.Prime] (hdeg : d = 0 ∨ t = 1)
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw' : PMF (Fin n' → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (dec : Negacyclic (ZMod q) d →
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq)) →
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq')) →
      Negacyclic (ZMod q) d → Negacyclic ℤ d → (Fin n' → Negacyclic ℤ d) →
      Negacyclic (ZMod t) d) :
    Game.succProbability (secretLaw.bind fun s =>
      (PMF.uniformOfFintype
        (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
        (PMF.uniformOfFintype
          (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))).bind fun r_h =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            errLaw.bind fun e =>
              smudgLaw'.map fun e_sm' => decide (dec s r r_h a e e_sm' ≠ m)) = 0 := by
  refine Game.succProbability_eq_zero_iff.mpr <|
    PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    PMF.map_eq_pure_iff.mpr fun _ _ => ?_
  simp [negacyclic_zmod_eq_of_deg_zero_or_mod_one hdeg _ m]

private theorem succProbability_shamirReshare_le_of_eq {d t : ℕ} {g g' : Game} {δ : ℝ≥0}
    (ht : d ≠ 0 → 0 < t) (hdeg_zero : d = 0 ∨ t = 1 → g.succProbability = 0)
    (heq : d ≠ 0 → t ≠ 1 → [NeZero t] → g = g')
    (hle : d ≠ 0 → t ≠ 1 → [NeZero t] → g'.succProbability ≤ δ) :
    g.succProbability ≤ if d = 0 ∨ t = 1 then 0 else δ := by
  by_cases hdeg : d = 0 ∨ t = 1
  · rw [ite_eq_left hdeg, hdeg_zero hdeg]
  · push Not at hdeg
    have : NeZero t := ⟨Nat.ne_of_gt (ht hdeg.1)⟩
    rw [ite_eq_right (not_or.mpr hdeg), heq hdeg.1 hdeg.2]
    exact hle hdeg.1 hdeg.2

private theorem succProbability_shamirEpoch_le {d t q k n E : ℕ} [Fact q.Prime]
    (ht : d ≠ 0 → 0 < t) (hkn : k < n) (hnq : n < q)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : Fin (E + 1) → PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (goodE : Negacyclic ℤ d → Prop)
    (goodSm : Fin (E + 1) → (Fin n → Negacyclic ℤ d) → Prop)
    (dec : Fin (E + 1) → Negacyclic (ZMod q) d →
      (Fin n → Negacyclic (ZMod q) d) → Negacyclic (ZMod q) d →
      Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) → Negacyclic (ZMod t) d)
    (hclean : d ≠ 0 → t ≠ 1 → [NeZero t] → ∀ e s r₀ δ a er x,
      goodE er → goodSm e x →
      dec e s (shamirFHEEpochShares hkn hnq r₀ δ s e) a er x = m)
    {δ_e : ℝ≥0} {δ_sm : Fin (E + 1) → ℝ≥0}
    (he : d ≠ 0 → t ≠ 1 → errLaw.toOuterMeasure {er | ¬ goodE er} ≤ δ_e)
    (hsm : d ≠ 0 → t ≠ 1 → ∀ e, (smudgLaw e).toOuterMeasure {x | ¬ goodSm e x} ≤ δ_sm e) :
    Game.succProbability (secretLaw.bind fun s =>
      (PMF.uniformOfFintype
        (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r₀ =>
        (PMF.uniformOfFintype
          (Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun δ =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            errLaw.bind fun er =>
              (PMF.piFin smudgLaw).map fun e_sm =>
                decide (∃ e : Fin (E + 1),
                  dec e s (shamirFHEEpochShares hkn hnq r₀ δ s e) a er (e_sm e) ≠ m)) ≤
      if d = 0 ∨ t = 1 then 0 else δ_e + ∑ e : Fin (E + 1), δ_sm e := by
  have hstep (gE : Negacyclic ℤ d → Prop) (gSm : Fin (E + 1) → (Fin n → Negacyclic ℤ d) → Prop)
      (dE : ℝ≥0) (dSm : Fin (E + 1) → ℝ≥0)
      (hc : ∀ s r₀ δ a er (e_sm : Fin (E + 1) → Fin n → Negacyclic ℤ d),
        gE er → (∀ e, gSm e (e_sm e)) →
        decide (∃ e : Fin (E + 1),
          dec e s (shamirFHEEpochShares hkn hnq r₀ δ s e) a er (e_sm e) ≠ m) = false)
      (hE : errLaw.toOuterMeasure {er | ¬ gE er} ≤ dE)
      (hS : ∀ e, (smudgLaw e).toOuterMeasure {x | ¬ gSm e x} ≤ dSm e) :
      Game.succProbability (secretLaw.bind fun s =>
        (PMF.uniformOfFintype
          (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r₀ =>
          (PMF.uniformOfFintype
            (Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun δ =>
            (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
              errLaw.bind fun er =>
                (PMF.piFin smudgLaw).map fun e_sm =>
                  decide (∃ e : Fin (E + 1),
                    dec e s (shamirFHEEpochShares hkn hnq r₀ δ s e) a er (e_sm e) ≠ m)) ≤
        dE + ∑ e : Fin (E + 1), dSm e := by
    refine Game.succProbability_bind_le_of_support secretLaw _ fun s _ =>
      Game.succProbability_bind_le_of_support _ _ fun r₀ _ =>
        Game.succProbability_bind_le_of_support _ _ fun δ _ =>
          Game.succProbability_bind_le_of_support _ _ fun a _ =>
            succProbability_twoTail_le_of_clean errLaw (PMF.piFin smudgLaw)
              gE (fun e_sm => ∀ e, gSm e (e_sm e)) _ (hc s r₀ δ a) hE ?_
    calc (PMF.piFin smudgLaw).toOuterMeasure {e_sm | ¬ ∀ e, gSm e (e_sm e)}
        ≤ (PMF.piFin smudgLaw).toOuterMeasure {e_sm | ∃ e, e_sm e ∈ {x | ¬ gSm e x}} :=
          MeasureTheory.OuterMeasure.mono _ fun _ h => not_forall.mp h
      _ ≤ ∑ e : Fin (E + 1), (smudgLaw e).toOuterMeasure {x | ¬ gSm e x} :=
          PMF.toOuterMeasure_piFin_exists_le smudgLaw _
      _ ≤ ∑ e : Fin (E + 1), (dSm e : ENNReal) := Finset.sum_le_sum fun e _ => hS e
      _ = ((∑ e : Fin (E + 1), dSm e : ℝ≥0) : ENNReal) := by
            push_cast
            rfl
  by_cases hdeg : d = 0 ∨ t = 1
  · simp only [hdeg, ↓reduceIte]
    simpa only [Finset.sum_const_zero, add_zero] using
      hstep (fun _ => True) (fun _ _ => True) 0 (fun _ => 0)
        (fun _ _ _ _ _ _ _ _ => by simp [negacyclic_zmod_eq_of_deg_zero_or_mod_one hdeg _ m])
        (by simp) (fun _ => by simp)
  · push Not at hdeg
    obtain ⟨hd, ht1⟩ := hdeg
    have : NeZero t := ⟨Nat.ne_of_gt (ht hd)⟩
    simp only [hd, ht1, or_self, ↓reduceIte]
    exact hstep goodE goodSm δ_e δ_sm
      (fun s r₀ δ a er e_sm her hsm' => by
        simp [fun e => hclean hd ht1 e s r₀ δ a er (e_sm e) her (hsm' e)])
      (he hd ht1) (hsm hd ht1)

private theorem eval_eq_of_point_game_eq_pure {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β → Bool) (a : α) (b : β) (v : Bool)
    (h1 : ((PMF.uniformOfFintype α).bind fun x =>
      (PMF.uniformOfFintype β).bind fun y => PMF.pure (f x y)) = PMF.pure v) :
    f a b = v := by
  have hmem : f a b ∈ ((PMF.uniformOfFintype α).bind fun x =>
      (PMF.uniformOfFintype β).bind fun y => PMF.pure (f x y)).support := by
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨a, mem_support_uniformOfFintype a, b, mem_support_uniformOfFintype b, rfl⟩
  rw [h1, PMF.mem_support_pure_iff] at hmem
  exact hmem

private theorem forall_mem_support_pure {α : Type*} {x : α} {P : α → Prop} (h : P x) :
    ∀ y ∈ (PMF.pure x).support, P y := fun _ hy => by
  rw [PMF.mem_support_pure_iff] at hy
  exact hy ▸ h

private theorem succProbability_shamirEpoch_shift_eq_one {d q k n E : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (e₀ : Fin (E + 1))
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (e_shift : Negacyclic ℤ d)
    (smudgLaw : Fin (E + 1) → PMF (Fin n → Negacyclic ℤ d))
    (fail : Negacyclic (ZMod q) d →
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq)) →
      (Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq)) →
      Negacyclic (ZMod q) d → Negacyclic ℤ d →
      (Fin (E + 1) → Fin n → Negacyclic ℤ d) → Bool)
    (hpoint : ∀ s, ∀ er ∈ errLaw.support, ∀ r₀ δ a e_sm,
      e_sm e₀ ∈ (smudgLaw e₀).support → fail s r₀ δ a (er + e_shift) e_sm = true) :
    Game.succProbability (secretLaw.bind fun s =>
      (PMF.uniformOfFintype
        (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r₀ =>
        (PMF.uniformOfFintype
          (Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun δ =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            (errLaw.map (· + e_shift)).bind fun er =>
              (PMF.piFin smudgLaw).map fun e_sm => fail s r₀ δ a er e_sm) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr <|
    PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun r₀ _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun δ _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun er' her' =>
    PMF.map_eq_pure_iff.mpr fun e_sm hsm_supp => ?_
  obtain ⟨er, her, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp her'
  exact hpoint s er her r₀ δ a e_sm ((PMF.mem_support_piFin_iff smudgLaw e_sm).mp hsm_supp e₀)

/-! ### Section 1: Dynamic-Committee `(k, n) → (k', n')` Shamir Re-Sharing Error Games -/

/-- Probabilistic decryption-error game for dynamic-committee `(k, n) → (k', n')` Shamir threshold
BFV decryption over `S_new`: draws `s ← secretLaw`, uniform old sharing randomness `r`, uniform
honest old-dealer randomness `r_h` (with fixed adversarial randomness `r_adv` for `i ≠ h`), uniform
ciphertext mask `a`, ciphertext error `e ← errLaw`, and new-committee smudging `e_sm' ← smudgLaw'`,
returning `true` iff `shamirBfvDecrypt` over `S_new` fails to recover `m`. -/
@[expose] noncomputable def shamirReshareBfvDecryptErrorGame {d t q k n k' n' : ℕ}
    [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (h : Fin n)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (S_new : Finset (Fin n')) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw' : PMF (Fin n' → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
      (PMF.uniformOfFintype
        (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))).bind fun r_h =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errLaw.bind fun e =>
            smudgLaw'.map fun e_sm' =>
              let ct := BFV.encrypt t s a e m
              let sh_new := shamirReshare hkn' hnq' S_dealer
                (Function.update r_adv h r_h) (shamirShare hkn hnq r s)
              decide (shamirBfvDecrypt t hcop' S_new ct
                (fun j => shamirPartial n' 1 ct (sh_new j) (e_sm' j)) ≠ m)

/-- Exact distribution reduction: with a qualified old coalition `S_dealer`
(`k + 1 ≤ S_dealer.card`), if either `h ∈ S_dealer` or `S_new` is qualified
(`k' + 1 ≤ S_new.card`), `shamirReshareBfvDecryptErrorGame` equals the fresh `(k', n')` game
`shamirBfvDecryptErrorGame` over `S_new`. -/
theorem shamirReshareBfvDecryptErrorGame_eq {d t q k n k' n' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (hDealer : k + 1 ≤ S_dealer.card)
    (h : Fin n) (S_new : Finset (Fin n')) (hh : h ∈ S_dealer ∨ k' + 1 ≤ S_new.card)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw' : PMF (Fin n' → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    shamirReshareBfvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer h r_adv S_new
      secretLaw errLaw smudgLaw' m =
    shamirBfvDecryptErrorGame hkn' hnq' hcop' S_new secretLaw errLaw smudgLaw' m := by
  unfold shamirReshareBfvDecryptErrorGame shamirBfvDecryptErrorGame
  refine congrArg secretLaw.bind (funext fun s => ?_)
  convert shamirReshare_bind_eq hkn hnq hkn' hnq' S_dealer hDealer h hh r_adv s
    (fun sh =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          smudgLaw'.map fun e_sm' =>
            let ct := BFV.encrypt t s a e m
            decide (shamirBfvDecrypt t hcop' S_new ct
              (fun j => shamirPartial n' 1 ct (sh j) (e_sm' j)) ≠ m))
    (fun hS_new r₁ r₂ => by
      simp only [shamirBfvDecrypt,
        shamirCombine_partial_eq_of_card hkn' hnq' 1 S_new hS_new r₁ r₂ s]
      rfl)

/-- Two-tail union bound for `shamirReshareBfvDecryptErrorGame`: collapses to `0` when
`d = 0 ∨ t = 1`, and otherwise reduces (for any `h`, with no `h ∈ S_dealer` requirement) via
`shamirReshareBfvDecryptErrorGame_eq` to `succProbability_shamirBfvDecryptErrorGame_le`. -/
theorem succProbability_shamirReshareBfvDecryptErrorGame_le {d t q k n k' n' B_e B_sm : ℕ}
    [Fact q.Prime] (ht : d ≠ 0 → 0 < t)
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (hDealer : d ≠ 0 → t ≠ 1 → k + 1 ≤ S_dealer.card)
    (h : Fin n)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (S_new : Finset (Fin n')) (hS_new : d ≠ 0 → t ≠ 1 → k' + 1 ≤ S_new.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw' : PMF (Fin n' → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → t ≠ 1 →
      2 * (t * (Nat.factorial n' ^ 2 * B_e + S_new.card * Nat.factorial n' ^ 2 * B_sm) +
        (q % t) * (Nat.factorial n' ^ 2 * (t - 1))) < q)
    {δ_e δ_sm : ℝ≥0}
    (he : d ≠ 0 → t ≠ 1 →
      errLaw.toOuterMeasure {e | ¬ ∀ j : Fin d, |e.coeffs j| ≤ (B_e : ℤ)} ≤ δ_e)
    (hsm : d ≠ 0 → t ≠ 1 →
      smudgLaw'.toOuterMeasure
        {e_sm' | ¬ ∀ j ∈ S_new, ∀ c : Fin d, |(e_sm' j).coeffs c| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirReshareBfvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer h r_adv S_new
      secretLaw errLaw smudgLaw' m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else δ_e + δ_sm := by
  exact succProbability_shamirReshare_le_of_eq ht
    (fun hdeg => succProbability_shamirReshare_eq_zero_of_deg hdeg hkn hnq hkn' hnq'
      secretLaw errLaw smudgLaw' m _)
    (fun hd ht1 _ => shamirReshareBfvDecryptErrorGame_eq hkn hnq hkn' hnq' hcop' S_dealer
      (hDealer hd ht1) h S_new (Or.inr (hS_new hd ht1)) r_adv secretLaw errLaw smudgLaw' m)
    (fun hd ht1 _ => succProbability_shamirBfvDecryptErrorGame_le hkn' hnq' hcop' S_new
      (hS_new hd ht1) secretLaw errLaw smudgLaw' m (hq hd ht1) (he hd ht1) (hsm hd ht1))

/-- Sub-Gaussian exponential tail bound for `shamirReshareBfvDecryptErrorGame`: collapses to `0`
when `d = 0 ∨ t = 1`, and otherwise applies `succProbability_shamirReshareBfvDecryptErrorGame_le`
with `RLWE.toOuterMeasure_polyOfCoeffLaw_le` and
`RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_subset_le`. -/
theorem succProbability_shamirReshareBfvDecryptErrorGame_le_of_subgaussian
    {d t q k n k' n' B_e B_sm : ℕ} [Fact q.Prime] (ht : d ≠ 0 → 0 < t)
    {Ω_e Ω_sm : Type*} [Finite Ω_e] [Finite Ω_sm]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (hDealer : d ≠ 0 → t ≠ 1 → k + 1 ≤ S_dealer.card)
    (h : Fin n)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (S_new : Finset (Fin n')) (hS_new : d ≠ 0 → t ≠ 1 → k' + 1 ≤ S_new.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : d ≠ 0 → t ≠ 1 → ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e j).toMeasure)
    (μ_sm : Fin n' × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_sm : d ≠ 0 → t ≠ 1 → ∀ i ∈ S_new, ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, j)).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → t ≠ 1 →
      2 * (t * (Nat.factorial n' ^ 2 * B_e + S_new.card * Nat.factorial n' ^ 2 * B_sm) +
        (q % t) * (Nat.factorial n' ^ 2 * (t - 1))) < q) :
    (shamirReshareBfvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer h r_adv S_new secretLaw
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun j => val_e (ω j))
      ((PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((S_new.card * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2)))) :=
  succProbability_shamirReshareBfvDecryptErrorGame_le ht hkn hnq hkn' hnq' hcop'
    S_dealer hDealer h r_adv S_new hS_new secretLaw _ _ m hq
    (fun hd ht1 => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hd ht1))
    (fun hd ht1 =>
      toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S_new μ_sm val_sm σ_sm B_sm (hsub_sm hd ht1))

/-- Exact `= 1` overflow failure for `shamirReshareBfvDecryptErrorGame`: shifting `errLaw` by
`(BFV.delta q t : ℤ) • BFV.plainLift δm` (`δm ≠ 0`) forces decryption failure with probability `1`
(for any `h`, with no `h ∈ S_dealer` requirement) via `shamirReshareBfvDecryptErrorGame_eq` and
`succProbability_shamirBfvDecryptErrorGame_shift_eq_one`. -/
theorem succProbability_shamirReshareBfvDecryptErrorGame_shift_eq_one
    {d t q k n k' n' B_e B_sm : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (hDealer : k + 1 ≤ S_dealer.card)
    (h : Fin n)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (S_new : Finset (Fin n')) (hS_new : k' + 1 ≤ S_new.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw' : PMF (Fin n' → Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support, ∀ j : Fin d, |e.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ e_sm' ∈ smudgLaw'.support, ∀ i ∈ S_new, ∀ j : Fin d, |(e_sm' i).coeffs j| ≤ (B_sm : ℤ))
    (m δm : Negacyclic (ZMod t) d) (hδm : δm ≠ 0)
    (hq : 2 * (t * (Nat.factorial n' ^ 2 * (B_e + q % t) +
      S_new.card * Nat.factorial n' ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n' ^ 2 * (t - 1))) < q) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (shamirReshareBfvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer h r_adv S_new secretLaw
      (errLaw.map (· + e_shift)) smudgLaw' m).succProbability = 1 := by
  intro e_shift
  rw [shamirReshareBfvDecryptErrorGame_eq hkn hnq hkn' hnq' hcop' S_dealer hDealer h S_new
    (Or.inr hS_new) r_adv secretLaw (errLaw.map (· + e_shift)) smudgLaw' m]
  exact succProbability_shamirBfvDecryptErrorGame_shift_eq_one hkn' hnq' hcop' S_new hS_new
    secretLaw errLaw smudgLaw' he hsm m δm hδm hq

/-- Probabilistic decryption-error game for dynamic-committee `(k, n) → (k', n')` Shamir threshold
BGV decryption over `S_new`: draws `s ← secretLaw`, uniform old sharing randomness `r`, uniform
honest old-dealer randomness `r_h` (with fixed adversarial randomness `r_adv` for `i ≠ h`), uniform
ciphertext mask `a`, ciphertext error `e ← errLaw`, and new-committee smudging `e_sm' ← smudgLaw'`,
returning `true` iff `shamirBgvDecrypt` over `S_new` fails to recover `m`. -/
@[expose] noncomputable def shamirReshareBgvDecryptErrorGame {d t q k n k' n' : ℕ}
    [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (h : Fin n)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (S_new : Finset (Fin n')) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw' : PMF (Fin n' → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
      (PMF.uniformOfFintype
        (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))).bind fun r_h =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errLaw.bind fun e =>
            smudgLaw'.map fun e_sm' =>
              let ct := BGV.encrypt t s a e m
              let sh_new := shamirReshare hkn' hnq' S_dealer
                (Function.update r_adv h r_h) (shamirShare hkn hnq r s)
              decide (shamirBgvDecrypt t hcop' S_new ct
                (fun j => shamirPartial n' (t : ℤ) ct (sh_new j) (e_sm' j)) ≠ m)

/-- Exact distribution reduction: with a qualified old coalition `S_dealer`
(`k + 1 ≤ S_dealer.card`), if either `h ∈ S_dealer` or `S_new` is qualified
(`k' + 1 ≤ S_new.card`), `shamirReshareBgvDecryptErrorGame` equals the fresh `(k', n')` game
`shamirBgvDecryptErrorGame` over `S_new`. -/
theorem shamirReshareBgvDecryptErrorGame_eq {d t q k n k' n' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (hDealer : k + 1 ≤ S_dealer.card)
    (h : Fin n) (S_new : Finset (Fin n')) (hh : h ∈ S_dealer ∨ k' + 1 ≤ S_new.card)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw' : PMF (Fin n' → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    shamirReshareBgvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer h r_adv S_new
      secretLaw errLaw smudgLaw' m =
    shamirBgvDecryptErrorGame hkn' hnq' hcop' S_new secretLaw errLaw smudgLaw' m := by
  unfold shamirReshareBgvDecryptErrorGame shamirBgvDecryptErrorGame
  refine congrArg secretLaw.bind (funext fun s => ?_)
  convert shamirReshare_bind_eq hkn hnq hkn' hnq' S_dealer hDealer h hh r_adv s
    (fun sh =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          smudgLaw'.map fun e_sm' =>
            let ct := BGV.encrypt t s a e m
            decide (shamirBgvDecrypt t hcop' S_new ct
              (fun j => shamirPartial n' (t : ℤ) ct (sh j) (e_sm' j)) ≠ m))
    (fun hS_new r₁ r₂ => by
      simp only [shamirBgvDecrypt,
        shamirCombine_partial_eq_of_card hkn' hnq' (t : ℤ) S_new hS_new r₁ r₂ s]
      rfl)

/-- Two-tail union bound for `shamirReshareBgvDecryptErrorGame`: collapses to `0` when
`d = 0 ∨ t = 1`, and otherwise reduces (for any `h`, with no `h ∈ S_dealer` requirement) via
`shamirReshareBgvDecryptErrorGame_eq` to `succProbability_shamirBgvDecryptErrorGame_le`. -/
theorem succProbability_shamirReshareBgvDecryptErrorGame_le {d t q k n k' n' B_e B_sm : ℕ}
    [Fact q.Prime] (ht : d ≠ 0 → 0 < t)
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (hDealer : d ≠ 0 → t ≠ 1 → k + 1 ≤ S_dealer.card)
    (h : Fin n)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (S_new : Finset (Fin n')) (hS_new : d ≠ 0 → t ≠ 1 → k' + 1 ≤ S_new.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw' : PMF (Fin n' → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → t ≠ 1 →
      2 * (Nat.factorial n' ^ 2 * (t / 2 + t * B_e) +
        S_new.card * Nat.factorial n' ^ 2 * t * B_sm) < q)
    {δ_e δ_sm : ℝ≥0}
    (he : d ≠ 0 → t ≠ 1 →
      errLaw.toOuterMeasure {e | ¬ ∀ j : Fin d, |e.coeffs j| ≤ (B_e : ℤ)} ≤ δ_e)
    (hsm : d ≠ 0 → t ≠ 1 →
      smudgLaw'.toOuterMeasure
        {e_sm' | ¬ ∀ j ∈ S_new, ∀ c : Fin d, |(e_sm' j).coeffs c| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirReshareBgvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer h r_adv S_new
      secretLaw errLaw smudgLaw' m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else δ_e + δ_sm := by
  exact succProbability_shamirReshare_le_of_eq ht
    (fun hdeg => succProbability_shamirReshare_eq_zero_of_deg hdeg hkn hnq hkn' hnq'
      secretLaw errLaw smudgLaw' m _)
    (fun hd ht1 _ => shamirReshareBgvDecryptErrorGame_eq hkn hnq hkn' hnq' hcop' S_dealer
      (hDealer hd ht1) h S_new (Or.inr (hS_new hd ht1)) r_adv secretLaw errLaw smudgLaw' m)
    (fun hd ht1 _ => succProbability_shamirBgvDecryptErrorGame_le hkn' hnq' hcop' S_new
      (hS_new hd ht1) secretLaw errLaw smudgLaw' m (hq hd ht1) (he hd ht1) (hsm hd ht1))

/-- Sub-Gaussian exponential tail bound for `shamirReshareBgvDecryptErrorGame`: collapses to `0`
when `d = 0 ∨ t = 1`, and otherwise applies `succProbability_shamirReshareBgvDecryptErrorGame_le`
with `RLWE.toOuterMeasure_polyOfCoeffLaw_le` and
`RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_subset_le`. -/
theorem succProbability_shamirReshareBgvDecryptErrorGame_le_of_subgaussian
    {d t q k n k' n' B_e B_sm : ℕ} [Fact q.Prime] (ht : d ≠ 0 → 0 < t)
    {Ω_e Ω_sm : Type*} [Finite Ω_e] [Finite Ω_sm]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (hDealer : d ≠ 0 → t ≠ 1 → k + 1 ≤ S_dealer.card)
    (h : Fin n)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (S_new : Finset (Fin n')) (hS_new : d ≠ 0 → t ≠ 1 → k' + 1 ≤ S_new.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : d ≠ 0 → t ≠ 1 → ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e j).toMeasure)
    (μ_sm : Fin n' × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_sm : d ≠ 0 → t ≠ 1 → ∀ i ∈ S_new, ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, j)).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → t ≠ 1 →
      2 * (Nat.factorial n' ^ 2 * (t / 2 + t * B_e) +
        S_new.card * Nat.factorial n' ^ 2 * t * B_sm) < q) :
    (shamirReshareBgvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer h r_adv S_new secretLaw
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun j => val_e (ω j))
      ((PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((S_new.card * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2)))) :=
  succProbability_shamirReshareBgvDecryptErrorGame_le ht hkn hnq hkn' hnq' hcop'
    S_dealer hDealer h r_adv S_new hS_new secretLaw _ _ m hq
    (fun hd ht1 => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hd ht1))
    (fun hd ht1 =>
      toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S_new μ_sm val_sm σ_sm B_sm (hsub_sm hd ht1))

/-- Exact `= 1` mod-`q` wrap-around failure for `shamirReshareBgvDecryptErrorGame`: shifting
`errLaw` by `Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)` when `¬ t ∣ q` and `0 < d` forces
decryption failure with probability `1` (for any `h`, with no `h ∈ S_dealer` requirement) via
`shamirReshareBgvDecryptErrorGame_eq` and
`succProbability_shamirBgvDecryptErrorGame_shift_eq_one` (which derives `t ≠ 0` from `hq`). -/
theorem succProbability_shamirReshareBgvDecryptErrorGame_shift_eq_one
    {d t q k n k' n' B_e B_sm : ℕ} [Fact q.Prime] [NeZero d] (hdvd : ¬ t ∣ q)
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S_dealer : Finset (Fin n)) (hDealer : k + 1 ≤ S_dealer.card)
    (h : Fin n)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (S_new : Finset (Fin n')) (hS_new : k' + 1 ≤ S_new.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw' : PMF (Fin n' → Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support, ∀ j : Fin d, |e.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ e_sm' ∈ smudgLaw'.support, ∀ i ∈ S_new, ∀ j : Fin d, |(e_sm' i).coeffs j| ≤ (B_sm : ℤ))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (Nat.factorial n' ^ 2 * (t / 2 + t * B_e + q % t) +
      S_new.card * Nat.factorial n' ^ 2 * t * B_sm) < q) :
    let e_shift : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)
    (shamirReshareBgvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer h r_adv S_new secretLaw
      (errLaw.map (· + e_shift)) smudgLaw' m).succProbability = 1 := by
  intro e_shift
  rw [shamirReshareBgvDecryptErrorGame_eq hkn hnq hkn' hnq' hcop' S_dealer hDealer h S_new
    (Or.inr hS_new) r_adv secretLaw (errLaw.map (· + e_shift)) smudgLaw' m]
  exact succProbability_shamirBgvDecryptErrorGame_shift_eq_one hdvd hkn' hnq' hcop' S_new hS_new
    secretLaw errLaw smudgLaw' he hsm m hq

/-! ### Section 2: Proactive Multi-Epoch Shamir Refresh Error Games -/

private theorem shamirEpoch_zero_eq {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : Fin 1 → PMF (Fin n → Negacyclic ℤ d))
    (P : Fin 1 → Negacyclic (ZMod q) d →
      (Fin n → Negacyclic (ZMod q) d) → Negacyclic (ZMod q) d →
      Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) → Prop)
    [∀ e s sh a er e_sm, Decidable (P e s sh a er e_sm)] :
    secretLaw.bind (fun s =>
      (PMF.uniformOfFintype
        (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r₀ =>
        (PMF.uniformOfFintype
          (Fin 0 → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun δ =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            errLaw.bind fun er =>
              (PMF.piFin smudgLaw).map fun e_sm =>
                decide (∃ e : Fin 1,
                  P e s (shamirFHEEpochShares hkn hnq r₀ δ s e) a er (e_sm e))) =
    secretLaw.bind fun s =>
      (PMF.uniformOfFintype
        (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errLaw.bind fun er =>
            (smudgLaw 0).map fun e_sm => decide (P 0 s (shamirShare hkn hnq r s) a er e_sm) := by
  refine congrArg secretLaw.bind (funext fun s => congrArg (PMF.bind _) (funext fun r₀ => ?_))
  have hsh : ∀ δ : Fin 0 → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq),
      shamirFHEEpochShares hkn hnq r₀ δ s 0 = shamirShare hkn hnq r₀ s := fun δ => by
    funext i
    ext j
    simp [shamirFHEEpochShares, shamirShare, Shamir.epochShares_zero]
  simp only [PMF.piFin, PMF.map_bind, PMF.pure_map, Fin.exists_fin_one, Fin.cons_zero, hsh,
    PMF.bind_const]
  rfl

/-- Probabilistic all-epoch decryption-error game for proactive `(E + 1)`-epoch Shamir threshold
BFV decryption: draws `s ← secretLaw`, uniform initial randomness `r₀`, uniform refresh randomness
`δ`, uniform ciphertext mask `a`, ciphertext error `er ← errLaw`, and independent per-epoch
smudging `e_sm ← PMF.piFin smudgLaw`, returning `true` iff some epoch `e : Fin (E + 1)` fails to
recover `m` via `shamirBfvDecrypt` over `S e`. -/
@[expose] noncomputable def shamirEpochBfvDecryptErrorGame {d t q k n E : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin (E + 1) → Finset (Fin n)) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : Fin (E + 1) → PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r₀ =>
      (PMF.uniformOfFintype
        (Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun δ =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errLaw.bind fun er =>
            (PMF.piFin smudgLaw).map fun e_sm =>
              let ct := BFV.encrypt t s a er m
              decide (∃ e : Fin (E + 1),
                shamirBfvDecrypt t hcop (S e) ct
                  (fun i => shamirPartial n 1 ct
                    (shamirFHEEpochShares hkn hnq r₀ δ s e i) (e_sm e i)) ≠ m)

/-- At `E = 0` (no refreshes), `shamirEpochBfvDecryptErrorGame` equals
`shamirBfvDecryptErrorGame` over `S 0` and `smudgLaw 0`. -/
theorem shamirEpochBfvDecryptErrorGame_zero_eq {d t q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin 1 → Finset (Fin n)) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw : Fin 1 → PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    shamirEpochBfvDecryptErrorGame hkn hnq hcop S secretLaw errLaw smudgLaw m =
    shamirBfvDecryptErrorGame hkn hnq hcop (S 0) secretLaw errLaw (smudgLaw 0) m := by
  unfold shamirEpochBfvDecryptErrorGame shamirBfvDecryptErrorGame
  exact shamirEpoch_zero_eq hkn hnq secretLaw errLaw smudgLaw fun e s sh a er e_sm =>
    let ct := BFV.encrypt t s a er m
    shamirBfvDecrypt t hcop (S e) ct
      (fun i => shamirPartial n 1 ct (sh i) (e_sm i)) ≠ m

/-- All-epoch union bound for `shamirEpochBfvDecryptErrorGame`: collapses to `0` when
`d = 0 ∨ t = 1`, and otherwise bounds failure in any epoch `e : Fin (E + 1)` by
`δ_e + ∑ e, δ_sm e` via `shamirBfvDecrypt_epoch_correct`. -/
theorem succProbability_shamirEpochBfvDecryptErrorGame_le {d t q k n E B_e : ℕ}
    [Fact q.Prime] (ht : d ≠ 0 → 0 < t)
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin (E + 1) → Finset (Fin n)) (B_sm : Fin (E + 1) → ℕ)
    (hS : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1), k + 1 ≤ (S e).card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : Fin (E + 1) → PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1),
      2 * (t * (Nat.factorial n ^ 2 * B_e + (S e).card * Nat.factorial n ^ 2 * B_sm e) +
        (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q)
    {δ_e : ℝ≥0} {δ_sm : Fin (E + 1) → ℝ≥0}
    (he : d ≠ 0 → t ≠ 1 →
      errLaw.toOuterMeasure {er | ¬ ∀ j : Fin d, |er.coeffs j| ≤ (B_e : ℤ)} ≤ δ_e)
    (hsm : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1),
      (smudgLaw e).toOuterMeasure
        {x | ¬ ∀ i ∈ S e, ∀ j : Fin d, |(x i).coeffs j| ≤ (B_sm e : ℤ)} ≤ δ_sm e) :
    (shamirEpochBfvDecryptErrorGame hkn hnq hcop S secretLaw errLaw smudgLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else δ_e + ∑ e : Fin (E + 1), δ_sm e := by
  unfold shamirEpochBfvDecryptErrorGame
  exact succProbability_shamirEpoch_le ht hkn hnq secretLaw errLaw smudgLaw m
    (fun er => ∀ j : Fin d, |er.coeffs j| ≤ (B_e : ℤ))
    (fun e x => ∀ i ∈ S e, ∀ j : Fin d, |(x i).coeffs j| ≤ (B_sm e : ℤ))
    (fun e s sh a er x =>
      let ct := BFV.encrypt t s a er m
      shamirBfvDecrypt t hcop (S e) ct (fun i => shamirPartial n 1 ct (sh i) (x i)))
    (fun hd ht1 _ e s r₀ δ a er x her hsm' =>
      shamirBfvDecrypt_epoch_correct hkn hnq hcop r₀ δ s e (S e) (hS hd ht1 e)
        (BFV.encrypt t s a er m) m er x (BFV.phase_encrypt t s a er m) her hsm' (hq hd ht1 e))
    he hsm

/-- Sub-Gaussian exponential tail bound for `shamirEpochBfvDecryptErrorGame`: collapses to `0`
when `d = 0 ∨ t = 1`, and otherwise applies `succProbability_shamirEpochBfvDecryptErrorGame_le`
with `RLWE.toOuterMeasure_polyOfCoeffLaw_le` and
`RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_subset_le`. -/
theorem succProbability_shamirEpochBfvDecryptErrorGame_le_of_subgaussian
    {d t q k n E B_e : ℕ} [Fact q.Prime] (ht : d ≠ 0 → 0 < t)
    {Ω_e Ω_sm : Type*} [Finite Ω_e] [Finite Ω_sm]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin (E + 1) → Finset (Fin n)) (B_sm : Fin (E + 1) → ℕ)
    (hS : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1), k + 1 ≤ (S e).card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : d ≠ 0 → t ≠ 1 → ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e j).toMeasure)
    (μ_sm : Fin (E + 1) → Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ)
    (σ_sm : Fin (E + 1) → ℝ≥0)
    (hsub_sm : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1), ∀ i ∈ S e, ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm e ^ 2) (μ_sm e (i, j)).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1),
      2 * (t * (Nat.factorial n ^ 2 * B_e + (S e).card * Nat.factorial n ^ 2 * B_sm e) +
        (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    (shamirEpochBfvDecryptErrorGame hkn hnq hcop S secretLaw
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun j => val_e (ω j))
      (fun e => (PMF.pi (μ_sm e)).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        ∑ e : Fin (E + 1), Real.toNNReal ((((S e).card * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_sm e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm e : ℝ) ^ 2)))) :=
  succProbability_shamirEpochBfvDecryptErrorGame_le ht hkn hnq hcop S B_sm hS secretLaw _ _ m hq
    (δ_e := Real.toNNReal ((d : ℝ) *
      (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))))
    (δ_sm := fun e => Real.toNNReal ((((S e).card * d : ℕ) : ℝ) *
      (2 * Real.exp (-((B_sm e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm e : ℝ) ^ 2)))))
    (fun hd ht1 => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hd ht1))
    (fun hd ht1 e => toOuterMeasure_polyFamilyOfCoeffLaw_subset_le (S e) (μ_sm e) val_sm
      (σ_sm e) (B_sm e) (hsub_sm hd ht1 e))

/-- Exact `= 1` overflow failure for `shamirEpochBfvDecryptErrorGame`: if any single epoch
`e₀ : Fin (E + 1)` has `k + 1 ≤ (S e₀).card`, `B_sm`-bounded smudging support, and meets the
shifted BFV noise budget at `B_e + q % t`, shifting `errLaw` by
`(BFV.delta q t : ℤ) • BFV.plainLift δm` (`δm ≠ 0`) forces failure at `e₀` on every supported
draw. -/
theorem succProbability_shamirEpochBfvDecryptErrorGame_shift_eq_one
    {d t q k n E B_e B_sm : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin (E + 1) → Finset (Fin n)) (e₀ : Fin (E + 1)) (hS : k + 1 ≤ (S e₀).card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : Fin (E + 1) → PMF (Fin n → Negacyclic ℤ d))
    (he : ∀ er ∈ errLaw.support, ∀ j : Fin d, |er.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ x ∈ (smudgLaw e₀).support, ∀ i ∈ S e₀, ∀ j : Fin d, |(x i).coeffs j| ≤ (B_sm : ℤ))
    (m δm : Negacyclic (ZMod t) d) (hδm : δm ≠ 0)
    (hq : 2 * (t * (Nat.factorial n ^ 2 * (B_e + q % t) +
      (S e₀).card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (shamirEpochBfvDecryptErrorGame hkn hnq hcop S secretLaw (errLaw.map (· + e_shift))
      smudgLaw m).succProbability = 1 := by
  intro e_shift
  refine succProbability_shamirEpoch_shift_eq_one hkn hnq e₀ secretLaw errLaw e_shift smudgLaw _
    fun s er her r₀ δ a e_sm hsm₀ => ?_
  have h1 := succProbability_shamirBfvDecryptErrorGame_shift_eq_one hkn hnq hcop (S e₀) hS
    (PMF.pure s) (PMF.pure er) (PMF.pure (e_sm e₀))
    (forall_mem_support_pure (he er her))
    (forall_mem_support_pure (hsm (e_sm e₀) hsm₀))
    m δm hδm hq
  have hp := Game.succProbability_eq_one_iff.mp h1
  simp only [shamirBfvDecryptErrorGame, PMF.pure_bind, PMF.map, Function.comp_def] at hp
  let r_e₀ := fun j =>
    Shamir.epochRandomness (Shamir.zmodShamirParams hkn hnq) (r₀ j) (fun u => δ u j) e₀
  have hne := decide_eq_true_eq.mp (eval_eq_of_point_game_eq_pure _ r_e₀ a true hp)
  simp only [decide_eq_true_eq]
  exact ⟨e₀, hne⟩

/-- Probabilistic all-epoch decryption-error game for proactive `(E + 1)`-epoch Shamir threshold
BGV decryption: draws `s ← secretLaw`, uniform initial randomness `r₀`, uniform refresh randomness
`δ`, uniform ciphertext mask `a`, ciphertext error `er ← errLaw`, and independent per-epoch
smudging `e_sm ← PMF.piFin smudgLaw`, returning `true` iff some epoch `e : Fin (E + 1)` fails to
recover `m` via `shamirBgvDecrypt` over `S e`. -/
@[expose] noncomputable def shamirEpochBgvDecryptErrorGame {d t q k n E : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin (E + 1) → Finset (Fin n)) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : Fin (E + 1) → PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r₀ =>
      (PMF.uniformOfFintype
        (Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun δ =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errLaw.bind fun er =>
            (PMF.piFin smudgLaw).map fun e_sm =>
              let ct := BGV.encrypt t s a er m
              decide (∃ e : Fin (E + 1),
                shamirBgvDecrypt t hcop (S e) ct
                  (fun i => shamirPartial n (t : ℤ) ct
                    (shamirFHEEpochShares hkn hnq r₀ δ s e i) (e_sm e i)) ≠ m)

/-- At `E = 0` (no refreshes), `shamirEpochBgvDecryptErrorGame` equals
`shamirBgvDecryptErrorGame` over `S 0` and `smudgLaw 0`. -/
theorem shamirEpochBgvDecryptErrorGame_zero_eq {d t q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin 1 → Finset (Fin n)) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw : Fin 1 → PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    shamirEpochBgvDecryptErrorGame hkn hnq hcop S secretLaw errLaw smudgLaw m =
    shamirBgvDecryptErrorGame hkn hnq hcop (S 0) secretLaw errLaw (smudgLaw 0) m := by
  unfold shamirEpochBgvDecryptErrorGame shamirBgvDecryptErrorGame
  exact shamirEpoch_zero_eq hkn hnq secretLaw errLaw smudgLaw fun e s sh a er e_sm =>
    let ct := BGV.encrypt t s a er m
    shamirBgvDecrypt t hcop (S e) ct
      (fun i => shamirPartial n (t : ℤ) ct (sh i) (e_sm i)) ≠ m

/-- All-epoch union bound for `shamirEpochBgvDecryptErrorGame`: collapses to `0` when
`d = 0 ∨ t = 1`, and otherwise bounds failure in any epoch `e : Fin (E + 1)` by
`δ_e + ∑ e, δ_sm e` via `shamirBgvDecrypt_epoch_correct`. -/
theorem succProbability_shamirEpochBgvDecryptErrorGame_le {d t q k n E B_e : ℕ}
    [Fact q.Prime] (ht : d ≠ 0 → 0 < t)
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin (E + 1) → Finset (Fin n)) (B_sm : Fin (E + 1) → ℕ)
    (hS : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1), k + 1 ≤ (S e).card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : Fin (E + 1) → PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1),
      2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e) +
        (S e).card * Nat.factorial n ^ 2 * t * B_sm e) < q)
    {δ_e : ℝ≥0} {δ_sm : Fin (E + 1) → ℝ≥0}
    (he : d ≠ 0 → t ≠ 1 →
      errLaw.toOuterMeasure {er | ¬ ∀ j : Fin d, |er.coeffs j| ≤ (B_e : ℤ)} ≤ δ_e)
    (hsm : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1),
      (smudgLaw e).toOuterMeasure
        {x | ¬ ∀ i ∈ S e, ∀ j : Fin d, |(x i).coeffs j| ≤ (B_sm e : ℤ)} ≤ δ_sm e) :
    (shamirEpochBgvDecryptErrorGame hkn hnq hcop S secretLaw errLaw smudgLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else δ_e + ∑ e : Fin (E + 1), δ_sm e := by
  unfold shamirEpochBgvDecryptErrorGame
  refine succProbability_shamirEpoch_le ht hkn hnq secretLaw errLaw smudgLaw m
    (fun er => ∀ j : Fin d, |er.coeffs j| ≤ (B_e : ℤ))
    (fun e x => ∀ i ∈ S e, ∀ j : Fin d, |(x i).coeffs j| ≤ (B_sm e : ℤ))
    (fun e s sh a er x =>
      let ct := BGV.encrypt t s a er m
      shamirBgvDecrypt t hcop (S e) ct (fun i => shamirPartial n (t : ℤ) ct (sh i) (x i)))
    (fun hd ht1 _ e s r₀ δ a er x her hsm' =>
      shamirBgvDecrypt_epoch_correct hkn hnq hcop r₀ δ s e (S e) (hS hd ht1 e)
        (BGV.encrypt t s a er m) (centerLiftPoly m + (t : ℤ) • er) m x
        (BGV.phase_encrypt t s a er m)
        (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
        (BGV.abs_encrypt_phase_le m her) hsm' (hq hd ht1 e))
    he hsm

/-- Sub-Gaussian exponential tail bound for `shamirEpochBgvDecryptErrorGame`: collapses to `0`
when `d = 0 ∨ t = 1`, and otherwise applies `succProbability_shamirEpochBgvDecryptErrorGame_le`
with `RLWE.toOuterMeasure_polyOfCoeffLaw_le` and
`RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_subset_le`. -/
theorem succProbability_shamirEpochBgvDecryptErrorGame_le_of_subgaussian
    {d t q k n E B_e : ℕ} [Fact q.Prime] (ht : d ≠ 0 → 0 < t)
    {Ω_e Ω_sm : Type*} [Finite Ω_e] [Finite Ω_sm]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin (E + 1) → Finset (Fin n)) (B_sm : Fin (E + 1) → ℕ)
    (hS : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1), k + 1 ≤ (S e).card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : d ≠ 0 → t ≠ 1 → ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e j).toMeasure)
    (μ_sm : Fin (E + 1) → Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ)
    (σ_sm : Fin (E + 1) → ℝ≥0)
    (hsub_sm : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1), ∀ i ∈ S e, ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm e ^ 2) (μ_sm e (i, j)).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : d ≠ 0 → t ≠ 1 → ∀ e : Fin (E + 1),
      2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e) +
        (S e).card * Nat.factorial n ^ 2 * t * B_sm e) < q) :
    (shamirEpochBgvDecryptErrorGame hkn hnq hcop S secretLaw
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun j => val_e (ω j))
      (fun e => (PMF.pi (μ_sm e)).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        ∑ e : Fin (E + 1), Real.toNNReal ((((S e).card * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_sm e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm e : ℝ) ^ 2)))) :=
  succProbability_shamirEpochBgvDecryptErrorGame_le ht hkn hnq hcop S B_sm hS secretLaw _ _ m hq
    (δ_e := Real.toNNReal ((d : ℝ) *
      (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))))
    (δ_sm := fun e => Real.toNNReal ((((S e).card * d : ℕ) : ℝ) *
      (2 * Real.exp (-((B_sm e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm e : ℝ) ^ 2)))))
    (fun hd ht1 => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hd ht1))
    (fun hd ht1 e => toOuterMeasure_polyFamilyOfCoeffLaw_subset_le (S e) (μ_sm e) val_sm
      (σ_sm e) (B_sm e) (hsub_sm hd ht1 e))

/-- Exact `= 1` mod-`q` wrap-around failure for `shamirEpochBgvDecryptErrorGame`: if any single
epoch `e₀ : Fin (E + 1)` has `k + 1 ≤ (S e₀).card`, `B_sm`-bounded smudging support, and meets the
shifted BGV noise budget (which also forces `t ≠ 0`), shifting `errLaw` by
`Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)` when `¬ t ∣ q` and `0 < d` forces failure at `e₀`
on every supported draw. -/
theorem succProbability_shamirEpochBgvDecryptErrorGame_shift_eq_one
    {d t q k n E B_e B_sm : ℕ} [Fact q.Prime] [NeZero d] (hdvd : ¬ t ∣ q)
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Fin (E + 1) → Finset (Fin n)) (e₀ : Fin (E + 1)) (hS : k + 1 ≤ (S e₀).card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : Fin (E + 1) → PMF (Fin n → Negacyclic ℤ d))
    (he : ∀ er ∈ errLaw.support, ∀ j : Fin d, |er.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ x ∈ (smudgLaw e₀).support, ∀ i ∈ S e₀, ∀ j : Fin d, |(x i).coeffs j| ≤ (B_sm : ℤ))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e + q % t) +
      (S e₀).card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    let e_shift : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)
    (shamirEpochBgvDecryptErrorGame hkn hnq hcop S secretLaw (errLaw.map (· + e_shift))
      smudgLaw m).succProbability = 1 := by
  intro e_shift
  refine succProbability_shamirEpoch_shift_eq_one hkn hnq e₀ secretLaw errLaw e_shift smudgLaw _
    fun s er her r₀ δ a e_sm hsm₀ => ?_
  have h1 := succProbability_shamirBgvDecryptErrorGame_shift_eq_one hdvd hkn hnq hcop (S e₀) hS
    (PMF.pure s) (PMF.pure er) (PMF.pure (e_sm e₀))
    (forall_mem_support_pure (he er her))
    (forall_mem_support_pure (hsm (e_sm e₀) hsm₀))
    m hq
  have hp := Game.succProbability_eq_one_iff.mp h1
  simp only [shamirBgvDecryptErrorGame, PMF.pure_bind, PMF.map, Function.comp_def] at hp
  let r_e₀ := fun j =>
    Shamir.epochRandomness (Shamir.zmodShamirParams hkn hnq) (r₀ j) (fun u => δ u j) e₀
  have hne := decide_eq_true_eq.mp (eval_eq_of_point_game_eq_pure _ r_e₀ a true hp)
  simp only [decide_eq_true_eq]
  exact ⟨e₀, hne⟩

/-! ### Section 3: Closed Non-Degenerate Witnesses -/

private noncomputable def witCoinPoly (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (PMF.pi fun _ : Fin d => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun j => if ω j then (1 : ℤ) else -1

private noncomputable def witSecretLaw (q d : ℕ) : PMF (Negacyclic (ZMod q) d) :=
  (witCoinPoly d).map castPoly

private theorem mem_support_witCoinPoly {d : ℕ} {e : Negacyclic ℤ d}
    (he : e ∈ (witCoinPoly d).support) (j : Fin d) : |e.coeffs j| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  cases h : ω j <;> simp [h]

private theorem witExpNeg18_lt : Real.exp (-18) < (262144 : ℝ)⁻¹ := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero' ℝ)]
  have hpow : (2 : ℝ) ^ 18 < (Real.exp 1) ^ 18 := by gcongr
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  norm_num at hpow
  rw [Real.exp_neg]
  exact inv_strictAnti₀ (by norm_num) hpow

-- Witness 1 (Proactive multi-epoch BFV and BGV refresh): `E = 2` (3 epochs), `k = 1, n = 3`,
-- `d = 2, t = 5, q = 7001`, mobile coalitions `S = ![{0, 1}, {1, 2}, {0, 2}]` covering all of
-- `Fin 3`. Proves `< 1` sub-Gaussian bounds (`σ = 1`, `B = 5`) and `= 1` shift failure at `e₀ = 1`
-- (BFV) and `e₀ = 2` (BGV) while leaving other epochs' smudging wide (`polyUniformPMF 2 100`).
private example :
    ∃ hq : Fact (Nat.Prime 7001),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 7001 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
      let δm : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 0]
      let eBfv : Negacyclic ℤ 2 := (BFV.delta 7001 5 : ℤ) • BFV.plainLift δm
      let eBgv : Negacyclic ℤ 2 := Negacyclic.ofCoeffs fun _ => ((7001 / 5 : ℕ) : ℤ)
      let smCoin : Fin 3 → PMF (Fin 3 → Negacyclic ℤ 2) := fun _ =>
        (PMF.pi fun _ : Fin 3 × Fin 2 => PMF.uniformOfFintype Bool).map
          fun ω i => Negacyclic.ofCoeffs fun j => if ω (i, j) then (1 : ℤ) else -1
      let smMixBfv : Fin 3 → PMF (Fin 3 → Negacyclic ℤ 2) := fun e =>
        piFintype fun _ : Fin 3 => polyUniformPMF 2 (if e = 1 then 1 else 100)
      let smMixBgv : Fin 3 → PMF (Fin 3 → Negacyclic ℤ 2) := fun e =>
        piFintype fun _ : Fin 3 => polyUniformPMF 2 (if e = 2 then 1 else 100)
      (⋃ e : Fin 3, (S e : Set (Fin 3))) = Set.univ ∧
        (shamirEpochBfvDecryptErrorGame hkn hnq hcop S (witSecretLaw 7001 2)
          (witCoinPoly 2) smCoin m).succProbability < 1 ∧
        (shamirEpochBfvDecryptErrorGame hkn hnq hcop S (witSecretLaw 7001 2)
          ((witCoinPoly 2).map (· + eBfv)) smMixBfv m).succProbability = 1 ∧
        (shamirEpochBgvDecryptErrorGame hkn hnq hcop S (witSecretLaw 7001 2)
          (witCoinPoly 2) smCoin m).succProbability < 1 ∧
        (shamirEpochBgvDecryptErrorGame hkn hnq hcop S (witSecretLaw 7001 2)
          ((witCoinPoly 2).map (· + eBgv)) smMixBgv m).succProbability = 1 := by
  have hq : Fact (Nat.Prime 7001) := ⟨by norm_num⟩
  let S : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
  have hcov : (⋃ e : Fin 3, (S e : Set (Fin 3))) = Set.univ := by
    ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have htail :
      Real.toNNReal ((2 : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      ∑ e : Fin 3, Real.toNNReal ((((S e).card * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
    have hcard : ∀ e : Fin 3, ((S e).card * 2 : ℕ) = 4 := fun e => by fin_cases e <;> decide
    have hneg : -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -18 := by norm_num
    simp_rw [hcard, hneg, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_nsmul, NNReal.coe_one,
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have hinv := witExpNeg18_lt
    norm_num [nsmul_eq_mul]
    linarith
  have hbfvLt := succProbability_shamirEpochBfvDecryptErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 7001) (k := 1) (n := 3) (E := 2) (B_e := 5)
    (fun _ => by decide) (by decide) (by decide) (by decide) S (fun _ => 5)
    (fun _ _ e => by fin_cases e <;> decide) (witSecretLaw 7001 2)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) (fun _ => 1)
    (fun _ _ _ _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (Negacyclic.ofCoeffs ![1, 2]) (fun _ _ e => by fin_cases e <;> decide)
  have hbgvLt := succProbability_shamirEpochBgvDecryptErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 7001) (k := 1) (n := 3) (E := 2) (B_e := 5)
    (fun _ => by decide) (by decide) (by decide) (by decide) S (fun _ => 5)
    (fun _ _ e => by fin_cases e <;> decide) (witSecretLaw 7001 2)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) (fun _ => 1)
    (fun _ _ _ _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (Negacyclic.ofCoeffs ![1, 2]) (fun _ _ e => by fin_cases e <;> decide)
  have hbox : ∀ x ∈ (piFintype fun _ : Fin 3 => polyUniformPMF 2 1).support,
      ∀ i : Fin 3, ∀ j : Fin 2, |(x i).coeffs j| ≤ (1 : ℤ) := fun _ hx i =>
    (mem_support_polyUniformPMF 2 1 _).mp ((mem_support_piFintype_iff _ _).mp hx i)
  simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, ↓reduceIte] at hbfvLt hbgvLt
  refine ⟨hq, hcov, hbfvLt.trans_lt htail,
    succProbability_shamirEpochBfvDecryptErrorGame_shift_eq_one
      (d := 2) (t := 5) (q := 7001) (k := 1) (n := 3) (E := 2) (B_e := 1) (B_sm := 1)
      (by decide) (by decide) (by decide) S 1 (by decide) (witSecretLaw 7001 2) (witCoinPoly 2)
      (fun e => piFintype fun _ : Fin 3 => polyUniformPMF 2 (if e = 1 then 1 else 100))
      (fun _ he => mem_support_witCoinPoly he) (fun x hx i _ => hbox x hx i)
      (Negacyclic.ofCoeffs ![1, 2]) (Negacyclic.ofCoeffs ![1, 0]) (by decide) (by decide),
    hbgvLt.trans_lt htail,
    succProbability_shamirEpochBgvDecryptErrorGame_shift_eq_one
      (d := 2) (t := 5) (q := 7001) (k := 1) (n := 3) (E := 2) (B_e := 1) (B_sm := 1)
      (by decide) (by decide) (by decide) (by decide) S 2 (by decide) (witSecretLaw 7001 2)
      (witCoinPoly 2)
      (fun e => piFintype fun _ : Fin 3 => polyUniformPMF 2 (if e = 2 then 1 else 100))
      (fun _ he => mem_support_witCoinPoly he) (fun x hx i _ => hbox x hx i)
      (Negacyclic.ofCoeffs ![1, 2]) (by decide)⟩

-- Witness 2 (Cross-committee `(k = 1, n = 3) → (k' = 2, n' = 4)` resharing): changes BOTH degree
-- (`k' ≠ k`) and committee size (`n' ≠ n`) at `q = 131071, t = 5, d = 2`, with qualified old
-- coalition `S_dealer = {0, 2}`, dealer index `h = 1 ∉ S_dealer` (demonstrating no `h ∈ S_dealer`
-- requirement), adversarial dealer randomness `r_adv`, and new coalition `S_new = {1, 2, 3}`.
-- Proves `< 1` sub-Gaussian bounds and `= 1` shift failure for BFV and BGV.
private example :
    ∃ hq : Fact (Nat.Prime 131071),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 131071 := by decide
      let hkn' : 2 < 4 := by decide
      let hnq' : 4 < 131071 := by decide
      let hcop' : Nat.Coprime (Nat.factorial 4) 5 := by decide
      let S_dealer : Finset (Fin 3) := {0, 2}
      let S_new : Finset (Fin 4) := {1, 2, 3}
      let r_adv : Fin 3 → Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq') :=
        fun i _ _ => (i.val + 1 : ZMod 131071)
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 3]
      let δm : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 0]
      let eBfv : Negacyclic ℤ 2 := (BFV.delta 131071 5 : ℤ) • BFV.plainLift δm
      let eBgv : Negacyclic ℤ 2 := Negacyclic.ofCoeffs fun _ => ((131071 / 5 : ℕ) : ℤ)
      let smCoin : PMF (Fin 4 → Negacyclic ℤ 2) :=
        (PMF.pi fun _ : Fin 4 × Fin 2 => PMF.uniformOfFintype Bool).map
          fun ω i => Negacyclic.ofCoeffs fun j => if ω (i, j) then (1 : ℤ) else -1
      let smBox : PMF (Fin 4 → Negacyclic ℤ 2) := piFintype fun _ : Fin 4 => polyUniformPMF 2 1
      (1 : ℕ) ≠ 2 ∧ (3 : ℕ) ≠ 4 ∧ (1 : Fin 3) ∉ S_dealer ∧
        (shamirReshareBfvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer 1 r_adv S_new
          (witSecretLaw 131071 2) (witCoinPoly 2) smCoin m).succProbability < 1 ∧
        (shamirReshareBfvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer 1 r_adv S_new
          (witSecretLaw 131071 2) ((witCoinPoly 2).map (· + eBfv)) smBox m).succProbability = 1 ∧
        (shamirReshareBgvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer 1 r_adv S_new
          (witSecretLaw 131071 2) (witCoinPoly 2) smCoin m).succProbability < 1 ∧
        (shamirReshareBgvDecryptErrorGame hkn hnq hkn' hnq' hcop' S_dealer 1 r_adv S_new
          (witSecretLaw 131071 2) ((witCoinPoly 2).map (· + eBgv)) smBox m).succProbability =
          1 := by
  have hq : Fact (Nat.Prime 131071) := ⟨by norm_num⟩
  have htail :
      Real.toNNReal ((2 : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((({1, 2, 3} : Finset (Fin 4)).card * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
    have hcard : (({1, 2, 3} : Finset (Fin 4)).card * 2 : ℕ) = 6 := by decide
    have hneg : -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -18 := by norm_num
    rw [hcard, hneg, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have hinv := witExpNeg18_lt
    norm_num
    linarith
  have hbfvLt := succProbability_shamirReshareBfvDecryptErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 131071) (k := 1) (n := 3) (k' := 2) (n' := 4) (B_e := 5) (B_sm := 5)
    (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ({0, 2} : Finset (Fin 3)) (fun _ _ => by decide) 1
    (fun i _ _ => (i.val + 1 : ZMod 131071)) ({1, 2, 3} : Finset (Fin 4)) (fun _ _ => by decide)
    (witSecretLaw 131071 2)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (Negacyclic.ofCoeffs ![2, 3]) (fun _ _ => by decide)
  have hbgvLt := succProbability_shamirReshareBgvDecryptErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 131071) (k := 1) (n := 3) (k' := 2) (n' := 4) (B_e := 5) (B_sm := 5)
    (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ({0, 2} : Finset (Fin 3)) (fun _ _ => by decide) 1
    (fun i _ _ => (i.val + 1 : ZMod 131071)) ({1, 2, 3} : Finset (Fin 4)) (fun _ _ => by decide)
    (witSecretLaw 131071 2)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (Negacyclic.ofCoeffs ![2, 3]) (fun _ _ => by decide)
  simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, ↓reduceIte] at hbfvLt hbgvLt
  refine ⟨hq, by decide, by decide, by decide, hbfvLt.trans_lt htail,
    succProbability_shamirReshareBfvDecryptErrorGame_shift_eq_one
      (d := 2) (t := 5) (q := 131071) (k := 1) (n := 3) (k' := 2) (n' := 4) (B_e := 1) (B_sm := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ({0, 2} : Finset (Fin 3)) (by decide) 1
      (fun i _ _ => (i.val + 1 : ZMod 131071)) ({1, 2, 3} : Finset (Fin 4)) (by decide)
      (witSecretLaw 131071 2) (witCoinPoly 2) (piFintype fun _ : Fin 4 => polyUniformPMF 2 1)
      (fun _ he => mem_support_witCoinPoly he)
      (fun _ hsm i _ =>
        (mem_support_polyUniformPMF 2 1 _).mp ((mem_support_piFintype_iff _ _).mp hsm i))
      (Negacyclic.ofCoeffs ![2, 3]) (Negacyclic.ofCoeffs ![1, 0]) (by decide) (by decide),
    hbgvLt.trans_lt htail,
    succProbability_shamirReshareBgvDecryptErrorGame_shift_eq_one
      (d := 2) (t := 5) (q := 131071) (k := 1) (n := 3) (k' := 2) (n' := 4) (B_e := 1) (B_sm := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ({0, 2} : Finset (Fin 3)) (by decide) 1
      (fun i _ _ => (i.val + 1 : ZMod 131071)) ({1, 2, 3} : Finset (Fin 4)) (by decide)
      (witSecretLaw 131071 2) (witCoinPoly 2) (piFintype fun _ : Fin 4 => polyUniformPMF 2 1)
      (fun _ he => mem_support_witCoinPoly he)
      (fun _ hsm i _ =>
        (mem_support_polyUniformPMF 2 1 _).mp ((mem_support_piFintype_iff _ _).mp hsm i))
      (Negacyclic.ofCoeffs ![2, 3]) (by decide)⟩

-- Witness 3 (Non-vacuous degenerate boundaries over inhabited types): checks `d = 0, t = 0, E = 0,
-- k = 0, n = 1` (with `q = 7`) and `t = 1, d = 2, E = 0, k = 0, n = 1` (with arbitrary large
-- smudging `polyUniformPMF 2 100` where `hq` fails), showing all four games have failure
-- probability `0` and the `E = 0` epoch games equal `ShamirNoise`.
private example :
    ∃ hq : Fact (Nat.Prime 7),
      let _ := hq
      let hkn : 0 < 1 := by decide
      let hnq : 1 < 7 := by decide
      let hcop0 : Nat.Coprime (Nat.factorial 1) 0 := by decide
      let hcop1 : Nat.Coprime (Nat.factorial 1) 1 := by decide
      let smBig : PMF (Fin 1 → Negacyclic ℤ 2) := piFintype fun _ : Fin 1 => polyUniformPMF 2 100
      let r0 : Fin 1 → Fin 0 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) :=
        fun _ j => j.elim0
      let r1 : Fin 1 → Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) :=
        fun _ _ _ => 0
      (shamirReshareBfvDecryptErrorGame hkn hnq hkn hnq hcop0 {0} 0 r0 {0}
        (witSecretLaw 7 0) (witCoinPoly 0) (PMF.pure (fun _ => 0)) 0).succProbability = 0 ∧
      (shamirReshareBgvDecryptErrorGame hkn hnq hkn hnq hcop0 {0} 0 r0 {0}
        (witSecretLaw 7 0) (witCoinPoly 0) (PMF.pure (fun _ => 0)) 0).succProbability = 0 ∧
      (shamirEpochBfvDecryptErrorGame hkn hnq hcop0 (fun _ : Fin 1 => {0})
        (witSecretLaw 7 0) (witCoinPoly 0) (fun _ => PMF.pure (fun _ => 0))
        0).succProbability = 0 ∧
      (shamirEpochBgvDecryptErrorGame hkn hnq hcop0 (fun _ : Fin 1 => {0})
        (witSecretLaw 7 0) (witCoinPoly 0) (fun _ => PMF.pure (fun _ => 0))
        0).succProbability = 0 ∧
      (shamirEpochBfvDecryptErrorGame hkn hnq hcop1 (fun _ : Fin 1 => {0})
        (witSecretLaw 7 2) (witCoinPoly 2) (fun _ => smBig) 0).succProbability = 0 ∧
      (shamirEpochBgvDecryptErrorGame hkn hnq hcop1 (fun _ : Fin 1 => {0})
        (witSecretLaw 7 2) (witCoinPoly 2) (fun _ => smBig) 0).succProbability = 0 ∧
      (shamirReshareBfvDecryptErrorGame hkn hnq hkn hnq hcop1 {0} 0 r1 {0}
        (witSecretLaw 7 2) (witCoinPoly 2) smBig 0).succProbability = 0 ∧
      (shamirReshareBgvDecryptErrorGame hkn hnq hkn hnq hcop1 {0} 0 r1 {0}
        (witSecretLaw 7 2) (witCoinPoly 2) smBig 0).succProbability = 0 ∧
      shamirEpochBfvDecryptErrorGame hkn hnq hcop1 (fun _ : Fin 1 => {0})
        (witSecretLaw 7 2) (witCoinPoly 2) (fun _ => smBig) 0 =
      shamirBfvDecryptErrorGame hkn hnq hcop1 {0} (witSecretLaw 7 2) (witCoinPoly 2) smBig 0 ∧
      shamirEpochBgvDecryptErrorGame hkn hnq hcop1 (fun _ : Fin 1 => {0})
        (witSecretLaw 7 2) (witCoinPoly 2) (fun _ => smBig) 0 =
      shamirBgvDecryptErrorGame hkn hnq hcop1 {0} (witSecretLaw 7 2) (witCoinPoly 2) smBig 0 := by
  have hq : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h1 := succProbability_shamirReshareBfvDecryptErrorGame_le
    (d := 0) (t := 0) (q := 7) (k := 0) (n := 1) (k' := 0) (n' := 1) (B_e := 0) (B_sm := 0)
    (fun h => (h rfl).elim) (by decide) (by decide) (by decide) (by decide) (by decide)
    {0} (fun h => (h rfl).elim) 0 (fun _ j => j.elim0) {0}
    (fun h => (h rfl).elim) (witSecretLaw 7 0) (witCoinPoly 0) (PMF.pure (fun _ => 0)) 0
    (fun h => (h rfl).elim) (δ_e := 0) (δ_sm := 0) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have h2 := succProbability_shamirReshareBgvDecryptErrorGame_le
    (d := 0) (t := 0) (q := 7) (k := 0) (n := 1) (k' := 0) (n' := 1) (B_e := 0) (B_sm := 0)
    (fun h => (h rfl).elim) (by decide) (by decide) (by decide) (by decide) (by decide)
    {0} (fun h => (h rfl).elim) 0 (fun _ j => j.elim0) {0}
    (fun h => (h rfl).elim) (witSecretLaw 7 0) (witCoinPoly 0) (PMF.pure (fun _ => 0)) 0
    (fun h => (h rfl).elim) (δ_e := 0) (δ_sm := 0) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have h1e := succProbability_shamirEpochBfvDecryptErrorGame_le
    (d := 0) (t := 0) (q := 7) (k := 0) (n := 1) (E := 0) (B_e := 0)
    (fun h => (h rfl).elim) (by decide) (by decide) (by decide) (fun _ => {0}) (fun _ => 0)
    (fun h => (h rfl).elim) (witSecretLaw 7 0) (witCoinPoly 0)
    (fun _ => PMF.pure (fun _ => 0)) 0 (fun h => (h rfl).elim)
    (δ_e := 0) (δ_sm := fun _ => 0) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have h2e := succProbability_shamirEpochBgvDecryptErrorGame_le
    (d := 0) (t := 0) (q := 7) (k := 0) (n := 1) (E := 0) (B_e := 0)
    (fun h => (h rfl).elim) (by decide) (by decide) (by decide) (fun _ => {0}) (fun _ => 0)
    (fun h => (h rfl).elim) (witSecretLaw 7 0) (witCoinPoly 0)
    (fun _ => PMF.pure (fun _ => 0)) 0 (fun h => (h rfl).elim)
    (δ_e := 0) (δ_sm := fun _ => 0) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have h3 := succProbability_shamirEpochBfvDecryptErrorGame_le
    (d := 2) (t := 1) (q := 7) (k := 0) (n := 1) (E := 0) (B_e := 0)
    (fun _ => by decide) (by decide) (by decide) (by decide) (fun _ => {0}) (fun _ => 0)
    (fun _ h => (h rfl).elim) (witSecretLaw 7 2) (witCoinPoly 2)
    (fun _ => piFintype fun _ : Fin 1 => polyUniformPMF 2 100) 0 (fun _ h => (h rfl).elim)
    (δ_e := 0) (δ_sm := fun _ => 0) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  have h4 := succProbability_shamirEpochBgvDecryptErrorGame_le
    (d := 2) (t := 1) (q := 7) (k := 0) (n := 1) (E := 0) (B_e := 0)
    (fun _ => by decide) (by decide) (by decide) (by decide) (fun _ => {0}) (fun _ => 0)
    (fun _ h => (h rfl).elim) (witSecretLaw 7 2) (witCoinPoly 2)
    (fun _ => piFintype fun _ : Fin 1 => polyUniformPMF 2 100) 0 (fun _ h => (h rfl).elim)
    (δ_e := 0) (δ_sm := fun _ => 0) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  have h5 := succProbability_shamirReshareBfvDecryptErrorGame_le
    (d := 2) (t := 1) (q := 7) (k := 0) (n := 1) (k' := 0) (n' := 1) (B_e := 0) (B_sm := 0)
    (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    {0} (fun _ h => (h rfl).elim) 0 (fun _ _ _ => 0) {0}
    (fun _ h => (h rfl).elim) (witSecretLaw 7 2) (witCoinPoly 2)
    (piFintype fun _ : Fin 1 => polyUniformPMF 2 100) 0 (fun _ h => (h rfl).elim)
    (δ_e := 0) (δ_sm := 0) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  have h6 := succProbability_shamirReshareBgvDecryptErrorGame_le
    (d := 2) (t := 1) (q := 7) (k := 0) (n := 1) (k' := 0) (n' := 1) (B_e := 0) (B_sm := 0)
    (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    {0} (fun _ h => (h rfl).elim) 0 (fun _ _ _ => 0) {0}
    (fun _ h => (h rfl).elim) (witSecretLaw 7 2) (witCoinPoly 2)
    (piFintype fun _ : Fin 1 => polyUniformPMF 2 100) 0 (fun _ h => (h rfl).elim)
    (δ_e := 0) (δ_sm := 0) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  simp only [true_or, or_true, ↓reduceIte, nonpos_iff_eq_zero] at h1 h2 h1e h2e h3 h4 h5 h6
  exact ⟨hq, h1, h2, h1e, h2e, h3, h4, h5, h6,
    shamirEpochBfvDecryptErrorGame_zero_eq _ _ _ _ _ _ _ _,
    shamirEpochBgvDecryptErrorGame_zero_eq _ _ _ _ _ _ _ _⟩

end Cslib.Crypto.RLWE.ThresholdFHE
