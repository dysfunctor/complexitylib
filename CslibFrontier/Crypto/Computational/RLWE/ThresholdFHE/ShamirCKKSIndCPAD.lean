/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Foundations.Data.List.Forall2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Honest-Party Statistical Simulation for Shamir Threshold CKKS

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds for 1-round `(k + 1)`-of-`n` Shamir
threshold CKKS decryption over `Negacyclic (ZMod q) d` (prime `q`, `k < n < q`), reusing the
integer `n!` denominator-clearing primitives of `CslibFrontier.Crypto.Protocols.ThresholdRSA`
and the Shamir threshold decryption core of
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir`.
Background: Shamir secret sharing [Shamir1979], integer Lagrange denominator clearing
[Shoup2000Threshold], threshold FHE decryption via noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012], CKKS approximate arithmetic
[CheonKimKimSong2017], and `IND-CPA^D` for approximate HE [LiMicciancio2021].

1. Exact integer Lagrange quotient (`lagrangeQuot`, `lagrangeInt_mul_lagrangeQuot`,
   `abs_lagrangeQuot_le`): using `lagrangeNum_dvd_factorial` from `ThresholdFHE.Shamir`, the
   integer `lagrangeQuot n S i := (n! / lagrangeNum n S i) * lagrangeDenom n S i` satisfies the
   unconditional identity `lagrangeInt n S i * lagrangeQuot n S i = (n!) ^ 2` and
   `|lagrangeQuot n S i| ≤ (n!) ^ 2`.
2. Single-honest-party Shamir flooding (`ckksShamirDecPMF`, `ckksShamirIdealDecPMF`,
   `ckksShamirDecPMF_coeff_error_le`, `closeTo_ckksShamirDec_ideal`): the combined decryption is
   paired with all corrupt participants' smudging coins `(e_sm i)_{i ∈ C ∩ S}`. For any honest
   participant `h ∈ S` with `h ∉ C`, shifting only `e_sm h` by `lagrangeQuot n S h • e` absorbs
   `(n!) ^ 2 • e` exactly, giving `CloseTo` distance `d * |lagrangeQuot n S h| * B_e /
   (2 * B_sm + 1)`.
3. Linear-evaluation Shamir threshold CKKS scheme (`ShamirCKKSParams`, `ShamirMeta`,
   `ShamirLinearOp`, `ShamirMsg`, `shamirStep`, `shamirEvalPlain`, `shamirEvalCt`,
   `ckksShamirScheme`, `ckksShamirIdealDec`, `ShamirValidPair`, `shamirValidPair_enc`,
   `shamirValidPair_eval`, `ckksShamirScheme_dec_error_le`,
   `indCPADAdvantage_ckksShamirScheme_le`, `indCPADAdvantage_ckksShamirScheme_le_factorial_sq`):
   `add`, `sub`, and integer scaling `mulInt c` with budget-tracked public metadata `(msgBd, errBd)`
   rejecting arity mismatches, error-budget overflow, and Lagrange-weighted wrap-around with `none`.
4. Qualified-coalition threshold-necessity bound (`shamirQualifiedDistinguisher`,
   `decQueryBounded_shamirQualifiedDistinguisher`, `indCPADAdvantage_ckksShamir_qualified_eq_one`):
   when `k + 1 ≤ C.card`, the exposed corrupt shares reconstruct `(n!) • s` and the `n!`-scaled
   phase of every fresh ciphertext exactly, so a `0`-decryption-query distinguisher achieves
   advantage `1` whenever some challenge slot is separated by more than twice the fresh error
   bound.

## Scope

* `indCPADAdvantage_ckksShamirScheme_le` and `indCPADAdvantage_ckksShamirScheme_le_factorial_sq`
  are concrete statistical-simulation steps `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` (matching
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKS.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledINDCPAD.lean`), not end-to-end
  computational `IND-CPA^D` theorems. As in the leveled CKKS module, `enc` exposes the public
  metadata `x.info` and the `Option` tag, so an end-to-end statement further requires restricting
  `Enc(m₀, m₁)` to equal metadata, an `IsOraclePPT` witness for `toPassiveAdversary`, and RLWE
  security of fresh ciphertexts given the corrupt shares.
* Each decryption query returns `(y, corrupt smudging coins on C ∩ S)` rather than honest partial
  decryptions. For transcript-level simulation that includes the honest partial decryptions, see
  `multiShamir_closeTo` in `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean`.
* The simulation bounds require a qualified participating set `P.S` (`k + 1 ≤ P.S.card`) with an
  honest participant `h ∈ P.S \ C` (equivalently `¬ P.S ⊆ C`). They are informative when
  `C.card ≤ k`; when `k + 1 ≤ C.card`, section 4 gives advantage `1` even with `0` decryption
  queries. The pivot-free `(n!) ^ 2` bound is informative when
  `2 * q_D * (d * (n!) ^ 2 * P.maxErrBd / (2 * P.smudgeBd + 1)) < 1`; at the witness radius
  `P.smudgeBd = 100`, the exact-pivot bound is `96 / 201 < 1` while the universal `(n!) ^ 2`
  bound requires a larger smudging radius.
* Encryption is symmetric-key under the dealer secret `s`; key generation samples
  `s ← secretLaw` and uniform degree-`≤ k` Shamir randomness, exposing the corrupt shares
  `(s_i)_{i ∈ C}` in `PK`. Decryption combines participants `S` (with `k + 1 ≤ S.card`) at scale
  `1` and outputs `centerLiftPoly` of the `(n!) ^ 2`-scaled combined phase; the paired correctness
  bound decodes it at scale `(n!) ^ 2 * Δ`.
* Corruptions are static and semi-honest; distributed key generation, active security, and adaptive
  corruptions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.lagrangeQuot`: integer quotient with
  `lagrangeInt n S i * lagrangeQuot n S i = (n!) ^ 2`.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksShamirDecPMF`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckksShamirIdealDecPMF`: real and plaintext-only flooded Shamir
  threshold CKKS decryption distributions.
* `Cslib.Crypto.RLWE.ThresholdFHE.ShamirCKKSParams`, `Cslib.Crypto.RLWE.ThresholdFHE.ShamirMeta`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirLinearOp`, `Cslib.Crypto.RLWE.ThresholdFHE.ShamirMsg`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRawStep`, `Cslib.Crypto.RLWE.ThresholdFHE.shamirStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirEvalPlain`, `Cslib.Crypto.RLWE.ThresholdFHE.shamirEvalCt`:
  parameters, public metadata, linear operations, and budget-gated evaluation.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksShamirScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckksShamirIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirValidPair`: the `INDCPAD.ApproxHEScheme`, its
  plaintext-only decryption simulator, and the tracked phase invariant.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirQualifiedDistinguisher`: `0`-decryption-query
  distinguisher witnessing threshold necessity for qualified corrupt coalitions.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.lagrangeInt_mul_lagrangeQuot`,
  `Cslib.Crypto.RLWE.ThresholdFHE.abs_lagrangeQuot_le`: exact integer quotient identities and
  bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksShamirDecPMF_coeff_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_ckksShamirDec_ideal`: support error bounds and
  single-honest-party flooding.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirValidPair_enc`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirValidPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckksShamirScheme_dec_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_ckksShamirScheme_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_ckksShamirScheme_le_factorial_sq`: invariant
  preservation, paired approximate correctness, and adaptive `IND-CPA^D` statistical-simulation
  bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_shamirQualifiedDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_ckksShamir_qualified_eq_one`: exact
  qualified-coalition decryption and advantage `1` with `0` decryption queries.

## References

Background references only.

* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Exact Integer Lagrange Quotient -/

/-- Integer Lagrange quotient `(n! / lagrangeNum n S i) * lagrangeDenom n S i`, the exact integer
cofactor of `lagrangeInt n S i` in `(n!) ^ 2`. -/
@[expose] def lagrangeQuot (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  ((Nat.factorial n : ℤ) / ThresholdRSA.lagrangeNum n S i) * ThresholdRSA.lagrangeDenom n S i

/-- Unconditional exact integer identity `lagrangeInt n S i * lagrangeQuot n S i = (n!) ^ 2`. -/
theorem lagrangeInt_mul_lagrangeQuot (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    ThresholdRSA.lagrangeInt n S i * lagrangeQuot n S i = (Nat.factorial n : ℤ) ^ 2 := by
  set F : ℤ := ((Nat.factorial n : ℕ) : ℤ)
  set D := ThresholdRSA.lagrangeDenom n S i
  set N := ThresholdRSA.lagrangeNum n S i
  have hD : F / D * D = F := Int.ediv_mul_cancel (ThresholdRSA.lagrangeDenom_dvd_delta n S i)
  have hN : F / N * N = F := Int.ediv_mul_cancel (lagrangeNum_dvd_factorial n S i)
  calc ThresholdRSA.lagrangeInt n S i * lagrangeQuot n S i = (F / D * D) * (F / N * N) := by
        rw [ThresholdRSA.lagrangeInt, lagrangeQuot]
        ring
    _ = F ^ 2 := by rw [hD, hN, sq]

/-- Upper bound `|lagrangeQuot n S i| ≤ (n!) ^ 2`. -/
theorem abs_lagrangeQuot_le (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    |lagrangeQuot n S i| ≤ ((Nat.factorial n ^ 2 : ℕ) : ℤ) := by
  have hden : |ThresholdRSA.lagrangeDenom n S i| ≤ (Nat.factorial n : ℤ) :=
    Int.le_of_dvd (Int.natCast_pos.mpr (Nat.factorial_pos n))
      (by simpa only [Int.abs_eq_natAbs, Int.natAbs_dvd] using
        ThresholdRSA.lagrangeDenom_dvd_delta n S i)
  have hquo : |(Nat.factorial n : ℤ) / ThresholdRSA.lagrangeNum n S i| ≤ (Nat.factorial n : ℤ) :=
    (Int.abs_ediv_le_abs _ _).trans (by simp)
  rw [lagrangeQuot, abs_mul, Nat.cast_pow, sq]
  exact mul_le_mul hquo hden (abs_nonneg _) (Int.natCast_nonneg _)

/-! ### 2. Single-Honest-Party Shamir Threshold CKKS Flooding -/

private theorem abs_sum_lagrangeInt_smul_supp_le {d n B : ℕ} (S : Finset (Fin n))
    (e_sm : Fin n → Negacyclic ℤ d)
    (hsm : e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B).support) (l : Fin d) :
    |(∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l| ≤
      (lagrangeAbsSum n S : ℤ) * B :=
  abs_sum_lagrangeInt_smul_coeffs_le S e_sm
    (fun i _ => (mem_support_polyUniformPMF d B (e_sm i)).mp
      ((mem_support_piFintype_iff _ _).mp hsm i)) l

private theorem centerLiftPoly_shamirCombine_eq {d q k n M B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) (ct : Ciphertext d q)
    (m e : Negacyclic ℤ d) (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ l, |m.coeffs l| ≤ (M : ℤ)) (he : ∀ l, |e.coeffs l| ≤ (B_e : ℤ))
    (hnowrap : 2 * (Nat.factorial n ^ 2 * (M + B_e) + lagrangeAbsSum n S * B_sm) < q)
    {e_sm : Fin n → Negacyclic ℤ d}
    (hsm : e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_sm).support) :
    centerLiftPoly (shamirCombine S ct fun i =>
        shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i)) =
      ((Nat.factorial n ^ 2 : ℕ) : ℤ) • (m + e) -
        ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i := by
  rw [shamirCombine_scaled_eq 1 hkn hnq r s S hS ct e_sm, hphase, one_smul,
    ← BGV.castPoly_smul_nat, ← map_sub]
  refine centerLiftPoly_castPoly_eq fun l => ?_
  have h1 := abs_sum_lagrangeInt_smul_supp_le S e_sm hsm l
  have h2 : |(((Nat.factorial n ^ 2 : ℕ) : ℤ) • (m + e)).coeffs l| ≤
      ((Nat.factorial n ^ 2 : ℕ) : ℤ) * (M + B_e) := by
    rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
      Negacyclic.coeffs_add, Pi.add_apply]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hm l) (he l)))
      (Int.natCast_nonneg _)
  have hq : (2 : ℤ) * (((Nat.factorial n ^ 2 : ℕ) : ℤ) * (M + B_e) +
      (lagrangeAbsSum n S : ℤ) * B_sm) < q := by exact_mod_cast hnowrap
  rw [Negacyclic.coeffs_sub, Pi.sub_apply]
  linarith [abs_sub ((((Nat.factorial n ^ 2 : ℕ) : ℤ) • (m + e)).coeffs l)
    ((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l)]

/-- Real flooded `(k + 1)`-of-`n` Shamir threshold CKKS decryption: draws independent uniform
smudging polynomials `e_sm : Fin n → Negacyclic ℤ d` from `polyUniformPMF d B_sm`, combines the
participants `S` via `shamirCombine` of `shamirPartial n 1`, and outputs `centerLiftPoly` of the
combined phase paired with the corrupt participants' coins `(e_sm i)_{i ∈ C ∩ S}`. -/
noncomputable def ckksShamirDecPMF {d q n : ℕ} (S C : Finset (Fin n)) (B_sm : ℕ)
    (shares : Fin n → Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    PMF (Negacyclic ℤ d × ((i : ↥(C ∩ S)) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (centerLiftPoly (shamirCombine S ct fun i => shamirPartial n 1 ct (shares i) (e_sm i)),
      fun i => e_sm i.val)

/-- Defining equation for `ckksShamirDecPMF`. -/
theorem ckksShamirDecPMF_eq {d q n : ℕ} (S C : Finset (Fin n)) (B_sm : ℕ)
    (shares : Fin n → Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    ckksShamirDecPMF S C B_sm shares ct =
      (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (centerLiftPoly (shamirCombine S ct fun i => shamirPartial n 1 ct (shares i) (e_sm i)),
          fun i => e_sm i.val) := by
  unfold ckksShamirDecPMF
  rfl

/-- Ideal plaintext-only flooded Shamir threshold CKKS decryption: outputs
`(n!) ^ 2 • m - ∑ i ∈ S, lagrangeInt n S i • e_sm i` paired with `(e_sm i)_{i ∈ C ∩ S}`, using
neither the shares nor the ciphertext. -/
noncomputable def ckksShamirIdealDecPMF {d n : ℕ} (S C : Finset (Fin n)) (B_sm : ℕ)
    (m : Negacyclic ℤ d) : PMF (Negacyclic ℤ d × ((i : ↥(C ∩ S)) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (((Nat.factorial n ^ 2 : ℕ) : ℤ) • m - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i,
      fun i => e_sm i.val)

/-- Defining equation for `ckksShamirIdealDecPMF`. -/
theorem ckksShamirIdealDecPMF_eq {d n : ℕ} (S C : Finset (Fin n)) (B_sm : ℕ)
    (m : Negacyclic ℤ d) :
    ckksShamirIdealDecPMF S C B_sm m =
      (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (((Nat.factorial n ^ 2 : ℕ) : ℤ) • m - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i,
          fun i => e_sm i.val) := by
  unfold ckksShamirIdealDecPMF
  rfl

/-- Support-level coefficientwise and decoded-slot approximate correctness of `ckksShamirDecPMF`:
under `2 * ((n!) ^ 2 * (M + B_e) + lagrangeAbsSum n S * B_sm) < q`, every supported output `y`
satisfies `|(y - (n!) ^ 2 • m).coeffs l| ≤ (n!) ^ 2 * B_e + lagrangeAbsSum n S * B_sm`, and
decoding `y` at scale `(n!) ^ 2 * Δ` is within `d * (...) / ((n!) ^ 2 * Δ)` of decoding `m` at
scale `Δ`. -/
theorem ckksShamirDecPMF_coeff_error_le {d q k n M B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S C : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (m e : Negacyclic ℤ d) (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ l, |m.coeffs l| ≤ (M : ℤ)) (he : ∀ l, |e.coeffs l| ≤ (B_e : ℤ))
    (hnowrap : 2 * (Nat.factorial n ^ 2 * (M + B_e) + lagrangeAbsSum n S * B_sm) < q)
    {y : Negacyclic ℤ d} {coins : (i : ↥(C ∩ S)) → Negacyclic ℤ d}
    (hy : (y, coins) ∈ (ckksShamirDecPMF S C B_sm (shamirShare hkn hnq r s) ct).support) :
    (∀ l, |(y - ((Nat.factorial n ^ 2 : ℕ) : ℤ) • m).coeffs l| ≤
      ((Nat.factorial n ^ 2 : ℕ) : ℤ) * B_e + (lagrangeAbsSum n S : ℤ) * B_sm) ∧
    (∀ (hd : d ≠ 0) {Δ : ℝ}, 0 < Δ → ∀ j : Fin (d / 2),
      ‖CKKS.decode hd (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ) y j - CKKS.decode hd Δ m j‖ ≤
        (d : ℝ) * (((Nat.factorial n ^ 2 : ℕ) : ℝ) * B_e + (lagrangeAbsSum n S : ℝ) * B_sm) /
          (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ)) := by
  obtain ⟨e_sm, hsm, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  cases hpair
  rw [centerLiftPoly_shamirCombine_eq hkn hnq r s S hS ct m e hphase hm he hnowrap hsm]
  set N : ℕ := Nat.factorial n ^ 2
  have hcoeff : ∀ l, |((N : ℤ) • (m + e) - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i -
      (N : ℤ) • m).coeffs l| ≤ (N : ℤ) * B_e + (lagrangeAbsSum n S : ℤ) * B_sm := by
    intro l
    have h1 := abs_sum_lagrangeInt_smul_supp_le S e_sm hsm l
    have h2 : |((N : ℤ) • e).coeffs l| ≤ (N : ℤ) * B_e := by
      rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast]
      exact mul_le_mul_of_nonneg_left (he l) (Int.natCast_nonneg _)
    have hrw : (N : ℤ) • (m + e) - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i -
        (N : ℤ) • m = (N : ℤ) • e - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i := by
      rw [smul_add]
      abel
    rw [hrw, Negacyclic.coeffs_sub, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add h2 h1)
  refine ⟨hcoeff, fun hd Δ hΔ j => ?_⟩
  have hsub (v : Negacyclic ℤ d) : CKKS.embedInt hd v j -
      (((N : ℝ) * Δ : ℝ) : ℂ) * CKKS.decode hd Δ m j = CKKS.embedInt hd (v - (N : ℤ) • m) j := by
    rw [CKKS.decode_apply, ← CKKS.embedInt_apply, map_sub, Pi.sub_apply, map_zsmul, Pi.smul_apply,
      zsmul_eq_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hΔ.ne')]
  refine CKKS.norm_decode_sub_le hd (by positivity) _ _ j ?_
  rw [hsub]
  exact CKKS.norm_embedInt_le hd _ (fun l => by exact_mod_cast hcoeff l) j

/-- Single-honest-party Shamir flooding: for any honest participant `h ∈ S` with `h ∉ C`, shifting
only the pivot coin `e_sm h` by `lagrangeQuot n S h • e` absorbs `(n!) ^ 2 • e` exactly while all
other coins, including the corrupt coins `(e_sm i)_{i ∈ C ∩ S}`, match identically, giving
`CloseTo` distance `d * |lagrangeQuot n S h| * B_e / (2 * B_sm + 1)`. -/
theorem closeTo_ckksShamirDec_ideal {d q k n M B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S C : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (h : Fin n) (hhS : h ∈ S) (hhC : h ∉ C)
    (ct : Ciphertext d q) (m e : Negacyclic ℤ d) (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ l, |m.coeffs l| ≤ (M : ℤ)) (he : ∀ l, |e.coeffs l| ≤ (B_e : ℤ))
    (hnowrap : 2 * (Nat.factorial n ^ 2 * (M + B_e) + lagrangeAbsSum n S * B_sm) < q) :
    CloseTo (ckksShamirDecPMF S C B_sm (shamirShare hkn hnq r s) ct)
      (ckksShamirIdealDecPMF S C B_sm m)
      ((((d * (lagrangeQuot n S h).natAbs * B_e : ℕ) : ℝ≥0) /
        (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  set X : Negacyclic ℤ d := lagrangeQuot n S h • e
  have hX : ∀ l, |X.coeffs l| ≤ (((lagrangeQuot n S h).natAbs * B_e : ℕ) : ℤ) := fun l => by
    rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs,
      Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (he l) (Nat.cast_nonneg _)
  let I : (Fin n → Negacyclic ℤ d) → Negacyclic ℤ d × ((i : ↥(C ∩ S)) → Negacyclic ℤ d) :=
    fun e_sm => (((Nat.factorial n ^ 2 : ℕ) : ℤ) • m -
      ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i, fun i => e_sm i.val)
  have hreal : ckksShamirDecPMF S C B_sm (shamirShare hkn hnq r s) ct =
      (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        I (Function.update e_sm h (e_sm h - X)) := by
    rw [ckksShamirDecPMF_eq]
    refine PMF.map_congr_on_support _ _ _ fun e_sm hsm => Prod.ext ?_ (funext fun i => ?_)
    · rw [centerLiftPoly_shamirCombine_eq hkn hnq r s S hS ct m e hphase hm he hnowrap hsm]
      change _ = _ - _
      rw [← Finset.add_sum_erase S _ hhS, ← Finset.add_sum_erase S _ hhS]
      have herase : ∑ x ∈ S.erase h, ThresholdRSA.lagrangeInt n S x •
          Function.update e_sm h (e_sm h - X) x =
          ∑ x ∈ S.erase h, ThresholdRSA.lagrangeInt n S x • e_sm x :=
        Finset.sum_congr rfl fun x hx => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
      rw [Function.update_self, smul_sub, smul_smul, lagrangeInt_mul_lagrangeQuot, herase,
        smul_add]
      push_cast
      abel_nf
    · have hne : i.val ≠ h := fun heq => hhC (heq ▸ (Finset.mem_inter.mp i.property).1)
      change e_sm i.val = Function.update e_sm h (e_sm h - X) i.val
      rw [Function.update_of_ne hne]
  rw [hreal, ckksShamirIdealDecPMF_eq]
  simpa only [_root_.PMF.map_comp, Function.comp_def, mul_assoc] using
    (piFintype_polyUniformPMF_update_sub_closeTo h X hX).map I

/-! ### 3. Linear-Evaluation Shamir Threshold CKKS Scheme -/

/-- Public parameters of the Shamir threshold CKKS scheme over `Negacyclic (ZMod q) d`. -/
structure ShamirCKKSParams (q k n : ℕ) where
  /-- Threshold below the number of parties. -/
  hkn : k < n
  /-- Evaluation points `1, …, n` are nonzero modulo `q`. -/
  hnq : n < q
  /-- Participating qualified decryption set. -/
  S : Finset (Fin n)
  /-- The participating set is qualified. -/
  hS : k + 1 ≤ S.card
  /-- Coefficientwise `ℓ_∞` bound on fresh encryption errors. -/
  freshErrBd : ℕ
  /-- Maximum admissible tracked error bound. -/
  maxErrBd : ℕ
  /-- Uniform box smudging radius of each participant. -/
  smudgeBd : ℕ

/-- Public `ℓ_∞` message and error budget metadata. -/
structure ShamirMeta where
  /-- Coefficientwise `ℓ_∞` bound on the integer plaintext polynomial. -/
  msgBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on the integer phase error polynomial. -/
  errBd : ℕ
  deriving DecidableEq

/-- Homomorphic linear operations supported by the Shamir threshold CKKS scheme. -/
inductive ShamirLinearOp : Type
  /-- Homomorphic addition of two ciphertexts. -/
  | add
  /-- Homomorphic subtraction of two ciphertexts. -/
  | sub
  /-- Homomorphic multiplication by a public integer `c`. -/
  | mulInt (c : ℤ)

/-- Admissibility of metadata: `freshErrBd ≤ errBd ≤ maxErrBd` and no wrap-around of the
`(n!) ^ 2`-scaled, Lagrange-weighted combined phase. -/
@[expose] def shamirAdmissible {q k n : ℕ} (P : ShamirCKKSParams q k n) (u : ShamirMeta) : Bool :=
  decide (P.freshErrBd ≤ u.errBd ∧ u.errBd ≤ P.maxErrBd ∧
    2 * (Nat.factorial n ^ 2 * (u.msgBd + u.errBd) + lagrangeAbsSum n P.S * P.smudgeBd) < q)

/-- Metadata transition before admissibility gating. -/
@[expose] def shamirRawStep {q k n : ℕ} (P : ShamirCKKSParams q k n) :
    ShamirLinearOp → List ShamirMeta → Option ShamirMeta
  | .add, [u₁, u₂] => some ⟨u₁.msgBd + u₂.msgBd, u₁.errBd + u₂.errBd⟩
  | .sub, [u₁, u₂] => some ⟨u₁.msgBd + u₂.msgBd, u₁.errBd + u₂.errBd⟩
  | .mulInt c, [u] => some ⟨c.natAbs * u.msgBd, max P.freshErrBd (c.natAbs * u.errBd)⟩
  | _, _ => none

/-- Admissibility-gated metadata transition. -/
@[expose] def shamirStep {q k n : ℕ} (P : ShamirCKKSParams q k n) (op : ShamirLinearOp)
    (us : List ShamirMeta) : Option ShamirMeta :=
  (shamirRawStep P op us).filter (shamirAdmissible P)

/-- An integer plaintext polynomial certified to match admissible metadata. -/
structure ShamirMsg {q k n : ℕ} (P : ShamirCKKSParams q k n) (d : ℕ) where
  /-- Public `ℓ_∞` message and error metadata. -/
  info : ShamirMeta
  /-- Underlying integer negacyclic plaintext polynomial. -/
  poly : Negacyclic ℤ d
  /-- Coefficientwise bound matching `info.msgBd`. -/
  bound : ∀ i : Fin d, |poly.coeffs i| ≤ (info.msgBd : ℤ)
  /-- Admissibility of `info`. -/
  admissible : shamirAdmissible P info = true

instance {q k n d : ℕ} {P : ShamirCKKSParams q k n} : DecidableEq (ShamirMsg P d) :=
  fun a b => decidable_of_iff (a.info = b.info ∧ a.poly = b.poly) <| by
    obtain ⟨ia, pa, _, _⟩ := a
    obtain ⟨ib, pb, _, _⟩ := b
    simp only [ShamirMsg.mk.injEq]

/-- Plaintext semantics of `ShamirLinearOp`, returning `none` on `none` inputs, wrong arity, or
inadmissible output metadata. -/
@[expose] def shamirEvalPlain {q k n d : ℕ} (P : ShamirCKKSParams q k n) (op : ShamirLinearOp)
    (inputs : List (Option (ShamirMsg P d))) : Option (ShamirMsg P d) :=
  let mk (op' : ShamirLinearOp) (us : List ShamirMeta) (p : Negacyclic ℤ d)
      (hp : ∀ info, shamirRawStep P op' us = some info → ∀ i, |p.coeffs i| ≤ (info.msgBd : ℤ)) :
      Option (ShamirMsg P d) :=
    match h : shamirStep P op' us with
    | some info => some ⟨info, p, hp info (Option.filter_eq_some_iff.mp h).1,
        (Option.filter_eq_some_iff.mp h).2⟩
    | none => none
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      mk .add [x₁.info, x₂.info] (x₁.poly + x₂.poly) fun info hr i => by
        cases hr
        rw [Nat.cast_add, Negacyclic.coeffs_add, Pi.add_apply]
        exact (abs_add_le _ _).trans (add_le_add (x₁.bound i) (x₂.bound i))
  | .sub, [some x₁, some x₂] =>
      mk .sub [x₁.info, x₂.info] (x₁.poly - x₂.poly) fun info hr i => by
        cases hr
        rw [Nat.cast_add, Negacyclic.coeffs_sub, Pi.sub_apply]
        exact (abs_sub _ _).trans (add_le_add (x₁.bound i) (x₂.bound i))
  | .mulInt c, [some x] =>
      mk (.mulInt c) [x.info] (c • x.poly) fun info hr i => by
        cases hr
        rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs,
          Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (x.bound i) (Nat.cast_nonneg _)
  | _, _ => none

/-- Homomorphic ciphertext evaluation applying the same `shamirStep` gate as `shamirEvalPlain`
and materializing the output ciphertext. -/
@[expose] def shamirEvalCt {q k n d : ℕ} (P : ShamirCKKSParams q k n) (op : ShamirLinearOp)
    (inputs : List (Option (ShamirMeta × Ciphertext d q))) :
    Option (ShamirMeta × Ciphertext d q) :=
  match op, inputs with
  | .add, [some c₁, some c₂] =>
      (shamirStep P .add [c₁.1, c₂.1]).map fun info =>
        (info, RLWE.materializeCiphertext (c₁.2 + c₂.2))
  | .sub, [some c₁, some c₂] =>
      (shamirStep P .sub [c₁.1, c₂.1]).map fun info =>
        (info, RLWE.materializeCiphertext (c₁.2 - c₂.2))
  | .mulInt c, [some c₁] =>
      (shamirStep P (.mulInt c) [c₁.1]).map fun info =>
        (info, RLWE.materializeCiphertext ((c : ZMod q) • c₁.2))
  | _, _ => none

/-- `(k + 1)`-of-`n` Shamir threshold CKKS `INDCPAD.ApproxHEScheme` for corrupt coalition `C`:
key generation samples `s ← secretLaw` and uniform Shamir randomness `r`, exposing the corrupt
shares `(shamirShare r s i)_{i ∈ C}` in `PK`; encryption is symmetric-key under `s` with fresh
errors from `errorIntLaw`; evaluation uses `shamirEvalPlain` and `shamirEvalCt`; and decryption runs
`ckksShamirDecPMF P.S C P.smudgeBd` (returning `none` on rejected `none` ciphertexts). -/
@[expose] noncomputable def ckksShamirScheme {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirCKKSParams q k n) (C : Finset (Fin n))
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (ShamirMsg P d)) (Option (ShamirMeta × Ciphertext d q))
      ((i : C) → Negacyclic (ZMod q) d)
      (Negacyclic (ZMod q) d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
      ShamirLinearOp (Option (Negacyclic ℤ d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))) where
  keyGen := secretLaw.bind fun s =>
    (PMF.uniformOfFintype (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq))).map
      fun r => ⟨fun i => shamirShare P.hkn P.hnq r s i, (s, r)⟩
  enc _ sk msg :=
    match msg with
    | none => PMF.pure none
    | some x => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errorIntLaw.map fun e => some (x.info, CKKS.encrypt sk.1 a x.poly e)
  evalPlain := shamirEvalPlain P
  evalCt _ := shamirEvalCt P
  dec sk ct :=
    match ct with
    | none => PMF.pure none
    | some c => (ckksShamirDecPMF P.S C P.smudgeBd (shamirShare P.hkn P.hnq sk.2 sk.1) c.2).map some

/-- Plaintext-only decryption simulator for `ckksShamirScheme`. -/
@[expose] noncomputable def ckksShamirIdealDec {d q k n : ℕ} (P : ShamirCKKSParams q k n)
    (C : Finset (Fin n)) (_pk : (i : C) → Negacyclic (ZMod q) d) (msg : Option (ShamirMsg P d)) :
    PMF (Option (Negacyclic ℤ d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))) :=
  match msg with
  | none => PMF.pure none
  | some x => (ckksShamirIdealDecPMF P.S C P.smudgeBd x.poly).map some

/-- Tracked phase invariant pairing an optional message with an optional tagged ciphertext under
the dealer secret `s`. -/
@[expose] def ShamirValidPair {d q k n : ℕ} (P : ShamirCKKSParams q k n) (s : Negacyclic (ZMod q) d)
    (msg : Option (ShamirMsg P d)) (ct : Option (ShamirMeta × Ciphertext d q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some c => c.1 = x.info ∧ ∃ e : Negacyclic ℤ d,
      c.2.phase s = castPoly (x.poly + e) ∧ ∀ l, |e.coeffs l| ≤ (x.info.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

/-- Fresh encryptions satisfy `ShamirValidPair` whenever fresh errors are `P.freshErrBd`-bounded. -/
theorem shamirValidPair_enc {d q k n : ℕ} [Fact q.Prime] (P : ShamirCKKSParams q k n)
    (C : Finset (Fin n)) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (pk : (i : C) → Negacyclic (ZMod q) d)
    (sk : Negacyclic (ZMod q) d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
    (msg : Option (ShamirMsg P d)) {ct : Option (ShamirMeta × Ciphertext d q)}
    (hct : ct ∈ ((ckksShamirScheme P C secretLaw errorIntLaw).enc pk sk msg).support) :
    ShamirValidPair P sk.1 msg ct := by
  cases msg with
  | none =>
    rw [(PMF.mem_support_pure_iff _ _).mp hct]
    trivial
  | some x =>
    dsimp only [ckksShamirScheme] at hct
    supp_cases hct with ⟨a, e, he, rfl⟩
    exact ⟨rfl, e, CKKS.phase_encrypt _ _ _ _,
      fun l => (herr e he l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩

/-- Preservation of `ShamirValidPair` across every `ShamirLinearOp`. -/
theorem shamirValidPair_eval {d q k n : ℕ} (P : ShamirCKKSParams q k n)
    (s : Negacyclic (ZMod q) d) (op : ShamirLinearOp) (ms : List (Option (ShamirMsg P d)))
    (cts : List (Option (ShamirMeta × Ciphertext d q)))
    (h : List.Forall₂ (ShamirValidPair P s) ms cts) :
    ShamirValidPair P s (shamirEvalPlain P op ms) (shamirEvalCt P op cts) := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    rename_i x c
    cases op with
    | mulInt c0 =>
      obtain ⟨hc, e, hph, he⟩ := h1
      dsimp only [shamirEvalPlain, shamirEvalCt]
      rw [hc]
      split
      next info hs =>
        cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
        simp only [hs, Option.map_some]
        refine (show _ ∧ _ from ⟨rfl, c0 • e, ?_, fun l => ?_⟩)
        · dsimp only
          rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_smul, hph]
          simp only [map_add, map_zsmul, smul_add, Int.cast_smul_eq_zsmul]
        · rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs]
          exact (mul_le_mul_of_nonneg_left (he l) (Nat.cast_nonneg _)).trans
            (by exact_mod_cast le_max_right _ _)
      next hs => simp only [hs, Option.map_none, ShamirValidPair]
    | _ => trivial
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    rename_i x₁ x₂ c₁ c₂
    obtain ⟨u₁, ct₁⟩ := c₁
    obtain ⟨u₂, ct₂⟩ := c₂
    obtain ⟨hc₁, e₁, hph₁, he₁⟩ := h1
    obtain ⟨hc₂, e₂, hph₂, he₂⟩ := h2
    dsimp only at hc₁ hc₂ hph₁ hph₂
    subst hc₁ hc₂
    cases op <;> dsimp only [shamirEvalPlain, shamirEvalCt] <;> first | trivial | split
    · next info hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simp only [hs, Option.map_some]
      refine (show _ ∧ _ from ⟨rfl, e₁ + e₂, ?_, fun l => ?_⟩)
      · rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_add, hph₁, hph₂, ← map_add,
          add_add_add_comm]
      · rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
        exact (abs_add_le _ _).trans (add_le_add (he₁ l) (he₂ l))
    · next hs => simp only [hs, Option.map_none, ShamirValidPair]
    · next info hs =>
      obtain rfl := Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simp only [hs, Option.map_some]
      refine (show _ ∧ _ from ⟨rfl, e₁ - e₂, ?_, fun l => by
        simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
          (abs_sub _ _).trans (add_le_add (he₁ l) (he₂ l))⟩)
      rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_sub, hph₁, hph₂, ← map_sub,
        add_sub_add_comm]
    · next hs => simp only [hs, Option.map_none, ShamirValidPair]
  · cases op <;> simp only [shamirEvalPlain, shamirEvalCt, ShamirValidPair]

private theorem shamir_admissible_nowrap {q k n d : ℕ} {P : ShamirCKKSParams q k n}
    (x : ShamirMsg P d) :
    2 * (Nat.factorial n ^ 2 * (x.info.msgBd + x.info.errBd) +
      lagrangeAbsSum n P.S * P.smudgeBd) < q :=
  (of_decide_eq_true x.admissible).2.2

/-- Paired approximate correctness of `ckksShamirScheme`: for any message/ciphertext pair satisfying
`ShamirValidPair` (preserved by fresh encryption via `shamirValidPair_enc` and all linear
evaluation chains via `shamirValidPair_eval`), every supported decryption output is `some (y, _)`
with `|(y - (n!) ^ 2 • x.poly).coeffs l| ≤ (n!) ^ 2 * x.info.errBd + lagrangeAbsSum n P.S *
P.smudgeBd`, and decoding `y` at scale `(n!) ^ 2 * Δ` is within `d * (...) / ((n!) ^ 2 * Δ)` of
decoding `x.poly` at scale `Δ`. -/
theorem ckksShamirScheme_dec_error_le {d q k n : ℕ} [Fact q.Prime] (P : ShamirCKKSParams q k n)
    (C : Finset (Fin n)) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (sk : Negacyclic (ZMod q) d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
    (x : ShamirMsg P d) (c : ShamirMeta × Ciphertext d q)
    (hv : ShamirValidPair P sk.1 (some x) (some c))
    {out : Option (Negacyclic ℤ d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))}
    (hout : out ∈ ((ckksShamirScheme P C secretLaw errorIntLaw).dec sk (some c)).support) :
    ∃ y coins, out = some (y, coins) ∧
      (∀ l, |(y - ((Nat.factorial n ^ 2 : ℕ) : ℤ) • x.poly).coeffs l| ≤
        ((Nat.factorial n ^ 2 : ℕ) : ℤ) * x.info.errBd + (lagrangeAbsSum n P.S : ℤ) * P.smudgeBd) ∧
      (∀ (hd : d ≠ 0) {Δ : ℝ}, 0 < Δ → ∀ j : Fin (d / 2),
        ‖CKKS.decode hd (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ) y j - CKKS.decode hd Δ x.poly j‖ ≤
          (d : ℝ) * (((Nat.factorial n ^ 2 : ℕ) : ℝ) * x.info.errBd +
            (lagrangeAbsSum n P.S : ℝ) * P.smudgeBd) / (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ)) := by
  obtain ⟨_, e, hph, he⟩ := hv
  dsimp only [ckksShamirScheme] at hout
  obtain ⟨⟨y, coins⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
  exact ⟨y, coins, rfl, ckksShamirDecPMF_coeff_error_le P.hkn P.hnq sk.2 sk.1 P.S C P.hS c.2
    x.poly e hph x.bound he (shamir_admissible_nowrap x) hy⟩

/-- Concrete adaptive `IND-CPA^D` statistical-simulation bound for `ckksShamirScheme` with a
qualified participating set `P.S` (`k + 1 ≤ P.S.card`) and any honest participant `h ∈ P.S \ C`:
for any `q_D`-decryption-query adversary `A` (with unbounded `Enc` and linear `Eval` queries), the
two-world advantage is at most `indCPADSimAdvantage` plus `2 * q_D * (d * |lagrangeQuot n P.S h| *
P.maxErrBd / (2 * P.smudgeBd + 1))`. This bound is informative when `C.card ≤ k` (section 4 gives
advantage `1` when `k + 1 ≤ C.card`). This is a statistical-simulation step, not an end-to-end
computational theorem (see `## Scope`). -/
theorem indCPADAdvantage_ckksShamirScheme_le {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirCKKSParams q k n) (C : Finset (Fin n)) (h : Fin n) (hhS : h ∈ P.S) (hhC : h ∉ C)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (A : INDCPADAdversary (Option (ShamirMsg P d)) (Option (ShamirMeta × Ciphertext d q))
      ((i : C) → Negacyclic (ZMod q) d) ShamirLinearOp
      (Option (Negacyclic ℤ d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (ckksShamirScheme P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (ckksShamirScheme P C secretLaw errorIntLaw) (ckksShamirIdealDec P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * (lagrangeQuot n P.S h).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  let Inv : ((i : C) → Negacyclic (ZMod q) d) →
      (Negacyclic (ZMod q) d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq))) →
      Bool → INDCPADState (Option (ShamirMsg P d)) (Option (ShamirMeta × Ciphertext d q)) → Prop :=
    fun _ sk b st => ∀ entry ∈ st.entries,
      ShamirValidPair P sk.1 (if b then entry.msg1 else entry.msg0) entry.ct
  refine indCPADAdvantage_le_sim_add_two_mul _ (ckksShamirIdealDec P C) Inv _ ?_ A hq
  refine ⟨fun _ _ _ _ hm => by simp at hm,
    fun b kp _ st m₀ m₁ ct hst hct entry hmem => ?_,
    fun b kp _ st op idxs es hst hmap entry hmem => ?_,
    fun b kp _ st idx entry hst hidx heq => ?_⟩
  · rcases List.mem_append.mp hmem with hmem | hmem
    · exact hst entry hmem
    · rw [List.mem_singleton.mp hmem]
      exact shamirValidPair_enc P C secretLaw errorIntLaw herr kp.pk kp.sk _ hct
  · rcases List.mem_append.mp hmem with hmem | hmem
    · exact hst entry hmem
    · rw [List.mem_singleton.mp hmem]
      have hmb : (if b then shamirEvalPlain P op (es.map INDCPADEntry.msg1)
          else shamirEvalPlain P op (es.map INDCPADEntry.msg0)) =
          shamirEvalPlain P op (es.map fun e => if b then e.msg1 else e.msg0) := by cases b <;> rfl
      change ShamirValidPair P kp.sk.1 (if b then shamirEvalPlain P op (es.map INDCPADEntry.msg1)
        else shamirEvalPlain P op (es.map INDCPADEntry.msg0)) _
      rw [hmb]
      exact shamirValidPair_eval P kp.sk.1 op _ _ (List.forall₂_map_left_iff.mpr
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e he => by
          obtain ⟨_, _, hgi⟩ := (List.mapM_eq_some_iff_forall₂.mp hmap).flip.exists_mem_of_mem he
          exact hst e (List.mem_of_getElem? hgi))))
  · have hvp := hst entry (List.mem_of_getElem? hidx)
    rw [show (if b then entry.msg1 else entry.msg0) = entry.msg0 by cases b <;> simp [heq]] at hvp
    generalize entry.msg0 = m0 at hvp ⊢
    generalize entry.ct = c0 at hvp ⊢
    cases m0 <;> cases c0 <;> try exact hvp.elim
    · exact (CloseTo.refl _).mono zero_le
    · rename_i x c
      obtain ⟨_, e, hph, he⟩ := hvp
      refine ((closeTo_ckksShamirDec_ideal P.hkn P.hnq kp.sk.2 kp.sk.1 P.S C P.hS h hhS hhC c.2
        x.poly e hph x.bound he (shamir_admissible_nowrap x)).map some).mono
        (ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right ?_ zero_le))
      exact_mod_cast Nat.mul_le_mul_left _ (of_decide_eq_true x.admissible).2.1

/-- Pivot-free corollary of `indCPADAdvantage_ckksShamirScheme_le`: whenever the qualified
participating set `P.S` contains at least one honest participant (`¬ P.S ⊆ C`), bounding
`|lagrangeQuot n P.S h| ≤ (n!) ^ 2` via `abs_lagrangeQuot_le` yields a uniform slack independent
of the chosen pivot. -/
theorem indCPADAdvantage_ckksShamirScheme_le_factorial_sq {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirCKKSParams q k n) (C : Finset (Fin n)) (hSC : ¬ P.S ⊆ C)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (A : INDCPADAdversary (Option (ShamirMsg P d)) (Option (ShamirMeta × Ciphertext d q))
      ((i : C) → Negacyclic (ZMod q) d) ShamirLinearOp
      (Option (Negacyclic ℤ d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (ckksShamirScheme P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (ckksShamirScheme P C secretLaw errorIntLaw) (ckksShamirIdealDec P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * Nat.factorial n ^ 2 * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  obtain ⟨h, hh⟩ := Finset.sdiff_nonempty.mpr hSC
  obtain ⟨hhS, hhC⟩ := Finset.mem_sdiff.mp hh
  refine (indCPADAdvantage_ckksShamirScheme_le P C h hhS hhC secretLaw errorIntLaw herr A hq).trans
    (add_le_add_right (mul_le_mul_right (div_le_div_of_nonneg_right ?_ zero_le) _) _)
  have hq_le : (lagrangeQuot n P.S h).natAbs ≤ Nat.factorial n ^ 2 := by
    have := abs_lagrangeQuot_le n P.S h
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  exact_mod_cast Nat.mul_le_mul_right P.maxErrBd (Nat.mul_le_mul_left d hq_le)

/-! ### 4. Qualified-Coalition Threshold-Necessity Bound -/

/-- `0`-decryption-query distinguisher witnessing threshold necessity for a qualified corrupt
coalition `C`: reconstructs `(n!) • s` as `∑ i : C, lagrangeInt n C i • s_i` from the exposed
shares, queries `Enc(x₀, x₁)`, computes the `n!`-scaled phase coefficient `v` at slot `j`, and
outputs whether `v` is strictly closer to `n! * x₁.poly.coeffs j` than to
`n! * x₀.poly.coeffs j`. -/
@[expose] noncomputable def shamirQualifiedDistinguisher {d q k n : ℕ} (P : ShamirCKKSParams q k n)
    (C : Finset (Fin n)) (x₀ x₁ : ShamirMsg P d) (j : Fin d) :
    INDCPADAdversary (Option (ShamirMsg P d)) (Option (ShamirMeta × Ciphertext d q))
      ((i : C) → Negacyclic (ZMod q) d) ShamirLinearOp
      (Option (Negacyclic ℤ d × ((i : ↥(C ∩ P.S)) → Negacyclic ℤ d))) :=
  fun pk => do
    let ct ← ProbOracleComp.query (INDCPADQuery.enc (some x₀) (some x₁))
    return match ct with
      | some c =>
          let v := (centerLiftPoly ((Nat.factorial n : ZMod q) • c.2.body - c.2.mask *
            ∑ i : C, (ThresholdRSA.lagrangeInt n C i.val : ZMod q) • pk i)).coeffs j
          decide (|v - (Nat.factorial n : ℤ) * x₁.poly.coeffs j| <
            |v - (Nat.factorial n : ℤ) * x₀.poly.coeffs j|)
      | none => false

/-- `shamirQualifiedDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_shamirQualifiedDistinguisher {d q k n : ℕ} (P : ShamirCKKSParams q k n)
    (C : Finset (Fin n)) (x₀ x₁ : ShamirMsg P d) (j : Fin d) :
    DecQueryBounded (shamirQualifiedDistinguisher P C x₀ x₁ j) 0 := by
  intro _
  unfold shamirQualifiedDistinguisher
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost) _ (0 + 0)
  exact OracleComp.IsCostBounded.bind
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)) fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Qualified-coalition decryption: for `k + 1 ≤ C.card`, the corrupt shares reconstruct
`n! • s = ∑ i : C, lagrangeInt n C i • s_i`, and the `n!`-scaled phase of a fresh encryption of an
admissible message `x` with error `e` bounded by `x.info.errBd` center-lifts exactly to
`n! • (x.poly + e)`. -/
private theorem centerLiftPoly_shamirQualifiedPhase_eq {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirCKKSParams q k n) (C : Finset (Fin n)) (hC : k + 1 ≤ C.card)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq))
    (s a : Negacyclic (ZMod q) d) (x : ShamirMsg P d) (e : Negacyclic ℤ d)
    (he : ∀ l, |e.coeffs l| ≤ (x.info.errBd : ℤ)) :
    centerLiftPoly ((Nat.factorial n : ZMod q) • (CKKS.encrypt s a x.poly e).body -
      (CKKS.encrypt s a x.poly e).mask * ∑ i : C,
        (ThresholdRSA.lagrangeInt n C i.val : ZMod q) • shamirShare P.hkn P.hnq r s i.val) =
      (Nat.factorial n : ℤ) • (x.poly + e) := by
  have hrec : ∑ i : C, (ThresholdRSA.lagrangeInt n C i.val : ZMod q) •
      shamirShare P.hkn P.hnq r s i.val = (Nat.factorial n : ZMod q) • s :=
    (Finset.sum_coe_sort C fun i => (ThresholdRSA.lagrangeInt n C i : ZMod q) •
      shamirShare P.hkn P.hnq r s i).trans (sum_lagrangeInt_smul_shamirShare P.hkn P.hnq r s C hC)
  have hx := of_decide_eq_true x.admissible
  have hfac : (Nat.factorial n : ℤ) ≤ ((Nat.factorial n ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  rw [hrec, mul_smul_comm, ← smul_sub, ← Ciphertext.phase, CKKS.phase_encrypt,
    ← BGV.castPoly_smul_nat]
  refine centerLiftPoly_castPoly_eq fun l => ?_
  rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
    Negacyclic.coeffs_add, Pi.add_apply]
  have h1 : |x.poly.coeffs l + e.coeffs l| ≤ (x.info.msgBd : ℤ) + x.info.errBd :=
    (abs_add_le _ _).trans (add_le_add (x.bound l) (he l))
  have h2 := mul_le_mul h1 hfac (by positivity) (by positivity)
  have hq : (2 : ℤ) * (((Nat.factorial n ^ 2 : ℕ) : ℤ) * (x.info.msgBd + x.info.errBd) +
      (lagrangeAbsSum n P.S : ℤ) * P.smudgeBd) < q := by exact_mod_cast hx.2.2
  nlinarith [Int.natCast_nonneg (lagrangeAbsSum n P.S), Int.natCast_nonneg P.smudgeBd,
    abs_nonneg (x.poly.coeffs l + e.coeffs l)]

private theorem indCPADRealGame_shamirQualifiedDistinguisher {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirCKKSParams q k n) (C : Finset (Fin n)) (hC : k + 1 ≤ C.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (x₀ x₁ : ShamirMsg P d) (j : Fin d)
    (hsep : 2 * (P.freshErrBd : ℤ) < |x₁.poly.coeffs j - x₀.poly.coeffs j|) (b : Bool) :
    indCPADRealGame (ckksShamirScheme P C secretLaw errorIntLaw) b
      (shamirQualifiedDistinguisher P C x₀ x₁ j) = PMF.pure b := by
  have hF : (0 : ℤ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hdec (ej : ℤ) (hej : |ej| ≤ (P.freshErrBd : ℤ)) (v : ℤ)
      (hv : v = (Nat.factorial n : ℤ) * ((if b then x₁ else x₀).poly.coeffs j + ej)) :
      decide (|v - (Nat.factorial n : ℤ) * x₁.poly.coeffs j| <
        |v - (Nat.factorial n : ℤ) * x₀.poly.coeffs j|) = b := by
    have key (y t : ℤ) : |(Nat.factorial n : ℤ) * (y + ej) - (Nat.factorial n : ℤ) * t| =
        (Nat.factorial n : ℤ) * |y - t + ej| := by
      rw [show (Nat.factorial n : ℤ) * (y + ej) - (Nat.factorial n : ℤ) * t =
        (Nat.factorial n : ℤ) * (y - t + ej) by ring, abs_mul, abs_of_pos hF]
    have h0 := abs_sub ej (x₀.poly.coeffs j - x₁.poly.coeffs j + ej)
    have h1 := abs_sub (x₁.poly.coeffs j - x₀.poly.coeffs j + ej) ej
    rw [show ej - (x₀.poly.coeffs j - x₁.poly.coeffs j + ej) =
      x₁.poly.coeffs j - x₀.poly.coeffs j by ring] at h0
    rw [add_sub_cancel_right] at h1
    rw [hv, key, key]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, zero_add, decide_eq_false_iff_not,
        not_lt]
      exact mul_le_mul_of_nonneg_left (by linarith) hF.le
    · simp only [↓reduceIte, sub_self, zero_add, decide_eq_true_eq]
      exact mul_lt_mul_of_pos_left (by linarith) hF
  have hsome : (if b then some x₁ else some x₀) = some (if b then x₁ else x₀) := by
    cases b <;> rfl
  unfold indCPADRealGame shamirQualifiedDistinguisher
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    indCPADOracle, ckksShamirScheme, hsome, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun e he => congrArg PMF.pure
    (hdec (e.coeffs j) (herr e he j) _ ?_)).trans (PMF.bind_const _ _)
  rw [centerLiftPoly_shamirQualifiedPhase_eq P C hC r s a _ e fun l => (herr e he l).trans
    (by exact_mod_cast (of_decide_eq_true (if b then x₁ else x₀).admissible).1)]
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_add,
    Pi.add_apply]

/-- Qualified-coalition threshold-necessity bound: if the corrupt coalition is qualified
(`k + 1 ≤ C.card`) and slot `j` of the challenge messages is separated by more than twice the fresh
error bound, then the `0`-decryption-query distinguisher `shamirQualifiedDistinguisher` achieves
`IND-CPA^D` advantage exactly `1` against `ckksShamirScheme`, for arbitrary `secretLaw` and uniform
masks. -/
theorem indCPADAdvantage_ckksShamir_qualified_eq_one {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirCKKSParams q k n) (C : Finset (Fin n)) (hC : k + 1 ≤ C.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (x₀ x₁ : ShamirMsg P d) (j : Fin d)
    (hsep : 2 * (P.freshErrBd : ℤ) < |x₁.poly.coeffs j - x₀.poly.coeffs j|) :
    indCPADAdvantage (ckksShamirScheme P C secretLaw errorIntLaw)
      (shamirQualifiedDistinguisher P C x₀ x₁ j) = 1 := by
  rw [indCPADAdvantage,
    indCPADRealGame_shamirQualifiedDistinguisher P C hC secretLaw errorIntLaw
      herr x₀ x₁ j hsep false,
    indCPADRealGame_shamirQualifiedDistinguisher P C hC secretLaw errorIntLaw
      herr x₀ x₁ j hsep true]
  simp [Game.advantage, Game.succProbability]

/-! ### 5. Concrete Non-Degenerate Witnesses -/

private instance : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

private def witP : ShamirCKKSParams 65537 1 3 where
  hkn := by decide
  hnq := by decide
  S := {0, 1}
  hS := by decide
  freshErrBd := 1
  maxErrBd := 4
  smudgeBd := 100

private def witX : ShamirMsg witP 2 where
  info := ⟨3, 1⟩
  poly := Negacyclic.ofCoeffs ![3, -2]
  bound := by decide
  admissible := by decide

private def witY : ShamirMsg witP 2 where
  info := ⟨5, 1⟩
  poly := Negacyclic.ofCoeffs ![-1, 5]
  bound := by decide
  admissible := by decide

-- Two-of-three Shamir threshold CKKS (`k = 1`, `n = 3`, prime `q = 65537`, `d = 2`,
-- `S = {0, 1}`, `C = {0}`): encrypting `witX`, `witY` under the nonzero secret `![1, -1]` with
-- nonzero masks and fresh errors, the chain `mulInt 2 (add _ _)` is admitted at the full error
-- budget `4` with plaintext `![4, 6]`, every decryption output of the evaluated ciphertext has
-- coefficient error at most `36 * 4 + 18 * 100 = 1944` against `36 • ![4, 6]` and decoded error
-- below `1` at `Δ = 1000`, while `mulInt 3 (add _ _)` (error budget `6 > 4`) is rejected.
private example (secretLaw : PMF (Negacyclic (ZMod 65537) 2))
    (errorIntLaw : PMF (Negacyclic ℤ 2)) :
    let s : Negacyclic (ZMod 65537) 2 := Negacyclic.ofCoeffs ![1, -1]
    let r : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams witP.hkn witP.hnq) := fun _ _ => 7
    let c₁ : ShamirMeta × Ciphertext 2 65537 := (witX.info,
      CKKS.encrypt s (Negacyclic.ofCoeffs ![5, 9]) witX.poly (Negacyclic.ofCoeffs ![1, -1]))
    let c₂ : ShamirMeta × Ciphertext 2 65537 := (witY.info,
      CKKS.encrypt s (Negacyclic.ofCoeffs ![2, 3]) witY.poly (Negacyclic.ofCoeffs ![0, 1]))
    shamirEvalPlain witP (.mulInt 3) [shamirEvalPlain witP .add [some witX, some witY]] = none ∧
    ∃ x c, shamirEvalPlain witP (.mulInt 2) [shamirEvalPlain witP .add [some witX, some witY]] =
        some x ∧ shamirEvalCt witP (.mulInt 2) [shamirEvalCt witP .add [some c₁, some c₂]] =
        some c ∧ x.info = ⟨16, 4⟩ ∧ x.poly = Negacyclic.ofCoeffs ![4, 6] ∧
      ∀ out ∈ ((ckksShamirScheme witP {0} secretLaw errorIntLaw).dec (s, r) (some c)).support,
        ∃ y coins, out = some (y, coins) ∧
          (∀ l, |(y - (36 : ℤ) • Negacyclic.ofCoeffs ![4, 6]).coeffs l| ≤ 1944) ∧
          ∀ j, ‖CKKS.decode two_ne_zero (36 * 1000) y j -
            CKKS.decode two_ne_zero 1000 (Negacyclic.ofCoeffs ![4, 6]) j‖ < 1 := by
  intro s r c₁ c₂
  refine ⟨by decide, ?_⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (by decide :
    (shamirEvalPlain witP (.mulInt 2) [shamirEvalPlain witP .add [some witX, some witY]]).isSome)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (by decide :
    (shamirEvalCt witP (.mulInt 2) [shamirEvalCt witP .add [some c₁, some c₂]]).isSome)
  have hxp : Option.map (fun z : ShamirMsg witP 2 => (z.info, z.poly)) (some x) =
      some (⟨16, 4⟩, Negacyclic.ofCoeffs ![4, 6]) := hx ▸ by decide
  obtain ⟨hxi, hxq⟩ := Prod.mk.inj (Option.some.inj hxp)
  have hv₁ : ShamirValidPair witP s (some witX) (some c₁) := ⟨rfl, _,
    CKKS.phase_encrypt s (Negacyclic.ofCoeffs ![5, 9]) witX.poly (Negacyclic.ofCoeffs ![1, -1]),
    by decide⟩
  have hv₂ : ShamirValidPair witP s (some witY) (some c₂) := ⟨rfl, _,
    CKKS.phase_encrypt s (Negacyclic.ofCoeffs ![2, 3]) witY.poly (Negacyclic.ofCoeffs ![0, 1]),
    by decide⟩
  clear_value c₁ c₂
  have hv := shamirValidPair_eval witP s (.mulInt 2)
    [shamirEvalPlain witP .add [some witX, some witY]] [shamirEvalCt witP .add [some c₁, some c₂]]
    (.cons (shamirValidPair_eval witP s .add [some witX, some witY] [some c₁, some c₂]
      (.cons hv₁ (.cons hv₂ .nil))) .nil)
  rw [hx, hc] at hv
  refine ⟨x, c, hx, hc, hxi, hxq, fun out hout => ?_⟩
  obtain ⟨y, coins, rfl, hcoef, hdec⟩ :=
    ckksShamirScheme_dec_error_le witP {0} secretLaw errorIntLaw (s, r) x c hv hout
  have hL : lagrangeAbsSum 3 witP.S = 18 := by decide
  have h36 : ((Nat.factorial 3 ^ 2 : ℕ) : ℝ) = 36 := by norm_num [Nat.factorial]
  rw [hxi, hxq, hL] at hcoef
  rw [hxi, hxq, hL, h36] at hdec
  refine ⟨y, coins, rfl, fun l => (hcoef l).trans (by norm_num [witP, Nat.factorial]),
    fun j => (hdec two_ne_zero (by norm_num) j).trans_lt (by norm_num [witP])⟩

-- Same parameters with corrupt coalition `C = {0}` (honest pivot `1` with
-- `|lagrangeQuot 3 {0, 1} 1| = 6`) and fresh errors from `polyUniformPMF 2 1`: every
-- `1`-decryption-query adversary has real advantage within
-- `2 * 1 * (2 * 6 * 4 / 201) = 96 / 201 < 1` of its simulated-decryption advantage.
private example (secretLaw : PMF (Negacyclic (ZMod 65537) 2))
    (A : INDCPADAdversary (Option (ShamirMsg witP 2)) (Option (ShamirMeta × Ciphertext 2 65537))
      ((i : ({0} : Finset (Fin 3))) → Negacyclic (ZMod 65537) 2) ShamirLinearOp
      (Option (Negacyclic ℤ 2 × ((i : ↥(({0} : Finset (Fin 3)) ∩ witP.S)) → Negacyclic ℤ 2))))
    (hA : DecQueryBounded A 1) :
    indCPADAdvantage (ckksShamirScheme witP {0} secretLaw (polyUniformPMF 2 1)) A ≤
      indCPADSimAdvantage (ckksShamirScheme witP {0} secretLaw (polyUniformPMF 2 1))
        (ckksShamirIdealDec witP {0}) A + 96 / 201 ∧ (96 / 201 : ℝ≥0) < 1 := by
  have hQ : (lagrangeQuot 3 witP.S 1).natAbs = 6 := by decide
  refine ⟨(indCPADAdvantage_ckksShamirScheme_le witP {0} 1 (by decide) (by decide) secretLaw _
    (fun e he => (mem_support_polyUniformPMF 2 1 e).mp he) A hA).trans_eq ?_, by norm_num⟩
  rw [hQ]
  norm_num [witP]

-- Qualified corrupt coalition `C = {0, 1}` (`k + 1 = 2 ≤ C.card`) with fresh errors from
-- `polyUniformPMF 2 1`: the `0`-decryption-query distinguisher on `Enc(witX, witY)` at slot `0`
-- (separation `|-1 - 3| = 4 > 2 * 1`) achieves advantage exactly `1` for every `secretLaw`.
private example (secretLaw : PMF (Negacyclic (ZMod 65537) 2)) :
    DecQueryBounded (shamirQualifiedDistinguisher witP {0, 1} witX witY 0) 0 ∧
      indCPADAdvantage (ckksShamirScheme witP {0, 1} secretLaw (polyUniformPMF 2 1))
        (shamirQualifiedDistinguisher witP {0, 1} witX witY 0) = 1 :=
  ⟨decQueryBounded_shamirQualifiedDistinguisher _ _ _ _ _,
    indCPADAdvantage_ckksShamir_qualified_eq_one witP {0, 1} (by decide) secretLaw _
      (fun e he => (mem_support_polyUniformPMF 2 1 e).mp he) witX witY 0 (by decide)⟩

end Cslib.Crypto.RLWE.ThresholdFHE
