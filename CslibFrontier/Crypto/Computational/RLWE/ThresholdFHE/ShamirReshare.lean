/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive
public import CslibFrontier.Init

import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Proactive Mobile-Adversary Threshold FHE and Dynamic-Committee Shamir Re-Sharing

Extends `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean` with two multi-phase
threshold FHE protocols built directly over
`CslibFrontier/Crypto/Protocols/SecretSharing/Shamir/Proactive.lean` and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean`:

1. **Proactive multi-epoch mobile-adversary threshold FHE (`shamirFHERefresh`,
   `shamirFHEEpochShares`, `multiEpochShamirReal`, `multiEpochShamirSim`,
   `multiEpochShamir_closeTo`)**: lifts `Shamir.refreshShare` and `Shamir.epochShares`
   coefficientwise across `Fin d` to `Negacyclic (ZMod q) d`. Across `E + 1` epochs (`E` zero-share
   refreshes), a mobile adversary corrupts a potentially different unauthorized coalition
   `C e ⊆ L e` (`(L e).card = k`) in each epoch `e` (even when
   `⋃ e, (C e : Set (Fin n)) = Set.univ`) and observes `Q e` threshold BFV/BGV partial decryptions
   per epoch. By
   `Shamir.uniformOfFintype_map_epochRandomness` and `CloseTo.piFin_sum`, the joint cross-epoch
   transcript is simulated within `∑ e : Fin (E + 1), ε e` of independent per-epoch
   `multiShamirSim` draws.
2. **Dynamic-committee `(k, n) → (k', n')` Shamir threshold FHE re-sharing (`shamirReshare`,
   `shamirReshare_eq_shamirShare`, `shamirBfvDecrypt_reshare_correct`,
   `shamirBgvDecrypt_reshare_correct`, `shamirReshare_dist_eq`, `crossCommitteeShamirReal`,
   `crossCommitteeShamirSim`, `crossCommitteeShamir_closeTo`)**: any qualified old coalition `S`
   (`k + 1 ≤ S.card`) re-shares its `(n!)⁻¹`-normalized Lagrange-weighted shares at a new degree
   `k'` to a new committee of size `n'`. Exact algebraic consistency preserves the secret `s` and
   decrypts existing BFV/BGV ciphertexts under any new qualified coalition `S'` (`k' + 1 ≤ S'.card`)
   even when both `k ≠ k'` and `n ≠ n'`. Whenever at least one honest old dealer `h ∈ S` samples
   uniform randomness `r_new h` (while all other `i ∈ S \ {h}` contribute arbitrary deterministic
   randomness `r_adv i`), `Finset.add_sum_erase` and `relabel_uniform` show the new committee's
   sharing is freshly uniform and independent of the old committee's randomness, yielding a joint
   `ε_old + ε_new` `CloseTo` simulation bound across both committees.

## Scope

* Directly reuses `Shamir.refreshShare`, `Shamir.epochRandomness`, `Shamir.epochShares`,
  `Shamir.uniformOfFintype_map_epochRandomness`, `shamirShare`, `sum_lagrangeInt_smul_shamirShare`,
  `shamirBfvDecrypt_correct`, `shamirBgvDecrypt_correct`, and `multiShamir_closeTo` (with
  `shamirReshare_dist_eq` using `Finset.add_sum_erase` and `relabel_uniform`).
* Corruption schedules (`C`, `L`, `S`) and adversarial dealer randomness (`r_adv`) are fixed
  non-adaptively in advance; update-phase sub-share traffic, VSS/complaints, malicious dealers, and
  PPT simulator witnesses are out of scope.
* At `Q e = 0` or `S e \ C e = ∅`, the corresponding epoch contributes `0` to the simulation error;
  at `E = 0`, `multiEpochShamir` collapses to a single epoch.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirFHERefresh`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirFHEEpochShares`: coefficientwise zero-share refresh and
  cumulative `E + 1`-epoch share trajectory over `Negacyclic (ZMod q) d`.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiEpochShamirReal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiEpochShamirSim`: real and simulated cross-epoch
  mobile-adversary threshold FHE transcripts.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshare`: dynamic-committee `(k, n) → (k', n')` Shamir
  re-sharing over `Negacyclic (ZMod q) d`.
* `Cslib.Crypto.RLWE.ThresholdFHE.crossCommitteeShamirReal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.crossCommitteeShamirSim`: joint old-committee and new-committee
  threshold FHE transcripts.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirFHERefresh_shamirShare`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirFHEEpochShares_succ`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiEpochShamir_closeTo`: proactive refresh invariance,
  epoch-to-epoch refresh step, and mobile-adversary `CloseTo` simulation bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshare_eq_shamirShare`,
  `Cslib.Crypto.RLWE.ThresholdFHE.sum_lagrangeInt_smul_shamirReshare`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvDecrypt_reshare_correct`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvDecrypt_reshare_correct`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirReshare_dist_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.crossCommitteeShamir_closeTo`: dynamic-committee algebraic
  continuity, BFV/BGV decryption invariance, uniform privacy from one honest dealer, and joint
  cross-committee `CloseTo` simulation bound.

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
* [Amir Herzberg, Stanislaw Jarecki, Hugo Krawczyk, and Moti Yung, *Proactive Secret Sharing Or:
  How to Cope With Perpetual Leakage*, Advances in Cryptology -- CRYPTO '95, Lecture Notes in
  Computer Science, Springer, 1995][HerzbergJareckiKrawczykYung1995].
* [Adi Shamir, *How to Share a Secret*, Communications of the ACM, vol. 22, no. 11, pp. 612--613,
  1979][Shamir1979].
* [Victor Shoup, *Practical Threshold Signatures*, Advances in Cryptology -- EUROCRYPT 2000,
  Lecture Notes in Computer Science, vol. 1807, pp. 207--220, Springer, 2000][Shoup2000Threshold].
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### 1. Proactive Multi-Epoch Mobile-Adversary Threshold FHE -/

/-- Coefficientwise zero-share refresh of `(k + 1)`-of-`n` Shamir shares over
`Negacyclic (ZMod q) d`, lifting `Shamir.refreshShare` across `Fin d`. -/
@[expose] noncomputable def shamirFHERefresh {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q)
    (r_ref : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (shares : Fin n → Negacyclic (ZMod q) d) : Fin n → Negacyclic (ZMod q) d :=
  fun i => Negacyclic.ofCoeffs fun j =>
    Shamir.refreshShare (Shamir.zmodShamirParams hkn hnq)
      (fun l => (shares l).coeffs j) (r_ref j) i

/-- Refreshing a `shamirShare` vector adds the refresh randomness coefficientwise without changing
the secret `s`. -/
theorem shamirFHERefresh_shamirShare {d q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (r r_ref : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) :
    shamirFHERefresh hkn hnq r_ref (shamirShare hkn hnq r s) =
      shamirShare hkn hnq (fun j => r j + r_ref j) s := by
  funext i
  ext j
  simpa only [shamirFHERefresh, shamirShare, Negacyclic.coeffs_ofCoeffs] using
    congrFun (Shamir.refreshShare_share (Shamir.zmodShamirParams hkn hnq) (r j) (r_ref j)
      (s.coeffs j)) i

/-- Cumulative Shamir share vector at epoch `e : Fin (E + 1)` after `E` zero-share refreshes `δ`,
lifting `Shamir.epochShares` coefficientwise across `Fin d`. -/
@[expose] noncomputable def shamirFHEEpochShares {d q k n E : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q)
    (r₀ : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (δ : Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (e : Fin (E + 1)) : Fin n → Negacyclic (ZMod q) d :=
  fun i => Negacyclic.ofCoeffs fun j =>
    Shamir.epochShares (Shamir.zmodShamirParams hkn hnq) (s.coeffs j) (r₀ j) (fun t => δ t j) e i

/-- Advancing from epoch `t.castSucc` to epoch `t.succ` refreshes the shares with `δ t`. -/
theorem shamirFHEEpochShares_succ {d q k n E : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q)
    (r₀ : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (δ : Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (t : Fin E) :
    shamirFHEEpochShares hkn hnq r₀ δ s t.succ =
      shamirFHERefresh hkn hnq (δ t) (shamirFHEEpochShares hkn hnq r₀ δ s t.castSucc) := by
  funext i
  ext j
  simpa only [shamirFHEEpochShares, shamirFHERefresh, Negacyclic.coeffs_ofCoeffs] using
    congrFun (Shamir.epochShares_succ (Shamir.zmodShamirParams hkn hnq) (s.coeffs j)
      (r₀ j) (fun u => δ u j) t) i

/-- Threshold BFV decryption remains exact at every epoch `e : Fin (E + 1)`. -/
theorem shamirBfvDecrypt_epoch_correct {d t q k n E B_e B_sm : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r₀ : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (δ : Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (e : Fin (E + 1)) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (err : Negacyclic ℤ d)
    (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + err))
    (he : ∀ j : Fin d, |err.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    shamirBfvDecrypt t hcop S ct
        (fun i => shamirPartial n 1 ct (shamirFHEEpochShares hkn hnq r₀ δ s e i) (e_sm i)) = m :=
  shamirBfvDecrypt_correct hkn hnq hcop _ s S hS ct m err e_sm hphase he hsm hq

/-- Threshold BGV decryption remains exact at every epoch `e : Fin (E + 1)`. -/
theorem shamirBgvDecrypt_epoch_correct {d t q k n E B_v B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r₀ : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (δ : Fin E → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (e : Fin (E + 1)) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : Fin n → Negacyclic ℤ d) (hphase : ct.phase s = castPoly v)
    (hmod : castPoly (q := t) v = m) (hv : ∀ j : Fin d, |v.coeffs j| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (Nat.factorial n ^ 2 * B_v + S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    shamirBgvDecrypt t hcop S ct
        (fun i => shamirPartial n (t : ℤ) ct (shamirFHEEpochShares hkn hnq r₀ δ s e i) (e_sm i)) =
      m :=
  shamirBgvDecrypt_correct hkn hnq hcop _ s S hS ct v m e_sm hphase hmod hv hsm hq

private theorem uniformOfFintype_map_fheEpochRandomness {d q k n E : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) :
    let R := Shamir.Randomness (Shamir.zmodShamirParams hkn hnq)
    (PMF.uniformOfFintype ((Fin d → R) × (Fin E → Fin d → R))).map
        (fun p (e : Fin (E + 1)) (j : Fin d) =>
          Shamir.epochRandomness (Shamir.zmodShamirParams hkn hnq) (p.1 j) (fun t => p.2 t j) e) =
      PMF.uniformOfFintype (Fin (E + 1) → Fin d → R) := by
  dsimp only
  let params := Shamir.zmodShamirParams hkn hnq
  let R := Shamir.Randomness params
  let eqvSwap : ((Fin d → R) × (Fin E → Fin d → R)) ≃ (Fin d → R × (Fin E → R)) :=
    { toFun := fun p j => (p.1 j, fun t => p.2 t j)
      invFun := fun f => (fun j => (f j).1, fun t j => (f j).2 t)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eqvOut : (Fin d → Fin (E + 1) → R) ≃ (Fin (E + 1) → Fin d → R) :=
    { toFun := fun f e j => f j e
      invFun := fun g j e => g e j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : (PMF.uniformOfFintype ((Fin d → R) × (Fin E → Fin d → R))).map
        (fun p e j => Shamir.epochRandomness params (p.1 j) (fun t => p.2 t j) e) =
      ((PMF.uniformOfFintype (Fin d → R × (Fin E → R))).map
        (fun f j => Shamir.epochRandomness params (f j).1 (f j).2)).map eqvOut := by
    rw [← PMF.uniformOfFintype_map_equiv eqvSwap, PMF.map_comp, PMF.map_comp]
    rfl
  rw [h1, ← PMF.pi_uniformOfFintype,
    ← PMF.pi_map (f := fun (_ : Fin d) (p : R × (Fin E → R)) =>
      Shamir.epochRandomness params p.1 p.2)]
  have hcoord : (fun _ : Fin d => (PMF.uniformOfFintype (R × (Fin E → R))).map
        (fun p => Shamir.epochRandomness params p.1 p.2)) =
      fun _ : Fin d => PMF.uniformOfFintype (Fin (E + 1) → R) :=
    funext fun _ => Shamir.uniformOfFintype_map_epochRandomness params E
  rw [hcoord, PMF.pi_uniformOfFintype, PMF.uniformOfFintype_map_equiv eqvOut]

/-- Real cross-epoch mobile-adversary threshold FHE transcript over `E + 1` epochs (`E` zero-share
refreshes): epoch `0` shares `s` with uniform `r₀`, each transition samples uniform refresh
randomness `δ t`, and in epoch `e` the adversary sees corrupt shares on `C e` and `Q e` honest
partial decryptions on `S e \ C e`. -/
@[expose] noncomputable def multiEpochShamirReal {d q k n E : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (scale : ℤ) (B_sm : Fin (E + 1) → ℕ)
    (Q : Fin (E + 1) → ℕ) (s : Negacyclic (ZMod q) d)
    (cts : ∀ e : Fin (E + 1), Fin (Q e) → Ciphertext d q)
    (S C : Fin (E + 1) → Finset (Fin n)) :
    PMF (∀ e : Fin (E + 1),
      (C e → Negacyclic (ZMod q) d) × (Fin (Q e) → ↥(S e \ C e) → Negacyclic (ZMod q) d)) :=
  let R := Shamir.Randomness (Shamir.zmodShamirParams hkn hnq)
  (PMF.uniformOfFintype ((Fin d → R) × (Fin E → Fin d → R))).bind fun p =>
    PMF.piFin fun e =>
      let shares := shamirFHEEpochShares hkn hnq p.1 p.2 s e
      (piFintype fun _ : Fin (Q e) => piFintype fun _ : ↥(S e \ C e) =>
        polyUniformPMF d (B_sm e)).map fun e_sm =>
        (fun i : C e => shares i.val,
          fun cIdx i => shamirPartial n scale (cts e cIdx) (shares i.val) (e_sm cIdx i))

/-- Simulated cross-epoch mobile-adversary threshold FHE transcript: `E + 1` independent draws of
`multiShamirSim`, one per epoch `e` (completely independent of the secret `s`). -/
@[expose] noncomputable def multiEpochShamirSim {d q k n E : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (scale : ℤ) (B_sm : Fin (E + 1) → ℕ)
    (Q : Fin (E + 1) → ℕ)
    (cts : ∀ e : Fin (E + 1), Fin (Q e) → Ciphertext d q)
    (targets : ∀ e : Fin (E + 1), Fin (Q e) → Negacyclic (ZMod q) d)
    (S C L : Fin (E + 1) → Finset (Fin n)) (hCL : ∀ e, C e ⊆ L e) :
    PMF (∀ e : Fin (E + 1),
      (C e → Negacyclic (ZMod q) d) × (Fin (Q e) → ↥(S e \ C e) → Negacyclic (ZMod q) d)) :=
  PMF.piFin fun e =>
    multiShamirSim hkn hnq scale (B_sm e) (cts e) (targets e) (S e) (C e) (L e) (hCL e)

-- Kept local to generalize `Cslib.Probability.PMF.piFin_bind` (constant codomain `β` in
-- `Probability/IID.lean`, 130 direct importers) to dependent per-epoch codomains
-- `β : Fin E → Type*`.
private theorem piFin_uniform_bind_eq {α : Type*} [Fintype α] [Nonempty α] :
    ∀ {E : ℕ} {β : Fin E → Type*} (k : ∀ e : Fin E, α → PMF (β e)),
      (PMF.uniformOfFintype (Fin E → α)).bind (fun ρ => PMF.piFin fun e => k e (ρ e)) =
        PMF.piFin fun e => (PMF.uniformOfFintype α).bind (k e)
  | 0, _, _ => by simp [PMF.piFin]
  | _ + 1, _, k => by
    rw [← PMF.iid_uniformOfFintype, ← PMF.piFin_const]
    simp only [PMF.piFin, PMF.bind_bind, PMF.bind_map, Function.comp_def, Fin.cons_zero,
      Fin.cons_succ]
    refine congrArg (PMF.bind _) (funext fun a₀ => ?_)
    rw [PMF.bind_comm]
    simp only [← PMF.map_bind, PMF.piFin_const, PMF.iid_uniformOfFintype,
      piFin_uniform_bind_eq (fun j => k j.succ)]

/-- Mobile-adversary multi-epoch threshold FHE simulation bound: across `E + 1` epochs (`E`
proactive zero-share refreshes), even when `⋃ e, (C e : Set (Fin n)) = Set.univ`, the real
cross-epoch transcript is statistically close to independent per-epoch `multiShamirSim` draws
within the sum of the per-epoch smudging bounds. -/
theorem multiEpochShamir_closeTo {d q k n E : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (scale : ℤ) (B_sm : Fin (E + 1) → ℕ)
    (Q : Fin (E + 1) → ℕ) (s : Negacyclic (ZMod q) d)
    (cts : ∀ e : Fin (E + 1), Fin (Q e) → Ciphertext d q)
    (targets : ∀ e : Fin (E + 1), Fin (Q e) → Negacyclic (ZMod q) d)
    (errs : ∀ e : Fin (E + 1), Fin (Q e) → Negacyclic ℤ d)
    (B_e : ∀ e : Fin (E + 1), Fin (Q e) → ℕ)
    (S C L : Fin (E + 1) → Finset (Fin n)) (hCL : ∀ e, C e ⊆ L e) (hL : ∀ e, (L e).card = k)
    (hphase : ∀ e cIdx, (cts e cIdx).phase s = targets e cIdx + castPoly (scale • errs e cIdx))
    (herr : ∀ e cIdx j, |(errs e cIdx).coeffs j| ≤ (B_e e cIdx : ℤ)) :
    CloseTo (multiEpochShamirReal hkn hnq scale B_sm Q s cts S C)
      (multiEpochShamirSim hkn hnq scale B_sm Q cts targets S C L hCL)
      (∑ e : Fin (E + 1), ∑ cIdx : Fin (Q e),
        ((((S e \ C e).card * d * Nat.factorial n ^ 2 * B_e e cIdx : ℕ) : ℝ≥0) /
          (2 * B_sm e + 1) : ℝ≥0)) := by
  let R := Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq)
  let k_e (e : Fin (E + 1)) (r : R) :=
    let shares := shamirShare hkn hnq r s
    (piFintype fun _ : Fin (Q e) => piFintype fun _ : ↥(S e \ C e) =>
      polyUniformPMF d (B_sm e)).map fun e_sm =>
      (fun i : C e => shares i.val,
        fun cIdx i => shamirPartial n scale (cts e cIdx) (shares i.val) (e_sm cIdx i))
  have hreal : multiEpochShamirReal hkn hnq scale B_sm Q s cts S C =
      PMF.piFin fun e => multiShamirReal hkn hnq scale (B_sm e) s (cts e) (S e) (C e) := by
    have hmap := uniformOfFintype_map_fheEpochRandomness (d := d) (E := E) hkn hnq
    calc multiEpochShamirReal hkn hnq scale B_sm Q s cts S C
        = ((PMF.uniformOfFintype (R × (Fin E → R))).map (fun p e j =>
            Shamir.epochRandomness (Shamir.zmodShamirParams hkn hnq) (p.1 j)
              (fun t => p.2 t j) e)).bind (fun ρ => PMF.piFin fun e => k_e e (ρ e)) := by
            rw [multiEpochShamirReal, PMF.bind_map]
            rfl
      _ = (PMF.uniformOfFintype (Fin (E + 1) → R)).bind
            (fun ρ => PMF.piFin fun e => k_e e (ρ e)) := by
            congr 1
      _ = PMF.piFin fun e => (PMF.uniformOfFintype R).bind (k_e e) :=
            piFin_uniform_bind_eq k_e
      _ = PMF.piFin fun e => multiShamirReal hkn hnq scale (B_sm e) s (cts e) (S e) (C e) := rfl
  rw [hreal, multiEpochShamirSim]
  refine (CloseTo.piFin_sum fun e =>
    multiShamir_closeTo hkn hnq scale (B_sm e) s (cts e) (targets e) (errs e) (B_e e)
      (S e) (C e) (L e) (hCL e) (hL e) (hphase e) (herr e)).mono ?_
  push_cast
  exact le_rfl

/-! ### 2. Dynamic-Committee `(k, n) → (k', n')` Shamir Threshold FHE Re-Sharing -/

/-- Dynamic-committee `(k, n) → (k', n')` Shamir re-sharing over `Negacyclic (ZMod q) d`: each old
party `i ∈ S` Shamir-shares its `(n!)⁻¹`-normalized Lagrange-weighted share at new degree `k'` to
`Fin n'` using randomness `r_new i`, and each new party `j : Fin n'` sums all received
sub-shares. -/
@[expose] noncomputable def shamirReshare {d q n k' n' : ℕ} [Fact q.Prime]
    (hkn' : k' < n') (hnq' : n' < q) (S : Finset (Fin n))
    (r_new : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (shares : Fin n → Negacyclic (ZMod q) d) : Fin n' → Negacyclic (ZMod q) d :=
  fun j => ∑ i ∈ S,
    shamirShare hkn' hnq' (r_new i)
      (((Nat.factorial n : ZMod q)⁻¹ * (ThresholdRSA.lagrangeInt n S i : ZMod q)) • shares i) j

/-- Exact cross-committee algebraic continuity: re-sharing a `(k, n)` Shamir sharing of `s`
from any qualified old coalition `S` (`k + 1 ≤ S.card`) produces a `(k', n')` Shamir sharing of
the exact same secret `s` under summed randomness `fun coord => ∑ i ∈ S, r_new i coord`. -/
theorem shamirReshare_eq_shamirShare {d q k n k' n' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (r_new : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (s : Negacyclic (ZMod q) d) :
    shamirReshare hkn' hnq' S r_new (shamirShare hkn hnq r s) =
      shamirShare hkn' hnq' (fun coord => ∑ i ∈ S, r_new i coord) s := by
  funext j
  ext coord
  have hfac : (Nat.factorial n : ZMod q) ≠ 0 := fun h0 =>
    absurd ((Fact.out : Nat.Prime q).dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp h0))
      (not_le_of_gt hnq)
  have hsec : ∑ i ∈ S,
        ((Nat.factorial n : ZMod q)⁻¹ * (ThresholdRSA.lagrangeInt n S i : ZMod q)) *
          (shamirShare hkn hnq r s i).coeffs coord = s.coeffs coord := by
    have hrec := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs coord)
      (sum_lagrangeInt_smul_shamirShare hkn hnq r s S hS)
    simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul] at hrec
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hrec, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have hsum := Shamir.share_sum S (Shamir.zmodShamirParams hkn' hnq') (fun i => r_new i coord)
    (fun i => ((Nat.factorial n : ZMod q)⁻¹ * (ThresholdRSA.lagrangeInt n S i : ZMod q)) *
      (shamirShare hkn hnq r s i).coeffs coord) j
  simp only [shamirReshare, shamirShare, Negacyclic.coeffs_sum, Finset.sum_apply,
    Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul] at hsec hsum ⊢
  rw [hsum.symm, hsec]

/-- Integer-Lagrange reconstruction on any qualified subset `S'` (`k' + 1 ≤ S'.card`) of the new
`(k', n')` committee recovers `(n'!) • s`. -/
theorem sum_lagrangeInt_smul_shamirReshare {d q k n k' n' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (r_new : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (s : Negacyclic (ZMod q) d) (S' : Finset (Fin n')) (hS' : k' + 1 ≤ S'.card) :
    ∑ j ∈ S', (ThresholdRSA.lagrangeInt n' S' j : ZMod q) •
        shamirReshare hkn' hnq' S r_new (shamirShare hkn hnq r s) j =
      (Nat.factorial n' : ZMod q) • s := by
  rw [shamirReshare_eq_shamirShare hkn hnq hkn' hnq' S hS r r_new s]
  exact sum_lagrangeInt_smul_shamirShare hkn' hnq' _ s S' hS'

/-- Threshold BFV ciphertext continuity across dynamic committee change `(k, n) → (k', n')`. -/
theorem shamirBfvDecrypt_reshare_correct {d t q k n k' n' B_e B_sm : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (r_new : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (s : Negacyclic (ZMod q) d) (S' : Finset (Fin n')) (hS' : k' + 1 ≤ S'.card)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (err : Negacyclic ℤ d)
    (e_sm : Fin n' → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + err))
    (he : ∀ j : Fin d, |err.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S', ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (Nat.factorial n' ^ 2 * B_e + S'.card * Nat.factorial n' ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n' ^ 2 * (t - 1))) < q) :
    shamirBfvDecrypt t hcop' S' ct
        (fun j => shamirPartial n' 1 ct
          (shamirReshare hkn' hnq' S r_new (shamirShare hkn hnq r s) j) (e_sm j)) = m := by
  rw [shamirReshare_eq_shamirShare hkn hnq hkn' hnq' S hS r r_new s]
  exact shamirBfvDecrypt_correct hkn' hnq' hcop' _ s S' hS' ct m err e_sm hphase he hsm hq

/-- Threshold BGV ciphertext continuity across dynamic committee change `(k, n) → (k', n')`. -/
theorem shamirBgvDecrypt_reshare_correct {d t q k n k' n' B_v B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (hcop' : Nat.Coprime (Nat.factorial n') t)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (r_new : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (s : Negacyclic (ZMod q) d) (S' : Finset (Fin n')) (hS' : k' + 1 ≤ S'.card)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : Fin n' → Negacyclic ℤ d) (hphase : ct.phase s = castPoly v)
    (hmod : castPoly (q := t) v = m) (hv : ∀ j : Fin d, |v.coeffs j| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S', ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (Nat.factorial n' ^ 2 * B_v + S'.card * Nat.factorial n' ^ 2 * t * B_sm) < q) :
    shamirBgvDecrypt t hcop' S' ct
        (fun j => shamirPartial n' (t : ℤ) ct
          (shamirReshare hkn' hnq' S r_new (shamirShare hkn hnq r s) j) (e_sm j)) = m := by
  rw [shamirReshare_eq_shamirShare hkn hnq hkn' hnq' S hS r r_new s]
  exact shamirBgvDecrypt_correct hkn' hnq' hcop' _ s S' hS' ct v m e_sm hphase hmod hv hsm hq

/-- Single-honest-dealer re-sharing uniformity: whenever one honest old dealer `h ∈ S` samples
uniform randomness `r_new h` while all other `i ∈ S \ {h}` contribute arbitrary deterministic
randomness `r_adv i`, the new committee's sharing has the exact fresh uniform `shamirShare`
distribution independent of the old committee's randomness `r`. -/
theorem shamirReshare_dist_eq {d q k n k' n' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) (h : Fin n) (hh : h ∈ S)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (s : Negacyclic (ZMod q) d) :
    let R' := Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq')
    (PMF.uniformOfFintype R').map
        (fun r_h => shamirReshare hkn' hnq' S (Function.update r_adv h r_h)
          (shamirShare hkn hnq r s)) =
      (PMF.uniformOfFintype R').map (fun r' => shamirShare hkn' hnq' r' s) := by
  dsimp only
  simp_rw [shamirReshare_eq_shamirShare hkn hnq hkn' hnq' S hS r _ s]
  have hsum_upd (r_h : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq')) :
      (fun coord => ∑ i ∈ S, Function.update r_adv h r_h i coord) =
        r_h + ∑ i ∈ S.erase h, r_adv i := by
    funext coord
    rw [← Finset.add_sum_erase S _ hh, Function.update_self]
    congr 1
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi =>
      congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hi) r_h r_adv) coord
  simp_rw [hsum_upd]
  let R' := Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq')
  have hcomp : (PMF.uniformOfFintype R').map
        (fun r_h => shamirShare hkn' hnq' (r_h + ∑ i ∈ S.erase h, r_adv i) s) =
      ((PMF.uniformOfFintype R').map (· + ∑ i ∈ S.erase h, r_adv i)).map
        (fun r' => shamirShare hkn' hnq' r' s) := by
    rw [PMF.map_comp]
    rfl
  rw [hcomp]
  congr 1
  relabel_uniform (· + ∑ i ∈ S.erase h, r_adv i)

/-- Real joint transcript across a dynamic committee change `(k, n) → (k', n')`: the old committee
uses uniform randomness `r`, one honest old dealer `h ∈ S_dealer` samples uniform re-sharing
randomness `r_h` (while all others contribute fixed `r_adv`), and the adversary sees both the old
corrupt view on `(C, S_old \ C)` and the new corrupt view on `(C', S_new \ C')`. These views omit
individual re-sharing messages (the sub-shares sent to corrupt members of the new committee). -/
@[expose] noncomputable def crossCommitteeShamirReal {d q k n k' n' Q Q' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (scale : ℤ) (B_sm B_sm' : ℕ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (cts' : Fin Q' → Ciphertext d q)
    (S_dealer S_old C : Finset (Fin n)) (h : Fin n)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (S_new C' : Finset (Fin n')) :
    PMF (((C → Negacyclic (ZMod q) d) × (Fin Q → ↥(S_old \ C) → Negacyclic (ZMod q) d)) ×
      ((C' → Negacyclic (ZMod q) d) × (Fin Q' → ↥(S_new \ C') → Negacyclic (ZMod q) d))) :=
  let R := Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq)
  let R' := Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq')
  (PMF.uniformOfFintype R).bind fun r =>
    let sh_old := shamirShare hkn hnq r s
    ((piFintype fun _ : Fin Q => piFintype fun _ : ↥(S_old \ C) =>
      polyUniformPMF d B_sm).map fun e_sm =>
        (fun i : C => sh_old i.val,
          fun cIdx i => shamirPartial n scale (cts cIdx) (sh_old i.val) (e_sm cIdx i))).bind
      fun v_old =>
        (PMF.uniformOfFintype R').bind fun r_h =>
          let sh_new := shamirReshare hkn' hnq' S_dealer (Function.update r_adv h r_h) sh_old
          (piFintype fun _ : Fin Q' => piFintype fun _ : ↥(S_new \ C') =>
            polyUniformPMF d B_sm').map fun e_sm' =>
            (v_old,
              (fun j : C' => sh_new j.val,
                fun cIdx j => shamirPartial n' scale (cts' cIdx) (sh_new j.val) (e_sm' cIdx j)))

/-- Simulated joint transcript across `(k, n) → (k', n')`: independent draws from `multiShamirSim`
for the old and new committees. -/
@[expose] noncomputable def crossCommitteeShamirSim {d q k n k' n' Q Q' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (scale : ℤ) (B_sm B_sm' : ℕ)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (cts' : Fin Q' → Ciphertext d q) (targets' : Fin Q' → Negacyclic (ZMod q) d)
    (S_old C L : Finset (Fin n)) (hCL : C ⊆ L)
    (S_new C' L' : Finset (Fin n')) (hCL' : C' ⊆ L') :
    PMF (((C → Negacyclic (ZMod q) d) × (Fin Q → ↥(S_old \ C) → Negacyclic (ZMod q) d)) ×
      ((C' → Negacyclic (ZMod q) d) × (Fin Q' → ↥(S_new \ C') → Negacyclic (ZMod q) d))) :=
  (multiShamirSim hkn hnq scale B_sm cts targets S_old C L hCL).bind fun v_old =>
    (multiShamirSim hkn' hnq' scale B_sm' cts' targets' S_new C' L' hCL').map fun v_new =>
      (v_old, v_new)

/-- Cross-committee joint simulation bound: with one honest old dealer `h ∈ S_dealer`, the
joint view of the old `(k, n)` committee and the new `(k', n')` committee is simulated within
`ε_old + ε_new` by independent `multiShamirSim` simulators. The views omit individual re-sharing
messages (sub-shares sent to corrupt members of the new committee); no hypothesis `h ∉ C` is needed
because `h`'s re-sharing randomness `r_h` is never included in the view. -/
theorem crossCommitteeShamir_closeTo {d q k n k' n' Q Q' : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hkn' : k' < n') (hnq' : n' < q)
    (scale : ℤ) (B_sm B_sm' : ℕ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (cts' : Fin Q' → Ciphertext d q) (targets' : Fin Q' → Negacyclic (ZMod q) d)
    (errs' : Fin Q' → Negacyclic ℤ d) (B_e' : Fin Q' → ℕ)
    (S_dealer S_old C L : Finset (Fin n)) (hDealer : k + 1 ≤ S_dealer.card)
    (h : Fin n) (hh : h ∈ S_dealer)
    (r_adv : Fin n → Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq'))
    (hCL : C ⊆ L) (hL : L.card = k)
    (S_new C' L' : Finset (Fin n')) (hCL' : C' ⊆ L') (hL' : L'.card = k')
    (hphase : ∀ cIdx, (cts cIdx).phase s = targets cIdx + castPoly (scale • errs cIdx))
    (herr : ∀ cIdx j, |(errs cIdx).coeffs j| ≤ (B_e cIdx : ℤ))
    (hphase' : ∀ cIdx, (cts' cIdx).phase s = targets' cIdx + castPoly (scale • errs' cIdx))
    (herr' : ∀ cIdx j, |(errs' cIdx).coeffs j| ≤ (B_e' cIdx : ℤ)) :
    CloseTo
      (crossCommitteeShamirReal hkn hnq hkn' hnq' scale B_sm B_sm' s cts cts'
        S_dealer S_old C h r_adv S_new C')
      (crossCommitteeShamirSim hkn hnq hkn' hnq' scale B_sm B_sm' cts targets cts' targets'
        S_old C L hCL S_new C' L' hCL')
      ((∑ cIdx : Fin Q,
          ((((S_old \ C).card * d * Nat.factorial n ^ 2 * B_e cIdx : ℕ) : ℝ≥0) /
            (2 * B_sm + 1) : ℝ≥0)) +
        (∑ cIdx : Fin Q',
          ((((S_new \ C').card * d * Nat.factorial n' ^ 2 * B_e' cIdx : ℕ) : ℝ≥0) /
            (2 * B_sm' + 1) : ℝ≥0))) := by
  have hreal :
      crossCommitteeShamirReal hkn hnq hkn' hnq' scale B_sm B_sm' s cts cts'
          S_dealer S_old C h r_adv S_new C' =
        (multiShamirReal hkn hnq scale B_sm s cts S_old C).bind fun v_old =>
          (multiShamirReal hkn' hnq' scale B_sm' s cts' S_new C').map fun v_new =>
            (v_old, v_new) := by
    rw [crossCommitteeShamirReal, multiShamirReal]
    dsimp only
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [PMF.bind_map, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun e_sm => ?_)
    dsimp only [Function.comp_def]
    have hdist := shamirReshare_dist_eq hkn hnq hkn' hnq' S_dealer hDealer h hh r r_adv s
    set v_old := (fun i : C => shamirShare hkn hnq r s i.val,
      fun cIdx (i : ↥(S_old \ C)) => shamirPartial n scale (cts cIdx)
        (shamirShare hkn hnq r s i.val) (e_sm cIdx i))
    calc _ = ((PMF.uniformOfFintype _).map
            (fun r_h => shamirReshare hkn' hnq' S_dealer (Function.update r_adv h r_h)
              (shamirShare hkn hnq r s))).bind (fun sh_new =>
              (piFintype fun _ : Fin Q' => piFintype fun _ : ↥(S_new \ C') =>
                polyUniformPMF d B_sm').map fun e_sm' =>
                (v_old, (fun j : C' => sh_new j.val,
                  fun cIdx j => shamirPartial n' scale (cts' cIdx) (sh_new j.val)
                    (e_sm' cIdx j)))) := by
          rw [PMF.bind_map]
          rfl
      _ = ((PMF.uniformOfFintype _).map (fun r' => shamirShare hkn' hnq' r' s)).bind
            (fun sh_new =>
              (piFintype fun _ : Fin Q' => piFintype fun _ : ↥(S_new \ C') =>
                polyUniformPMF d B_sm').map fun e_sm' =>
                (v_old, (fun j : C' => sh_new j.val,
                  fun cIdx j => shamirPartial n' scale (cts' cIdx) (sh_new j.val)
                    (e_sm' cIdx j)))) := by rw [hdist]
      _ = (multiShamirReal hkn' hnq' scale B_sm' s cts' S_new C').map (v_old, ·) := by
          rw [PMF.bind_map, multiShamirReal, PMF.map_bind]
          simp_rw [PMF.map_comp]
          rfl
  rw [hreal, crossCommitteeShamirSim]
  have hold := multiShamir_closeTo hkn hnq scale B_sm s cts targets errs B_e S_old C L hCL hL
    hphase herr
  have hnew := multiShamir_closeTo hkn' hnq' scale B_sm' s cts' targets' errs' B_e' S_new C' L'
    hCL' hL' hphase' herr'
  exact (hold.bind fun v_old _ => hnew.map (v_old, ·)).mono
    (le_of_eq (by
      push_cast
      rfl))

/-! ### 3. Non-Degenerate Concrete Witnesses -/

-- Witness 1 (Mobile-adversary full-coverage proactive refresh): `(k = 1, n = 3, E = 2, q = 257,
-- t = 3, d = 2)`. Across 3 epochs the mobile adversary corrupts `{0}`, `{1}`, and `{2}` in turn
-- (`⋃ e, (C e : Set (Fin 3)) = Set.univ`!), with nonzero secret `s`, nonzero BFV ciphertext &
-- noise, and a nontrivial `< 1` `CloseTo` simulation bound (`144 / 667 < 1`).
private example :
    ∃ hq : Fact (Nat.Prime 257),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 257 := by decide
      let C : Fin 3 → Finset (Fin 3) := fun e => {e}
      let L : Fin 3 → Finset (Fin 3) := C
      let S : Fin 3 → Finset (Fin 3) := fun _ => Finset.univ
      let s : Negacyclic (ZMod 257) 2 := Negacyclic.ofCoeffs ![7, 11]
      let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
      let err : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
      let ct : Ciphertext 2 257 :=
        ⟨Negacyclic.ofCoeffs ![5, 3],
          Negacyclic.ofCoeffs ![5, 3] * s +
            castPoly ((BFV.delta 257 3 : ℤ) • BFV.plainLift m + err)⟩
      let target : Negacyclic (ZMod 257) 2 :=
        castPoly ((BFV.delta 257 3 : ℤ) • BFV.plainLift m)
      (⋃ e : Fin 3, (C e : Set (Fin 3))) = Set.univ ∧
        (∑ e : Fin 3, ∑ _cIdx : Fin 1,
          ((((S e \ C e).card * 2 * Nat.factorial 3 ^ 2 * 1 : ℕ) : ℝ≥0) /
            (2 * 1000 + 1) : ℝ≥0)) < 1 ∧
        CloseTo
          (multiEpochShamirReal hkn hnq 1 (fun _ => 1000) (fun _ => 1) s
            (fun _ _ => ct) S C)
          (multiEpochShamirSim hkn hnq 1 (fun _ => 1000) (fun _ => 1)
            (fun _ _ => ct) (fun _ _ => target) S C L (fun _ => Finset.Subset.refl _))
          (∑ e : Fin 3, ∑ _cIdx : Fin 1,
            ((((S e \ C e).card * 2 * Nat.factorial 3 ^ 2 * 1 : ℕ) : ℝ≥0) /
              (2 * 1000 + 1) : ℝ≥0)) := by
  have hq : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  let C : Fin 3 → Finset (Fin 3) := fun e => {e}
  let S : Fin 3 → Finset (Fin 3) := fun _ => Finset.univ
  have hcov : (⋃ e : Fin 3, (C e : Set (Fin 3))) = Set.univ := by
    ext i
    simp [C]
  have hlt : (∑ e : Fin 3, ∑ _cIdx : Fin 1,
        ((((S e \ C e).card * 2 * Nat.factorial 3 ^ 2 * 1 : ℕ) : ℝ≥0) /
          (2 * 1000 + 1) : ℝ≥0)) < 1 := by
    have hcard : ∀ e : Fin 3, (S e \ C e).card = 2 := fun e => by
      fin_cases e <;> decide
    simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num [Nat.factorial, nsmul_eq_mul]
  refine ⟨hq, hcov, hlt,
    multiEpochShamir_closeTo (d := 2) (q := 257) (k := 1) (n := 3) (E := 2)
      (by decide) (by decide) 1 (fun _ => 1000) (fun _ => 1) _ _ _ _ (fun _ _ => 1)
      S C C (fun _ => Finset.Subset.refl _) (fun _ => by simp [C])
      (fun _ _ => by
        simp [Ciphertext.phase, map_add, one_smul]
        ring)
      (fun _ _ j => by fin_cases j <;> simp)⟩

-- Witness 2 (Dynamic committee change `(k = 1, n = 3) → (k' = 2, n' = 4)` at `q = 65537, t = 5,
-- d = 2`): changes BOTH threshold (`2-of-3 → 3-of-4`) and size (`3 → 4`), proves exact BFV
-- decryption continuity under `S = {0, 1, 2}` and `S' = {1, 2, 3}` on a noisy ciphertext, AND
-- proves a nontrivial `< 1` cross-committee `CloseTo` simulation bound.
private example :
    ∃ hq : Fact (Nat.Prime 65537),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 65537 := by decide
      let hkn' : 2 < 4 := by decide
      let hnq' : 4 < 65537 := by decide
      let hcop' : Nat.Coprime (Nat.factorial 4) 5 := by decide
      let S_old : Finset (Fin 3) := {0, 1, 2}
      let S_new : Finset (Fin 4) := {1, 2, 3}
      let C : Finset (Fin 3) := {0}
      let C' : Finset (Fin 4) := {0, 1}
      let s : Negacyclic (ZMod 65537) 2 := Negacyclic.ofCoeffs ![7, 11]
      let r : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 3
      let r_new : Fin 3 → Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn' hnq') :=
        fun i _ _ => (i.val + 1 : ZMod 65537)
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 3]
      let err : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
      let e_sm : Fin 4 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, 1]
      let ct : Ciphertext 2 65537 :=
        ⟨Negacyclic.ofCoeffs ![5, 3],
          Negacyclic.ofCoeffs ![5, 3] * s +
            castPoly ((BFV.delta 65537 5 : ℤ) • BFV.plainLift m + err)⟩
      let target : Negacyclic (ZMod 65537) 2 :=
        castPoly ((BFV.delta 65537 5 : ℤ) • BFV.plainLift m)
      shamirBfvDecrypt 5 hcop' S_new ct
          (fun j => shamirPartial 4 1 ct
            (shamirReshare hkn' hnq' S_old r_new (shamirShare hkn hnq r s) j) (e_sm j)) = m ∧
        ((∑ _cIdx : Fin 1,
            ((((S_old \ C).card * 2 * Nat.factorial 3 ^ 2 * 1 : ℕ) : ℝ≥0) /
              (2 * 2000 + 1) : ℝ≥0)) +
          (∑ _cIdx : Fin 1,
            ((((S_new \ C').card * 2 * Nat.factorial 4 ^ 2 * 1 : ℕ) : ℝ≥0) /
              (2 * 2000 + 1) : ℝ≥0))) < 1 ∧
        CloseTo
          (crossCommitteeShamirReal (Q := 1) (Q' := 1) hkn hnq hkn' hnq' 1 2000 2000 s
            (fun _ => ct) (fun _ => ct) S_old S_old C 1 r_new S_new C')
          (crossCommitteeShamirSim (Q := 1) (Q' := 1) hkn hnq hkn' hnq' 1 2000 2000
            (fun _ => ct) (fun _ => target) (fun _ => ct) (fun _ => target)
            S_old C C (Finset.Subset.refl _) S_new C' C' (Finset.Subset.refl _))
          ((∑ _cIdx : Fin 1,
              ((((S_old \ C).card * 2 * Nat.factorial 3 ^ 2 * 1 : ℕ) : ℝ≥0) /
                (2 * 2000 + 1) : ℝ≥0)) +
            (∑ _cIdx : Fin 1,
              ((((S_new \ C').card * 2 * Nat.factorial 4 ^ 2 * 1 : ℕ) : ℝ≥0) /
                (2 * 2000 + 1) : ℝ≥0))) := by
  have hq : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have hlt :
      ((∑ _cIdx : Fin 1,
          ((((({0, 1, 2} : Finset (Fin 3)) \ {0}).card * 2 * Nat.factorial 3 ^ 2 * 1 : ℕ) : ℝ≥0) /
            (2 * 2000 + 1) : ℝ≥0)) +
        (∑ _cIdx : Fin 1,
          ((((({1, 2, 3} : Finset (Fin 4)) \ {0, 1}).card * 2 *
            Nat.factorial 4 ^ 2 * 1 : ℕ) : ℝ≥0) / (2 * 2000 + 1) : ℝ≥0))) < 1 := by
    have hc1 : (({0, 1, 2} : Finset (Fin 3)) \ {0}).card = 2 := by decide
    have hc2 : (({1, 2, 3} : Finset (Fin 4)) \ {0, 1}).card = 2 := by decide
    simp only [hc1, hc2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    norm_num [Nat.factorial]
  refine ⟨hq,
    shamirBfvDecrypt_reshare_correct (B_e := 1) (B_sm := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      {0, 1, 2} (by decide) _ _ _ {1, 2, 3} (by decide) _ _ _ _
      (by
        simp [Ciphertext.phase]
        ring)
      (fun j => by fin_cases j <;> simp)
      (fun _ _ j => by fin_cases j <;> simp)
      (by decide),
    hlt,
    crossCommitteeShamir_closeTo (d := 2) (q := 65537) (k := 1) (n := 3) (k' := 2) (n' := 4)
      (Q := 1) (Q' := 1) (by decide) (by decide) (by decide) (by decide) 1 2000 2000 _
      _ _ _ (fun _ => 1) _ _ _ (fun _ => 1)
      {0, 1, 2} {0, 1, 2} {0} {0} (by decide) 1 (by decide) _ (Finset.Subset.refl _) (by decide)
      {1, 2, 3} {0, 1} {0, 1} (Finset.Subset.refl _) (by decide)
      (fun _ => by
        simp [Ciphertext.phase, map_add, one_smul]
        ring)
      (fun _ j => by fin_cases j <;> simp)
      (fun _ => by
        simp [Ciphertext.phase, map_add, one_smul]
        ring)
      (fun _ j => by fin_cases j <;> simp)⟩

-- Witness 3 (`E = 0` and `Q = 0` boundary): single-epoch zero-query proactive simulation achieves
-- exact zero statistical distance (`CloseTo ... 0`).
private example :
    ∃ hq : Fact (Nat.Prime 5),
      let _ := hq
      CloseTo
        (multiEpochShamirReal (d := 1) (q := 5) (k := 1) (n := 3) (E := 0)
          (by decide) (by decide) 1 (fun _ => 0) (fun _ => 0) 0
          (fun _ => Fin.elim0) (fun _ => Finset.univ) (fun _ => {0}))
        (multiEpochShamirSim (d := 1) (q := 5) (k := 1) (n := 3) (E := 0)
          (by decide) (by decide) 1 (fun _ => 0) (fun _ => 0)
          (fun _ => Fin.elim0) (fun _ => Fin.elim0)
          (fun _ => Finset.univ) (fun _ => {0}) (fun _ => {0}) (fun _ => Finset.Subset.refl _))
        0 := by
  have hq : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨hq, ?_⟩
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero] using
    multiEpochShamir_closeTo (d := 1) (q := 5) (k := 1) (n := 3) (E := 0)
      (by decide) (by decide) 1 (fun _ => 0) (fun _ => 0) 0
      (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      (fun _ => Finset.univ) (fun _ => {0}) (fun _ => {0}) (fun _ => Finset.Subset.refl _)
      (fun _ => by decide) (fun _ c => Fin.elim0 c) (fun _ c => Fin.elim0 c)

end Cslib.Crypto.RLWE.ThresholdFHE
