/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.ICSignature
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear

import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel

/-!
# Honest-Dealer ICP-Authenticated Robust Shamir Secret Sharing: intermediate step toward #10426

This module is an intermediate building block toward `#10426` (full Rabin–Ben-Or honest-majority
weak secret sharing and active MPC multiplication, `[RabinBenOr1989]`): it formalizes **only**
honest-dealer information-checking-authenticated `(t, n)` Shamir secret sharing and robust
reconstruction under an honest majority (`2 * t + 1 ≤ n`) over arbitrary finite fields `[Field F]`
`[Fintype F]`, built on `Cslib.Crypto.Protocols.MPC.ICSignature`. **It is not** Rabin–Ben-Or
Verifiable Secret Sharing (WSS/VSS) and **does not** formalize a corrupt dealer, sharing-phase
consistency/complaint/disqualification rounds, dealer commitment/binding, or active MPC
multiplication (all tracked under `#10426`).

1. **Authenticated sharing (`icAuthShare`, `icAuthVectors`):**
   Given a secret `s : F`, an unconditionally honest dealer samples degree-`t` Shamir shares
   `Shamir.share params r s` (`[Shamir1979]`) and equips each party `i` with an `n`-vector
   `ICSignature.BatchSignature F n` (`sh i`, masks `y i : Fin n → F`) and each verifier `j` with
   check vectors `checks i j : ICSignature.CheckVec F` using uniform nonzero multipliers
   `b (i, j) : Fˣ`.
2. **Threshold-`t + 1` robust reconstruction
   (`icAuthOpenSigs`, `icAuthVotes`, `icAuthReconstruct`):**
   Honest verifiers `j ∉ C` accept party `i`'s opening via `ICSignature.CheckVec.Verify`; parties
   with at least `t + 1` accepting votes enter `icAuthAcceptedSet`, and Lagrange interpolation over
   that set recovers the secret.
   - **Honest-party acceptance (`icAuth_honest_always_accepted`):** under `2 * t + 1 ≤ n` and
     `|C| ≤ t`, every honest party `i ∉ C` is accepted despite arbitrary corrupt verification votes.
   - **Reconstruction soundness against rushing corrupt openings
     (`icAuthAuth_reconstruct_sound_le`, `icAuth_reconstruct_sound_le`):** even against a rushing
     adversary whose corrupt openings depend on both coalition `C`'s sharing view and all honest
     broadcast openings, reconstruction fails with probability at most `t * (n - t) / (|F| - 1)`.
   - **Exact sharing-phase privacy (`icAuth_view_eq_sim`, `icAuth_privacy`):** coalition `C`'s
     full sharing-phase view (`sigs` for `i ∈ C` and `checks` for `j ∈ C`) is identically
     distributed across all secrets `s₁, s₂ : F`.

## Scope

- **Honest dealer only:** `icAuthShare` deals a genuine degree-`t` Shamir polynomial with honest
  `ICSignature` check vectors. Malicious-dealer consistency checks, dispute resolution, unique
  committed-secret binding, and active multiplication are out of scope here (`#10426`).
- **Synchronous broadcast opening model:** honest parties broadcast their `BatchSignature`
  values before corrupt verification votes; corrupt `forgeSigs` may rush on honest broadcast
  openings in addition to coalition `C`'s sharing-phase view.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthShareState`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthCoalitionView`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthAdversary`: state, coalition view, and
  rushing reconstruction adversary types using `BatchSignature` and `CheckVec`.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthStateOf`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthViewOf`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthVectors`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthShare`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthViewSim`: honest-dealer
  ICP-authenticated Shamir sharing distribution and secret-independent coalition view simulator.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthOpenSigs`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthVotes`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthAccepted`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthAcceptedSet`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstruct`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthAuthRun`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthRun`: threshold-`t + 1` verification
  and reconstruction experiments.

## Main results

* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_acceptedSet_authorized`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_accepted_forgery_of_ne`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_corrupt_forgery_of_ne`:
  accepted-set authorization and corrupt forgery extraction lemmas.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_honest_always_accepted`: every honest
  party is accepted whenever `2 * t + 1 ≤ n` and `|C| ≤ t`.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthAuth_reconstruct_sound_le`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_reconstruct_sound_le`:
  `t * (n - t) / (|F| - 1)` active reconstruction soundness against rushing corrupt openings.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_view_eq_sim`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_privacy`: exact `t`-privacy of
  `icAuthShare`.

## References

* T. Rabin and M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*, Proc. 21st Annual ACM Symposium on Theory of Computing (STOC '89), pp. 73–85, 1989,
  `doi:10.1145/73007.73014`, `[RabinBenOr1989]` (background motivation; cited at paper level from
  verified bibliographic metadata; ACM full-text PDF not locally inspected).
* A. Shamir, *How to Share a Secret*, Communications of the ACM 22(11), pp. 612–613, 1979,
  `doi:10.1145/359168.359176`, `[Shamir1979]`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir

open Cslib.Crypto.Protocols.MPC.ICSignature
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

private lemma mul_sub_le_threshold {c t n : ℕ} (hct : c ≤ t) (h2t : 2 * t + 1 ≤ n) :
    c * (n - c) ≤ t * (n - t) := by
  zify [show c ≤ n by omega, show t ≤ n by omega]
  nlinarith

/-- Complete honest-dealer state of an `n`-party ICP-authenticated Shamir instance:
each party `i` holds a `BatchSignature F n` (`sigs i` with share `.val` and verifier masks
`.masks`), while each verifier `j` holds check vector `checks i j : CheckVec F` authenticating party
`i`'s share. -/
@[ext] structure ICAuthShareState (F : Type) (n : ℕ) where
  /-- Party `i`'s Shamir share and `n` verifier masks. -/
  sigs : Fin n → BatchSignature F n
  /-- Verifier `j`'s IC check vector for party `i`. -/
  checks : Fin n → Fin n → CheckVec F

/-- Coalition view of a static corrupt set `C ⊆ Fin n` after honest-dealer sharing. -/
@[ext] structure ICAuthCoalitionView (F : Type) (n : ℕ) (C : Finset (Fin n)) where
  /-- Authenticated share records held by corrupt parties `i ∈ C`. -/
  sigs : (i : C) → BatchSignature F n
  /-- IC check vectors held by corrupt verifiers `j ∈ C` for all parties `k`. -/
  checks : Fin n → (j : C) → CheckVec F

/-- Rushing adversary controlling coalition `C ⊆ Fin n` during ICP-authenticated reconstruction:
chooses corrupt broadcast openings `forgeSigs` from `C`'s sharing-phase view together with all
honest parties' broadcast openings `(k ∉ C)`, and chooses corrupt votes `forgeVotes` from `C`'s
view together with all broadcast openings. -/
structure ICAuthAdversary (F : Type) (n : ℕ) (C : Finset (Fin n)) where
  /-- Forged signature openings broadcast by corrupt parties `i ∈ C`. -/
  forgeSigs :
    ICAuthCoalitionView F n C → ((k : {k : Fin n // k ∉ C}) → BatchSignature F n) →
      (i : C) → BatchSignature F n
  /-- Arbitrary verification votes cast by corrupt verifiers `j ∈ C`. -/
  forgeVotes :
    ICAuthCoalitionView F n C → (Fin n → BatchSignature F n) → (j : C) → Fin n → Bool

/-- Assemble an `ICAuthShareState` from share vector `sh`, masks `y`, and unit multipliers `b`. -/
@[expose] def icAuthStateOf {F : Type} [Field F] {n : ℕ} (sh : Fin n → F)
    (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) : ICAuthShareState F n where
  sigs i := ⟨sh i, y i⟩
  checks i j := ⟨(b (i, j) : F), sh i + y i j * (b (i, j) : F)⟩

/-- Extract the sharing-phase view of coalition `C` from an `ICAuthShareState`. -/
@[expose] def icAuthViewOf {F : Type} {n : ℕ} (C : Finset (Fin n))
    (st : ICAuthShareState F n) : ICAuthCoalitionView F n C where
  sigs i := st.sigs i.val
  checks k j := st.checks k j.val

/-- Authenticate an arbitrary share vector `sh : Fin n → F` with independent uniform masks `y` and
unit check keys `b : Fin n × Fin n → Fˣ`. -/
@[expose] noncomputable def icAuthVectors {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (sh : Fin n → F) : PMF (ICAuthShareState F n) :=
  (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ))).map fun p =>
    icAuthStateOf sh p.1 p.2

/-- Honest-dealer ICP-authenticated `(t, n)` Shamir sharing phase: samples uniform degree-`t`
Shamir randomness `r : Shamir.Randomness params` and authenticates `Shamir.share params r s` with
`icAuthVectors`. -/
@[expose] noncomputable def icAuthShare {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (s : F) : PMF (ICAuthShareState F n) :=
  (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
    icAuthVectors (Shamir.share params r s)

/-- Broadcast opened `BatchSignature`s when honest parties `i ∉ C` broadcast `st.sigs i` and
corrupt parties `i ∈ C` broadcast `adv.forgeSigs (icAuthViewOf C st) honestSigs ⟨i, hi⟩`. -/
@[expose] def icAuthOpenSigs {F : Type} {n : ℕ} (C : Finset (Fin n))
    (adv : ICAuthAdversary F n C) (st : ICAuthShareState F n) (i : Fin n) :
    BatchSignature F n :=
  if hi : i ∈ C then adv.forgeSigs (icAuthViewOf C st) (fun k => st.sigs k.val) ⟨i, hi⟩
  else st.sigs i

/-- Verification votes `votes j i` (verifier `j` voting on party `i`'s broadcast signature): honest
verifiers `j ∉ C` run `(st.checks i j).Verify ⟨(oS i).val, (oS i).masks j⟩`, while corrupt
verifiers `j ∈ C` output arbitrary adversarial votes. -/
@[expose] def icAuthVotes {F : Type} [Add F] [Mul F] [DecidableEq F] {n : ℕ}
    (C : Finset (Fin n)) (adv : ICAuthAdversary F n C) (st : ICAuthShareState F n) :
    Fin n → Fin n → Bool :=
  let oS := icAuthOpenSigs C adv st
  fun j i =>
    if hj : j ∈ C then adv.forgeVotes (icAuthViewOf C st) oS ⟨j, hj⟩ i
    else decide ((st.checks i j).Verify ⟨(oS i).val, (oS i).masks j⟩)

/-- Party `i` is accepted iff at least `params.threshold + 1` verifiers vote `true`. -/
@[expose] def icAuthAccepted {F : Type} [Field F] {n : ℕ} (params : Shamir.Params F (Fin n))
    (votes : Fin n → Fin n → Bool) (i : Fin n) : Bool :=
  decide (params.threshold + 1 ≤ (Finset.univ.filter fun j => votes j i = true).card)

/-- Finset of parties accepted by at least `params.threshold + 1` verifiers. -/
@[expose] def icAuthAcceptedSet {F : Type} [Field F] {n : ℕ} (params : Shamir.Params F (Fin n))
    (votes : Fin n → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => icAuthAccepted params votes i = true

/-- Lagrange-interpolate the secret over the accepted set `icAuthAcceptedSet params votes`. -/
@[expose] noncomputable def icAuthReconstruct {F : Type} [Field F] {n : ℕ}
    (params : Shamir.Params F (Fin n))
    (votes : Fin n → Fin n → Bool) (openedSigs : Fin n → BatchSignature F n) : F :=
  Shamir.reconstruct params (icAuthAcceptedSet params votes) fun i => (openedSigs i.val).val

/-- Active reconstruction experiment on an honest-dealer authenticated sharing
`icAuthVectors (Shamir.share params r s)`. -/
@[expose] noncomputable def icAuthAuthRun {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : ICAuthAdversary F n C)
    (r : Shamir.Randomness params) (s : F) : PMF F :=
  (icAuthVectors (Shamir.share params r s)).map fun st =>
    icAuthReconstruct params (icAuthVotes C adv st) (icAuthOpenSigs C adv st)

/-- Honest-dealer ICP-authenticated Shamir sharing + active reconstruction experiment. -/
@[expose] noncomputable def icAuthRun {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : ICAuthAdversary F n C) (s : F) : PMF F :=
  (icAuthShare params s).map fun st =>
    icAuthReconstruct params (icAuthVotes C adv st) (icAuthOpenSigs C adv st)

/-- **Honest-party acceptance (`t < n / 2`)**: under honest majority `2 * t + 1 ≤ n` and
`|C| ≤ t`, every honest party `i ∉ C` is accepted by all `n - |C| ≥ t + 1` honest verifiers,
regardless of corrupt parties' malicious votes. -/
theorem icAuth_honest_always_accepted {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    {i : Fin n} (hi : i ∉ C) :
    icAuthAccepted params (icAuthVotes C adv (icAuthStateOf sh y b)) i = true := by
  simp only [icAuthAccepted, decide_eq_true_eq]
  have hsub : Cᶜ ⊆ Finset.univ.filter
      (fun j => icAuthVotes C adv (icAuthStateOf sh y b) j i = true) := by
    intro j hj
    have hjC : j ∉ C := Finset.mem_compl.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [icAuthVotes, icAuthOpenSigs, icAuthStateOf, CheckVec.Verify, hjC, hi]
  have hcard : params.threshold + 1 ≤ Cᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact hcard.trans (Finset.card_le_card hsub)

/-- Under honest majority `2 * t + 1 ≤ n` and `|C| ≤ t`, `icAuthAcceptedSet` always contains `Cᶜ`
and is therefore `Shamir.authorized`. -/
theorem icAuth_acceptedSet_authorized {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) :
    Shamir.authorized params
      (icAuthAcceptedSet params (icAuthVotes C adv (icAuthStateOf sh y b))) := by
  have hsub : Cᶜ ⊆ icAuthAcceptedSet params (icAuthVotes C adv (icAuthStateOf sh y b)) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      icAuth_honest_always_accepted params h2t C hC adv sh y b (Finset.mem_compl.mp hi)⟩
  have hcard : params.threshold + 1 ≤ Cᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact hcard.trans (Finset.card_le_card hsub)

/-- Whenever active reconstruction fails (`≠ s`) under honest majority and `|C| ≤ t`, some
corrupt party `i ∈ C` is accepted (`i ∈ icAuthAcceptedSet`) with an altered opened share
`(oS i).val ≠ Shamir.share params r s i`. -/
theorem icAuth_accepted_forgery_of_ne {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C) (r : Shamir.Randomness params) (s : F)
    (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    (hne : icAuthReconstruct params
        (icAuthVotes C adv (icAuthStateOf (Shamir.share params r s) y b))
        (icAuthOpenSigs C adv (icAuthStateOf (Shamir.share params r s) y b)) ≠ s) :
    let st := icAuthStateOf (Shamir.share params r s) y b
    ∃ i ∈ icAuthAcceptedSet params (icAuthVotes C adv st),
      i ∈ C ∧ (icAuthOpenSigs C adv st i).val ≠ Shamir.share params r s i := by
  let st := icAuthStateOf (Shamir.share params r s) y b
  let votes := icAuthVotes C adv st
  have hauth := icAuth_acceptedSet_authorized params h2t C hC adv (Shamir.share params r s) y b
  obtain ⟨i, hiA, hiNe⟩ : ∃ i ∈ icAuthAcceptedSet params votes,
      (icAuthOpenSigs C adv st i).val ≠ Shamir.share params r s i := by
    by_contra! hall
    refine hne ?_
    rw [icAuthReconstruct, show (fun x : icAuthAcceptedSet params votes =>
          (icAuthOpenSigs C adv st x.val).val) = fun x => Shamir.share params r s x.val from
        funext fun x => hall x.val x.property]
    exact Shamir.reconstruct_share_eq_secret params r s hauth
  have hiC : i ∈ C := by
    by_contra h
    exact hiNe (by simp [icAuthOpenSigs, st, icAuthStateOf, h])
  exact ⟨i, hiA, hiC, hiNe⟩

/-- Whenever active reconstruction fails (`≠ s`) under honest majority and `|C| ≤ t`, some
corrupt party `i ∈ C` broadcasts a modified share verified by some honest verifier `j ∈ Cᶜ`. -/
theorem icAuth_corrupt_forgery_of_ne {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C) (r : Shamir.Randomness params) (s : F)
    (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    (hne : icAuthReconstruct params
        (icAuthVotes C adv (icAuthStateOf (Shamir.share params r s) y b))
        (icAuthOpenSigs C adv (icAuthStateOf (Shamir.share params r s) y b)) ≠ s) :
    ∃ i ∈ C, ∃ j ∈ Cᶜ,
      let st := icAuthStateOf (Shamir.share params r s) y b
      let oS := icAuthOpenSigs C adv st
      (oS i).val ≠ Shamir.share params r s i ∧
        (st.checks i j).Verify ⟨(oS i).val, (oS i).masks j⟩ := by
  let st := icAuthStateOf (Shamir.share params r s) y b
  let votes := icAuthVotes C adv st
  obtain ⟨i, hiA, hiC, hiNe⟩ :=
    icAuth_accepted_forgery_of_ne params h2t C hC adv r s y b hne
  obtain ⟨j, hjF, hjNotC⟩ : ∃ j ∈ Finset.univ.filter (fun j => votes j i = true), j ∉ C := by
    by_contra! hallJ
    have hle := Finset.card_le_card hallJ
    have hacc : params.threshold + 1 ≤ (Finset.univ.filter fun j => votes j i = true).card := by
      simpa [icAuthAccepted] using (Finset.mem_filter.mp hiA).2
    omega
  exact ⟨i, hiC, j, Finset.mem_compl.mpr hjNotC, hiNe,
    by simpa [votes, icAuthVotes, hjNotC] using (Finset.mem_filter.mp hjF).2⟩

private lemma icAuthViewOf_update_of_not_mem {F : Type} [Field F] {n : ℕ}
    (C : Finset (Fin n)) (sh : Fin n → F) (y : Fin n → Fin n → F)
    (b : Fin n × Fin n → Fˣ) {i₀ j₀ : Fin n} (hj₀ : j₀ ∉ C) (u : Fˣ) :
    icAuthViewOf C (icAuthStateOf sh y (Function.update b (i₀, j₀) u)) =
      icAuthViewOf C (icAuthStateOf sh y b) := by
  ext k ⟨j, hj⟩
  · rfl
  · rfl
  · have hne : (k, j) ≠ (i₀, j₀) := fun h => by
      have h2 : j = j₀ := congrArg Prod.snd h
      exact hj₀ (h2 ▸ hj)
    simp [icAuthViewOf, icAuthStateOf, hne]
  · have hne : (k, j) ≠ (i₀, j₀) := fun h => by
      have h2 : j = j₀ := congrArg Prod.snd h
      exact hj₀ (h2 ▸ hj)
    simp [icAuthViewOf, icAuthStateOf, hne]

private lemma icAuth_auth_reconstruct_sound_ennreal_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C) (r : Shamir.Randomness params) (s : F) :
    (icAuthAuthRun params C adv r s).toOuterMeasure {s' | s' ≠ s} ≤
      ((params.threshold * (n - params.threshold) : ℕ) : ℝ≥0∞) *
        ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let sh := Shamir.share params r s
  let badPair (y : Fin n → Fin n → F) (ij : Fin n × Fin n) : Set (Fin n × Fin n → Fˣ) :=
    {b | let st := icAuthStateOf sh y b
         let oS := icAuthOpenSigs C adv st
         (oS ij.1).val ≠ sh ij.1 ∧
           (st.checks ij.1 ij.2).Verify ⟨(oS ij.1).val, (oS ij.1).masks ij.2⟩}
  rw [icAuthAuthRun, icAuthVectors, PMF.map_comp, PMF.toOuterMeasure_map_apply,
    ← PMF.uniformOfFintype_prod]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun y => ?_
  rw [PMF.toOuterMeasure_map_apply]
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono fun b hb => ?_).trans
    ((MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure)
      (C ×ˢ Cᶜ) (badPair y)).trans
      ((Finset.sum_le_card_nsmul _ _ (((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹)
        fun ij hij => ?_).trans ?_))
  · obtain ⟨i, hiC, j, hjCc, h1, h2⟩ :=
      icAuth_corrupt_forgery_of_ne params h2t C hC adv r s y b hb
    exact Set.mem_biUnion (x := (i, j)) (Finset.mem_product.mpr ⟨hiC, hjCc⟩) ⟨h1, h2⟩
  · have hj₀ : ij.2 ∉ C := Finset.mem_compl.mp (Finset.mem_product.mp hij).2
    refine PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update ij (badPair y ij)
      (q := ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹) fun b => ?_
    refine (PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton ?_).trans_eq
      (by rw [Fintype.card_units])
    let oS := icAuthOpenSigs C adv (icAuthStateOf sh y b)
    have hoS (u : Fˣ) :
        icAuthOpenSigs C adv (icAuthStateOf sh y (Function.update b ij u)) = oS := by
      funext i
      simp only [icAuthOpenSigs, icAuthViewOf_update_of_not_mem C sh y b hj₀ u, oS]
      split_ifs <;> rfl
    intro u₁ hu₁ u₂ hu₂
    simp only [Set.mem_ofPred_eq, badPair, hoS] at hu₁ hu₂
    exact verify_forge_subsingleton ⟨sh ij.1, y ij.1 ij.2⟩
      ⟨(oS ij.1).val, (oS ij.1).masks ij.2⟩ hu₁.1
      (by simpa [icAuthStateOf] using hu₁.2) (by simpa [icAuthStateOf] using hu₂.2)
  · rw [nsmul_eq_mul, Finset.card_product, Finset.card_compl, Fintype.card_fin]
    exact mul_le_mul' (Nat.cast_le.mpr (mul_sub_le_threshold hC h2t)) le_rfl

/-- **Fixed-Randomness Robust Reconstruction Soundness (`t < n / 2`)**: for any fixed
degree-`t` Shamir randomness `r` and secret `s`, authenticating `Shamir.share params r s` with
honest-dealer `ICSignature` check vectors recovers `s` except with probability at most
`t * (n - t) / (|F| - 1)` against any rushing active coalition `|C| ≤ t` (`2 * t + 1 ≤ n`). -/
theorem icAuthAuth_reconstruct_sound_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C) (r : Shamir.Randomness params) (s : F) :
    ((icAuthAuthRun params C adv r s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      ((params.threshold * (n - params.threshold) : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hne : Fintype.card F - 1 ≠ 0 := by omega
  have hle := icAuth_auth_reconstruct_sound_ennreal_le params h2t C hC adv r s
  rw [div_eq_mul_inv, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (le_of_lt h1)]
  ennreal_to_real using hle

/-- **Honest-Dealer ICP-Authenticated Shamir Reconstruction Soundness (`t < n / 2`)**: under honest
majority `2 * t + 1 ≤ n`, against any rushing active coalition `C` of size `≤ t`,
`icAuthReconstruct` recovers the exact secret `s` except with probability at most
`t * (n - t) / (|F| - 1)`. -/
theorem icAuth_reconstruct_sound_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C) (s : F) :
    ((icAuthRun params C adv s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      ((params.threshold * (n - params.threshold) : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hne : Fintype.card F - 1 ≠ 0 := by omega
  have hrun :
      icAuthRun params C adv s =
        (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
          icAuthAuthRun params C adv r s := by
    rw [icAuthRun, icAuthShare, PMF.map_bind]
    rfl
  have hbound :
      (icAuthRun params C adv s).toOuterMeasure {s' | s' ≠ s} ≤
        ((params.threshold * (n - params.threshold) : ℕ) : ℝ≥0∞) *
          ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hrun]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun r =>
      icAuth_auth_reconstruct_sound_ennreal_le params h2t C hC adv r s
  rw [div_eq_mul_inv, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (le_of_lt h1)]
  ennreal_to_real using hbound

/-- Bijection masking all honest-party check vectors held by corrupt verifiers `j ∈ C`. -/
private def icAuthMaskEquiv {F : Type} [Field F] {n : ℕ} (C : Finset (Fin n)) (sh : Fin n → F) :
    ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ)) ≃
      ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ)) where
  toFun p :=
    (fun k j => if k ∉ C ∧ j ∈ C then sh k + p.1 k j * (p.2 (k, j) : F) else p.1 k j, p.2)
  invFun q :=
    (fun k j =>
      if k ∉ C ∧ j ∈ C then (q.1 k j - sh k) * (((q.2 (k, j))⁻¹ : Fˣ) : F) else q.1 k j, q.2)
  left_inv p := by
    rcases p with ⟨y, b⟩
    refine Prod.ext (funext fun k => funext fun j => ?_) rfl
    by_cases h : k ∉ C ∧ j ∈ C <;> simp [h]
  right_inv q := by
    rcases q with ⟨z, b⟩
    refine Prod.ext (funext fun k => funext fun j => ?_) rfl
    by_cases h : k ∉ C ∧ j ∈ C <;> simp [h]

/-- Reconstructs a coalition view from coalition shares `shC : C → F` and masked randomness
`(z, b)` without accessing any honest party's share. -/
private def icAuthSimViewOf {F : Type} [Field F] {n : ℕ} (C : Finset (Fin n)) (shC : C → F)
    (z : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) : ICAuthCoalitionView F n C where
  sigs i := ⟨shC i, z i.val⟩
  checks k j :=
    if hk : k ∈ C then ⟨(b (k, j.val) : F), shC ⟨k, hk⟩ + z k j.val * (b (k, j.val) : F)⟩
    else ⟨(b (k, j.val) : F), z k j.val⟩

/-- Secret-independent coalition view simulator for `icAuthShare`. -/
noncomputable def icAuthViewSim {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Finset (Fin n)) : PMF (ICAuthCoalitionView F n C) :=
  (PMF.uniformOfFintype (C → F)).bind fun shC =>
    (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ))).map fun p =>
      icAuthSimViewOf C shC p.1 p.2

/-- For every secret `s` and coalition `C` of size `≤ t`, the exact marginal distribution of `C`'s
sharing-phase view equals the secret-independent simulator `icAuthViewSim C`. -/
theorem icAuth_view_eq_sim {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold) (s : F) :
    (icAuthShare params s).map (icAuthViewOf C) = icAuthViewSim C := by
  have hinner : ∀ r : Shamir.Randomness params,
      (icAuthVectors (Shamir.share params r s)).map (icAuthViewOf C) =
        (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ))).map fun p =>
          icAuthSimViewOf C (fun i : C => Shamir.share params r s i.val) p.1 p.2 := by
    intro r
    rw [icAuthVectors, PMF.map_comp]
    relabel_uniform (icAuthMaskEquiv C (Shamir.share params r s))
    dsimp only [Function.comp_def, icAuthViewOf, icAuthStateOf, icAuthSimViewOf, icAuthMaskEquiv,
      Equiv.coe_fn_mk]
    congr 1
    · funext ⟨i, hi⟩
      ext <;> simp [hi]
    · funext k ⟨j, hj⟩
      by_cases hk : k ∈ C <;> simp [hk, hj]
  rw [icAuthShare, PMF.map_bind]
  simp_rw [hinner]
  rw [icAuthViewSim, ← Shamir.uniformOfFintype_map_restrict_share params C hC s, PMF.bind_map]
  rfl

/-- **Honest-Dealer ICP-Authenticated Shamir Perfect Privacy**: for any coalition `C` with
`C.card ≤ t`, the full sharing-phase view of `C` (Shamir shares, IC masks, and all check
vectors held by `C`) has the exact same distribution for any two secrets `s₁, s₂ : F`. -/
theorem icAuth_privacy {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold) (s₁ s₂ : F) :
    (icAuthShare params s₁).map (icAuthViewOf C) =
      (icAuthShare params s₂).map (icAuthViewOf C) := by
  rw [icAuth_view_eq_sim params C hC s₁, icAuth_view_eq_sim params C hC s₂]

end Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir
