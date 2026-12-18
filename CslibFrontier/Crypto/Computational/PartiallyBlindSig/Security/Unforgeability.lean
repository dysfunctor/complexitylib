/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.ForkPass
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Unblinded static-info ROM EUF-CMA step for Abe–Okamoto signatures under `DiscreteLog`

This module establishes an unblinded static-info ROM EUF-CMA step under `F.DiscreteLog` for the
fixed-tag Abe–Okamoto Schnorr-OR signature scheme `pbsStaticInfoNativeROMScheme`—not interactive
blind-signature one-more unforgeability (OMUF, left open under `#5293`; concurrent poly-many
interactive OMUF is strictly stronger and broken under plain `DiscreteLog` by ROS attacks)—along
with a boundary refutation showing that fixing a constant group description `d₀` refutes
`ROMSignature.EUFCMA`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pbsForkOutput`: two-branch discrete-logarithm witness
  extractor operating on two native `pbsForkPass` outputs.
* `Cslib.Crypto.PrimeOrderGroupFamily.pbsForkingAdversary`: uniform strict-PPT coin-flipped
  two-branch discrete-logarithm adversary constructed from a replay machine.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pbsForkingAdversary`: uniform strict-PPT
  certificate for `pbsForkingAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_eufCmaGame_pbsWordROMScheme_sampled_le`:
  concrete word-ROM EUF-CMA bound for `pbsWordROMScheme` targeting `pbsSampledSimulate`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_eufCmaGame_pbsWordROMScheme_twoPass_le`:
  generic two-pass coin-flipped forking reduction bound for `pbsWordROMScheme` against
  `F.discreteLogGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme`:
  asymptotic unblinded static-info ROM EUF-CMA step for `pbsStaticInfoNativeROMScheme` under
  `F.DiscreteLog` (not interactive OMUF; `#5293`).
* `Cslib.Crypto.PrimeOrderGroupFamily.not_eufCma_pbsStaticInfo_const_group`: boundary refutation
  showing `ROMSignature.EUFCMA` fails over any fixed constant group description `d₀`.

## Implementation notes

The forking adversary `pbsForkingAdversary` flips a single fair bit `coin` to embed its
discrete-logarithm challenge `u` into either the public key `pk` (`coin = false`) or the public
tag `z` (`coin = true`), sampling the complementary exponent `β ← F.sampleExp n d`. When two
replayed `pbsForkPass` runs fork on the same random-oracle query with distinct challenges,
`pbsWordSigma_specialSoundness` guarantees at least one of the two OR-branches (`ω₁ ≠ ω₂` or
`δ₁ ≠ δ₂`) extracts a valid discrete logarithm (`pbsFork_pointwise_le`), losing at most a factor
of `2` in extraction probability (`fork_twoPass_le_two_mul_ideal`).

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
open Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Two-branch forking adversary and strict-PPT certificate -/

section ForgingAdversary

/-- Output witness extracted from two native `pbsForkPass` runs: if the fork condition holds,
`coin = false` extracts the `pk`-witness `(ω₁ - ω₂)⁻¹ (ρ₂ - ρ₁)` and `coin = true` extracts the
`z`-witness `(δ₁ - δ₂)⁻¹ (σ₂ - σ₁)`. -/
@[expose] def pbsForkOutput (d : F.Desc) (coin : Bool) (answers answers' : List (List Bool))
    (first second : ℕ × List Bool × PbsSignatureWord) : List Bool :=
  let (index, _, sig₁) := first
  let (index', _, sig₂) := second
  let q := F.order d
  if index ≠ 0 ∧ index' = index ∧ answers.getD (index - 1) [] ≠ answers'.getD (index - 1) [] then
    if coin then
      if ofBits sig₁.delta % q ≠ ofBits sig₂.delta % q then
        (extractNat q (ofBits sig₁.delta) (ofBits sig₂.sigma)
          (ofBits sig₂.delta) (ofBits sig₁.sigma)).bits
      else []
    else
      if ofBits sig₁.omega % q ≠ ofBits sig₂.omega % q then
        (extractNat q (ofBits sig₁.omega) (ofBits sig₂.rho)
          (ofBits sig₂.omega) (ofBits sig₁.rho)).bits
      else []
  else []

/-- Two-pass native execution from fixed `(n, d, pkz, coin)`. -/
private noncomputable def pbsForkPairFromKey {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pkz : List Bool) (coin : Bool) :
    ProbComp (List Bool) := do
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let transcripts ← OracleComp.replicate (budget + budget)
    (pbsSampledTranscript F n d pkz (width n))
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← pbsForkPass F machine c e keyC keyD d ⟨n, pkz, tape, ⟨transcripts, answers⟩⟩
  let second ← pbsForkPass F machine c e keyC keyD d
    ⟨n, pkz, tape, ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.pbsForkOutput d coin answers answers' first second

/-- **The native coin-flipped two-branch forking discrete-logarithm adversary** constructed from
any replay machine `machine`. -/
noncomputable def pbsForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, uWord) := input
  let coinWord ← BitString.sampleList 1
  let coin := coinWord == [true]
  let β ← F.sampleExp n d
  let vWord := F.smul (d, β, F.encode d (F.generator d))
  let pkz := if coin then encPbsKeyPairWord (vWord, uWord) else encPbsKeyPairWord (uWord, vWord)
  F.pbsForkPairFromKey machine c e keyC keyD width n d pkz coin

attribute [local fun_prop] IsPPTOn.replicate PrimeOrderGroupFamily.isPPTOn_sampleExp
  ComputableInPolyTime.binary_mod'

/-- Polynomial-time computability of `pbsForkOutput`. -/
theorem computableInPolyTime_pbsForkOutput :
    ComputableInPolyTime
      (fun ((d, coin, answers, answers', first, second) :
          F.Desc × Bool × List (List Bool) × List (List Bool) ×
          (ℕ × List Bool × PbsSignatureWord) × (ℕ × List Bool × PbsSignatureWord)) =>
        F.pbsForkOutput d coin answers answers' first second)
      (encProd F.encDesc (encProd encBool (encProd (encList encBits) (encProd (encList encBits)
        (encProd (encProd encUnary (encProd encBits encPbsSignatureWord))
          (encProd encUnary (encProd encBits encPbsSignatureWord))))))) encBits := by
  have := ComputableInPolyTime.bitsToNat
  have := ComputableInPolyTime.natBits
  unfold pbsForkOutput
  refine ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_and
      (ComputableInPolyTime.decide_ne (encB := encUnary) (by realize_ppt) (by realize_ppt))
      (ComputableInPolyTime.decide_and
        (ComputableInPolyTime.decide_eq' (encB := encUnary) (by realize_ppt) (by realize_ppt))
        (ComputableInPolyTime.decide_ne (encB := encBits) (by realize_ppt) (by realize_ppt))))
    (ComputableInPolyTime.ite (by realize_ppt)
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_ne (encB := encNat) (by realize_ppt) (by realize_ppt))
        (by realize_ppt) (by realize_ppt))
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_ne (encB := encNat) (by realize_ppt) (by realize_ppt))
        (by realize_ppt) (by realize_ppt)))
    (by realize_ppt)

/-- `pbsForkingAdversary` is uniform strict PPT whenever `width` is computable in polynomial
time. -/
theorem isPPTOn_pbsForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.pbsForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  have hout := computableInPolyTime_pbsForkOutput F
  have hpair : IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encBool))) encBits
      (fun (n, d, pkz, coin) => F.pbsForkPairFromKey machine c e keyC keyD width n d pkz coin) := by
    have := isPPTOn_pbsSampledTranscript F
    have := isPPTOn_pbsForkPass F machine c e keyC keyD
    realize_ppt [pbsForkPairFromKey]
  realize_ppt [pbsForkingAdversary]

end ForgingAdversary

/-! ### Adversary law and static-info ROM EUF-CMA reduction -/

section Law

variable {F}

/-- Extract the `ForkingReduction.Outcome` from a forking-algorithm result tuple. -/
private abbrev forkOutcome {ι α β M T C Z : Type} :
    ι × ((α × ForkingReduction.Outcome M T C Z) × β) → ForkingReduction.Outcome M T C Z
  | (_, ((_, o), _)) => o

/-- Evaluate `OracleComp.forkingAlgorithm` on the `pbsWordSigma` Fiat–Shamir forking program. -/
private noncomputable abbrev pbsForkEval {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (s : (F.Carrier d × F.Carrier d) × A.Coins ×
      List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers : Fin q → BitString m) :=
  OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) q
    (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A) s answers

/-- Tag a scalar word guess with the branch selected by `coin`. -/
private def pbsTaggedGuess (d : F.Desc) (coin : Bool) (guess : List Bool) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  let g : ZMod (F.order d) := ofBits guess
  if coin then .inr g else .inl g

private theorem forkingAlgorithm_win_accepts {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (y : F.Carrier d × F.Carrier d) (coins : A.Coins)
    (transcripts : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m ×
      PbsSignatureWord))
    (answers : Fin q → BitString m) {j : Fin q}
    (hj : (pbsForkEval d hm A (y, coins, transcripts) answers).1 = some j) :
    (F.pbsWordSigma d hm).verify y
      (forkOutcome (pbsForkEval d hm A (y, coins, transcripts) answers)).commitment
      (answers j)
      (forkOutcome (pbsForkEval d hm A (y, coins, transcripts) answers)).response = true := by
  simp only [pbsForkEval, OracleComp.forkingAlgorithm] at hj ⊢
  generalize hrun : OracleComp.runWithAnswers (Classical.arbitrary (BitString m))
    (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A
      (y, coins, transcripts))
    (List.ofFn answers) = run at hj ⊢
  obtain ⟨⟨position, outcome⟩, queries⟩ := run
  obtain ⟨hposition, -⟩ := OracleComp.validIndex_eq_some hj
  have h := (ForkingReduction.runWithAnswers_program (Classical.arbitrary (BitString m))
    (FiatShamir.signer (F.pbsHashPointEmbedding d))
    (FiatShamir.check (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) y)
    (FiatShamir.rejectsProgrammed (F.pbsHashPointEmbedding d) _ y) (A.forge y coins) transcripts
    (List.ofFn answers) hrun).2 j hposition
  dsimp only [FiatShamir.check] at h
  obtain ⟨-, hchal, hver⟩ := h
  rw [← hchal, List.getD_ofFn] at hver
  exact hver

private theorem eval_replicate_pbsSampledTranscript (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (count : ℕ) :
    ProbComp.eval (OracleComp.replicate count
        (pbsSampledTranscript F n d (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) m)) =
      ((Probability.PMF.iid (simulateConversation (pbsSampledSimulate F n d hm) y) count).map
        List.ofFn).map (List.map (pbsTranscriptWords F d)) := by
  rw [ProbComp.eval_replicate_iid, eval_pbsSampledTranscript F n d hm y, Probability.PMF.iid_map,
    PMF.map_comp, PMF.map_comp]
  congr 1
  funext xs
  simp [Function.comp_def, List.map_ofFn]

private theorem eval_sampleList_one_eq_bool :
    (ProbComp.eval (BitString.sampleList 1)).map (fun w => w == [true]) =
      PMF.uniformOfFintype Bool := by
  rw [BitString.eval_sampleList 1, BitString.uniformList]
  relabel_uniform (Equiv.funUnique (Fin 1) Bool) with b
  cases hb : b 0 <;> simp [List.ofFn_succ, hb]

private noncomputable def pbsBranchExtract (d : F.Desc) {m : ℕ} (_ : 2 ^ m ≤ F.order d)
    (coin : Bool) (_ : F.Carrier d × F.Carrier d) (_ : F.Carrier d × CommitPair (F.Carrier d))
    (_ : BitString m) (sigW₁ : PbsSignatureWord) (_ : BitString m) (sigW₂ : PbsSignatureWord) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  let s₁ := F.decodePbsSignature d sigW₁
  let s₂ := F.decodePbsSignature d sigW₂
  if coin then
    .inr (if s₁.delta ≠ s₂.delta then extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta else 0)
  else
    .inl (if s₁.omega ≠ s₂.omega then extractDlog s₁.rho s₁.omega s₂.rho s₂.omega else 0)

/-- Branch-specific extracted witness from a pair of spliced `pbsForkEval` runs. -/
private noncomputable def pbsForkOutcomeBranch {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (coin : Bool)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (s : (F.Carrier d × F.Carrier d) × A.Coins ×
      List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers answers' : Fin (q + 1) → BitString m) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  match (pbsForkEval d hm A s answers).1 with
  | none => if coin then .inr 0 else .inl 0
  | some j =>
    if (pbsForkEval d hm A s (Probability.Forking.splice j answers answers')).1 = some j ∧
        answers j ≠ answers' j then
      pbsBranchExtract d hm coin s.1
        (forkOutcome (pbsForkEval d hm A s answers)).commitment
        (forkOutcome (pbsForkEval d hm A s answers)).challenge
        (forkOutcome (pbsForkEval d hm A s answers)).response
        (forkOutcome (pbsForkEval d hm A s
          (Probability.Forking.splice j answers answers'))).challenge
        (forkOutcome (pbsForkEval d hm A s
          (Probability.Forking.splice j answers answers'))).response
    else if coin then .inr 0 else .inl 0

/-- Combined OR-witness extracted from a pair of spliced `pbsForkEval` runs. -/
private noncomputable def pbsForkOutcomeExtract {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (s : (F.Carrier d × F.Carrier d) × A.Coins ×
      List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers answers' : Fin (q + 1) → BitString m) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  match (pbsForkEval d hm A s answers).1 with
  | none => .inl 0
  | some j =>
    if (pbsForkEval d hm A s (Probability.Forking.splice j answers answers')).1 = some j ∧
        answers j ≠ answers' j then
      F.pbsWordExtract d hm s.1
        (forkOutcome (pbsForkEval d hm A s answers)).commitment
        (forkOutcome (pbsForkEval d hm A s answers)).challenge
        (forkOutcome (pbsForkEval d hm A s answers)).response
        (forkOutcome (pbsForkEval d hm A s
          (Probability.Forking.splice j answers answers'))).challenge
        (forkOutcome (pbsForkEval d hm A s
          (Probability.Forking.splice j answers answers'))).response
    else .inl 0

private theorem pbsForkOutput_eq_fork {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (coin : Bool)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (s : (F.Carrier d × F.Carrier d) × A.Coins ×
      List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers answers' : Fin (q + 1) → BitString m) :
    pbsTaggedGuess d coin
      (F.pbsForkOutput d coin ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn)
        (forkRunWords (pbsForkEval d hm A s answers))
        (forkRunWords (pbsForkEval d hm A s
          (Probability.Forking.splice ((pbsForkEval d hm A s answers).1.getD 0)
            answers answers')))) =
      pbsForkOutcomeBranch d hm coin A s answers answers' := by
  have hfw {q' : ℕ} {M' T' Z' Q' : Type}
      (r : Option (Fin q') × ((Option ℕ × ForkingReduction.Outcome M' T' (BitString m) Z') ×
        List Q')) :
      forkRunWords r =
        (forkIndexCode r.1, List.ofFn (forkOutcome r).challenge, (forkOutcome r).response) := by
    obtain ⟨_, ⟨_, _⟩, _⟩ := r
    rfl
  unfold pbsTaggedGuess pbsForkOutcomeBranch
  simp only [hfw, pbsForkOutput]
  -- Case split on whether the first run accepts at some query index `j`.
  rcases hidx₁ : (pbsForkEval d hm A s answers).1 with _ | j
  · cases coin <;> simp [forkIndexCode, ofBits]
  · rw [Option.getD_some]
    have hget (a : Fin (q + 1) → BitString m) :
        ((List.ofFn a).map List.ofFn).getD (forkIndexCode (some j) - 1) [] = List.ofFn (a j) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn]
      simp [forkIndexCode, j.isLt]
    simp only [hget]
    -- Case split on whether the spliced second run accepts at the same index `j` with fresh answer.
    rcases hidx₂ : (pbsForkEval d hm A s
        (Probability.Forking.splice j answers answers')).1 with _ | j'
    · cases coin <;> simp [forkIndexCode, ofBits]
    · by_cases hcond : j' = j ∧ answers j ≠ answers' j
      · obtain ⟨rfl, hne⟩ := hcond
        have hne' : List.ofFn (answers j') ≠ List.ofFn (answers' j') :=
          fun h => hne (List.ofFn_injective h)
        have hlhs : forkIndexCode (some j') ≠ 0 ∧ forkIndexCode (some j') =
            forkIndexCode (some j') ∧ List.ofFn (answers j') ≠ List.ofFn (answers' j') :=
          ⟨by simp [forkIndexCode], rfl, hne'⟩
        have hrhs : some j' = some j' ∧ answers j' ≠ answers' j' := ⟨rfl, hne⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlhs), ite_eq_left_of_eq_true _ _ (eq_true hrhs)]
        have hmod : ∀ a b : ℕ, (a % F.order d ≠ b % F.order d) ↔
            ((a : ZMod (F.order d)) ≠ b) := fun a b =>
          not_congr (ZMod.natCast_eq_natCast_iff' a b (F.order d)).symm
        cases coin <;> simp only [pbsBranchExtract, Bool.false_eq_true, ite_false, ite_true,
            decodePbsSignature]
        · simp only [hmod]
          split_ifs with hω
          · simp only [ofBits_bits, extractNat_cast hω, extractDlog, eq_true hω, ↓reduceIte]
          · simp only [hω, ↓reduceIte]
            simp [ofBits]
        · simp only [hmod]
          split_ifs with hδ
          · simp only [ofBits_bits, extractNat_cast hδ, extractDlog, eq_true hδ, ↓reduceIte]
          · simp only [hδ, ↓reduceIte]
            simp [ofBits]
      · have hl : ¬(forkIndexCode (some j) ≠ 0 ∧ forkIndexCode (some j') = forkIndexCode (some j) ∧
            List.ofFn (answers j) ≠ List.ofFn (answers' j)) := fun ⟨_, h₂, h₃⟩ =>
          hcond ⟨Fin.ext (by simpa [forkIndexCode] using h₂), fun h => h₃ (by rw [h])⟩
        have hr : ¬(some j' = some j ∧ answers j ≠ answers' j) := fun ⟨h₁, h₂⟩ =>
          hcond ⟨Option.some_injective _ h₁, h₂⟩
        simp only [hl, hr, ite_false]
        cases coin <;> simp [ofBits]

private noncomputable def pbsForkBranchPMF (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (n : ℕ) (coin : Bool)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (Qs Qro : ℕ) (y : F.Carrier d × F.Carrier d) :
    PMF (ZMod (F.order d) ⊕ ZMod (F.order d)) :=
  (Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) y)
    (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
      (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
    fun result => match result with
      | none => if coin then .inr 0 else .inl 0
      | some (_, ((_, o₁), _), ((_, o₂), _)) =>
          pbsBranchExtract d hm coin y o₁.commitment o₁.challenge o₁.response o₂.challenge
            o₂.response

private noncomputable abbrev pbsSavedForger {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (d : F.Desc) (n : ℕ) :=
  F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)

private theorem pbsFork_pointwise_le {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (x α : ZMod (F.order d)) (coins : A.Coins)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers answers' : Fin (q + 1) → BitString m) :
    (if decide (F.PbsOrWitnessRel d
        (pbsForkOutcomeExtract d hm A ((x • F.generator d, α • F.generator d), coins, trs)
          answers answers')
        (x • F.generator d, α • F.generator d)) then (1 : ℝ≥0∞) else 0) ≤
      (if decide (pbsForkOutcomeBranch d hm false A
          ((x • F.generator d, α • F.generator d), coins, trs) answers answers' = .inl x)
        then 1 else 0) +
      (if decide (pbsForkOutcomeBranch d hm true A
          ((x • F.generator d, α • F.generator d), coins, trs) answers answers' = .inr α)
        then 1 else 0) := by
  unfold pbsForkOutcomeExtract pbsForkOutcomeBranch
  set r₁ := pbsForkEval d hm A ((x • F.generator d, α • F.generator d), coins, trs) answers
  rcases hidx₁ : r₁.1 with _ | j
  · simp only [Bool.false_eq_true, ite_false, PbsOrWitnessRel,
      (F.smul_generator_injective d).eq_iff, Sum.inl.injEq]
    exact le_self_add
  · by_cases hcond : (pbsForkEval d hm A ((x • F.generator d, α • F.generator d), coins, trs)
        (Probability.Forking.splice j answers answers')).1 = some j ∧ answers j ≠ answers' j
    · simp only [hcond.1, eq_true hcond.2, and_self, ↓reduceIte, pbsWordExtract, pbsBranchExtract,
        Bool.false_eq_true]
      set r₂ := pbsForkEval d hm A ((x • F.generator d, α • F.generator d), coins, trs)
        (Probability.Forking.splice j answers answers')
      set s₁ := F.decodePbsSignature d (forkOutcome r₁).response
      set s₂ := F.decodePbsSignature d (forkOutcome r₂).response
      -- Either the `pk`-branch challenges differ (`ω₁ ≠ ω₂`) or the `z`-branch challenges differ.
      by_cases hω : s₁.omega ≠ s₂.omega
      · simp only [eq_true hω, ↓reduceIte, PbsOrWitnessRel, (F.smul_generator_injective d).eq_iff,
          Sum.inl.injEq]
        by_cases hx : extractDlog s₁.rho s₁.omega s₂.rho s₂.omega = x <;> simp [hx]
      · have hv₁ := forkingAlgorithm_win_accepts d hm A _ coins trs answers hidx₁
        have hv₂ := forkingAlgorithm_win_accepts d hm A _ coins trs
          (Probability.Forking.splice j answers answers') hcond.1
        simp only [Probability.Forking.splice, ↓reduceIte, lt_self_iff_false] at hv₂
        obtain ⟨-, -, hchal₁⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₁
        obtain ⟨-, -, hchal₂⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₂
        have hδ : s₁.delta ≠ s₂.delta := fun h =>
          (F.challengeEmbedding d hm).injective.ne hcond.2
            (hchal₁.symm.trans ((by rw [not_not.mp hω, h] :
              s₁.omega + s₁.delta = s₂.omega + s₂.delta).trans hchal₂))
        simp only [hω, ↓reduceIte, eq_true hδ, PbsOrWitnessRel,
          (F.smul_generator_injective d).eq_iff, Sum.inr.injEq]
        by_cases hα : extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta = α <;> simp [hα]
    · simp only [hcond, ite_false, Bool.false_eq_true, PbsOrWitnessRel,
        (F.smul_generator_injective d).eq_iff, Sum.inl.injEq]
      exact le_self_add

private noncomputable def pbsForkExtractBool (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {ι α β : Type} (y : F.Carrier d × F.Carrier d)
    (res : Option (ι × ((α × ForkingReduction.Outcome (List Bool)
      (F.Carrier d × CommitPair (F.Carrier d)) (BitString m) PbsSignatureWord) × β) ×
      ((α × ForkingReduction.Outcome (List Bool) (F.Carrier d × CommitPair (F.Carrier d))
        (BitString m) PbsSignatureWord) × β))) : Bool :=
  match res with
  | none => false
  | some (_, ((_, o₁), _), ((_, o₂), _)) =>
      decide (F.PbsOrWitnessRel d (F.pbsWordExtract d hm y o₁.commitment o₁.challenge
        o₁.response o₂.challenge o₂.response) y)

private theorem fork_isSome_le_extract (n : ℕ) (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (Qs Qro : ℕ) :
    (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
      Option.isSome true ≤
    (F.pbsIdealWitnessKeyGen d).bind (fun key =>
      (Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
          (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
        (pbsForkExtractBool d hm key.2)) true := by
  have hfork : Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (pbsForkEval (q := Qro + 1) d hm A) =
      (F.pbsIdealWitnessKeyGen d).bind fun key =>
        Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
          (pbsForkEval (q := Qro + 1) d hm A) := by
    simp only [Forking.fork, PMF.monad_bind_eq_bind, PMF.bind_bind]
  rw [hfork, PMF.map_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun key hkey => ?_
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun result hresult => ?_
  rcases result with _ | ⟨j, ⟨⟨_, o₁⟩, _⟩, ⟨⟨_, o₂⟩, _⟩⟩
  · simp [pbsForkExtractBool]
  · obtain ⟨s, hs, hpt, hne, hv₁, hv₂⟩ := ForkingReduction.exists_of_mem_support_fork
      (first := FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (FiatShamir.signer (F.pbsHashPointEmbedding d))
      (fun s => FiatShamir.check (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) s.1)
      (fun _ => FiatShamir.rejectsProgrammed (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) _)
      (fun (y, coins, _) => A.forge y coins) (fun (_, _, trs) => trs) hresult
    simp only [FiatShamir.coins] at hs
    supp_cases hs
    have ht : o₁.commitment = o₂.commitment :=
      congrArg Prod.snd ((F.pbsHashPointEmbedding d).injective hpt)
    have hw := (F.pbsWordSigma_specialSoundness d hm).specialSoundOn
      (F.pbsIdealWitnessKeyGen d) key hkey o₁.commitment o₁.challenge o₁.response o₂.challenge
      o₂.response hne hv₁ (by rwa [ht])
    simp [pbsForkExtractBool, hw]

/-- Embed the discrete-logarithm challenge exponent `α` into `pk` (`coin = false`) or `z`
(`coin = true`), pairing it with the auxiliary exponent `β`. -/
private def pbsEmbedKeyPair (d : F.Desc) (coin : Bool) (α β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d :=
  if coin then (β • F.generator d, α • F.generator d)
  else (α • F.generator d, β • F.generator d)

section ReplayLaw

private noncomputable def pbsIdealTwoPassGame (d : F.Desc)
    (pairFromKey : List Bool → Bool → ProbComp (List Bool)) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let coin ← PMF.uniformOfFintype Bool
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let y := pbsEmbedKeyPair d coin α β
  let guess ← ProbComp.eval (pairFromKey
    (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)
  return decide ((ofBits guess : ZMod (F.order d)) = α)

private theorem fork_isSome_le_sum_pbsForkBranchPMF (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (Qs Qro : ℕ) :
    (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
      Option.isSome true ≤
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (pbsForkBranchPMF d hm n false A Qs Qro (x • F.generator d, α • F.generator d)).map
          fun g => decide (g = .inl x)) true +
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (pbsForkBranchPMF d hm n true A Qs Qro (x • F.generator d, α • F.generator d)).map
          fun g => decide (g = .inr α)) true := by
  refine (fork_isSome_le_extract n d hm A Qs Qro).trans ?_
  unfold pbsForkBranchPMF
  simp only [pbsIdealWitnessKeyGen, Probability.Forking.fork, Probability.Forking.onTapes,
    FiatShamir.coins]
  simp only [pmf_norm, PMF.bind_apply, PMF.pure_apply]
  iterate 6 simp_rw [← tsum_add, ← mul_add]
  refine tsum_le_tsum fun x => mul_le_mul' le_rfl (tsum_le_tsum fun α => mul_le_mul' le_rfl
    (tsum_le_tsum fun coins => mul_le_mul' le_rfl (tsum_le_tsum fun trs => mul_le_mul' le_rfl
      (tsum_le_tsum fun ans => mul_le_mul' le_rfl
        (tsum_le_tsum fun ans' => mul_le_mul' le_rfl ?_)))))
  have hp := pbsFork_pointwise_le d hm A x α coins (List.ofFn trs) ans ans'
  unfold pbsForkOutcomeExtract pbsForkOutcomeBranch at hp
  simp only [pbsForkExtractBool, eq_comm (a := true)]
  cases h1 : (pbsForkEval (q := Qro + 1) d hm A
      ((x • F.generator d, α • F.generator d), coins, List.ofFn trs) ans).1 with
  | none => simp
  | some j =>
    by_cases h2 : (pbsForkEval (q := Qro + 1) d hm A
        ((x • F.generator d, α • F.generator d), coins, List.ofFn trs)
        (Forking.splice j ans ans')).1 = some j ∧ ans j ≠ ans' j
    · simpa [h1, h2, forkOutcome] using hp
    · simp [h2]

section TwoPassBinders

variable (n clock q Qs m : ℕ) (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
variable (forge : F.Carrier d × F.Carrier d → List Bool →
  OracleComp (ForgerSpec (List Bool) (List Bool)
    ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
    (List Bool × ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord)))
variable (pass : List Bool → List Bool → PbsForkBanks → ProbComp (ℕ × List Bool × PbsSignatureWord))
variable (pairFromKey : List Bool → Bool → ProbComp (List Bool))
variable (hpair : ∀ pkz coin, pairFromKey pkz coin = do
  let tape ← BitString.sampleList clock
  let transcripts ← OracleComp.replicate (Qs + q) (pbsSampledTranscript F n d pkz m)
  let answers ← OracleComp.replicate (q + 1) (BitString.sampleList m)
  let answers' ← OracleComp.replicate (q + 1) (BitString.sampleList m)
  let first ← pass pkz tape ⟨transcripts, answers⟩
  let second ← pass pkz tape
    ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩
  return F.pbsForkOutput d coin answers answers' first second)
variable (hpass : ∀ (y : F.Carrier d × F.Carrier d) (tape : List Bool), tape.length = clock →
  ∀ (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord)),
    Qs + q ≤ trs.length →
    ∀ (answers : Fin (q + 1) → BitString m) (default : BitString m),
      ProbComp.eval (pass (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) tape
          ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩) =
        PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (q + 1)
          (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
            ⟨List Bool, BitString.uniformList clock, forge⟩)
          (y, tape, trs) answers)))
include n clock q Qs m d hm forge pass pairFromKey hpair hpass

private theorem map_eval_twoPassPairFromKey (y : F.Carrier d × F.Carrier d) (coin : Bool) :
    (ProbComp.eval (pairFromKey (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)).map
        (pbsTaggedGuess d coin) =
      pbsForkBranchPMF d hm n coin ⟨List Bool, BitString.uniformList clock, forge⟩ Qs q y := by
  rw [hpair]
  unfold pbsForkBranchPMF
  simp only [BitString.eval_sampleList, ProbComp.eval_replicate_sampleList,
    eval_replicate_pbsSampledTranscript n d hm, pmf_norm,
    Probability.Forking.fork, Probability.Forking.onTapes, FiatShamir.coins]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
  have hcoins : tape.length = clock := BitString.length_of_mem_support_uniformList htape
  refine congrArg _ (funext fun transcripts =>
    congrArg _ (funext fun answers => congrArg _ (funext fun answers' => ?_)))
  have hlen : Qs + q ≤ (List.ofFn transcripts).length := by simp
  rw [hpass y tape hcoins (List.ofFn transcripts) hlen answers (Classical.arbitrary _),
    PMF.pure_bind, take_append_drop_forkRunWords,
    hpass y tape hcoins (List.ofFn transcripts) hlen _ (Classical.arbitrary _), PMF.pure_bind]
  congr 1
  have hfork := pbsForkOutput_eq_fork d hm coin
    ⟨List Bool, BitString.uniformList clock, forge⟩ (y, tape, List.ofFn transcripts)
    answers answers'
  unfold pbsForkOutcomeBranch at hfork
  rw [hfork]
  cases (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
      (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
        ⟨List Bool, BitString.uniformList clock, forge⟩)
      (y, tape, List.ofFn transcripts) answers).1 with
  | none => rfl
  | some j =>
    by_cases h :
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
            (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
              ⟨List Bool, BitString.uniformList clock, forge⟩)
            (y, tape, List.ofFn transcripts)
            (Forking.splice j answers answers')).1 = some j ∧
          answers j ≠ answers' j <;>
      simp [h, forkOutcome]

private theorem pbsIdealTwoPassGame_branch (coin : Bool) :
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (ProbComp.eval (pairFromKey
          (encPbsKeyPairWord
            (F.encode d (pbsEmbedKeyPair d coin α β).1,
              F.encode d (pbsEmbedKeyPair d coin α β).2)) coin)).map fun g =>
          decide ((ofBits g : ZMod (F.order d)) = α)) =
    if coin then
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (pbsForkBranchPMF d hm n true ⟨List Bool, BitString.uniformList clock, forge⟩
            Qs q (x • F.generator d, α • F.generator d)).map fun g => decide (g = .inr α)
    else
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (pbsForkBranchPMF d hm n false ⟨List Bool, BitString.uniformList clock, forge⟩
            Qs q (x • F.generator d, α • F.generator d)).map fun g => decide (g = .inl x) := by
  cases coin
  · simp only [pbsEmbedKeyPair, Bool.false_eq_true, ↓reduceIte]
    pmf_swap with x α
    have hmap := map_eval_twoPassPairFromKey n clock q Qs m d hm forge pass pairFromKey hpair
      hpass (x • F.generator d, α • F.generator d) false
    rw [← hmap, PMF.map_comp]
    simp [pbsTaggedGuess, Function.comp_def]
  · simp only [pbsEmbedKeyPair, ↓reduceIte]
    pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod (F.order d)))
    pmf_swap with x α
    have hmap := map_eval_twoPassPairFromKey n clock q Qs m d hm forge pass pairFromKey hpair
      hpass (x • F.generator d, α • F.generator d) true
    rw [← hmap, PMF.map_comp]
    simp [pbsTaggedGuess, Function.comp_def]

private theorem fork_twoPass_le_two_mul_ideal :
    (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm)
          ⟨List Bool, BitString.uniformList clock, forge⟩ (Qs + q) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
          ⟨List Bool, BitString.uniformList clock, forge⟩))).map
      Option.isSome true ≤
      2 * (pbsIdealTwoPassGame d pairFromKey true) := by
  have hideal : pbsIdealTwoPassGame d pairFromKey true =
      (2 : ℝ≥0∞)⁻¹ * (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (pbsForkBranchPMF d hm n false ⟨List Bool, BitString.uniformList clock, forge⟩
            Qs q (x • F.generator d, α • F.generator d)).map
            fun g => decide (g = .inl x)) true +
      (2 : ℝ≥0∞)⁻¹ * (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (pbsForkBranchPMF d hm n true ⟨List Bool, BitString.uniformList clock, forge⟩
            Qs q (x • F.generator d, α • F.generator d)).map
            fun g => decide (g = .inr α)) true := by
    simp only [pbsIdealTwoPassGame, pmf_norm]
    pmf_hoist (PMF.uniformOfFintype Bool)
    rw [PMF.bind_apply]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
    have hfl := congrArg (· true)
      (pbsIdealTwoPassGame_branch n clock q Qs m d hm forge pass pairFromKey hpair hpass false)
    have htr := congrArg (· true)
      (pbsIdealTwoPassGame_branch n clock q Qs m d hm forge pass pairFromKey hpair hpass true)
    simp only [Bool.false_eq_true, ↓reduceIte, ← PMF.bind_pure_comp,
      Function.comp_def] at hfl htr ⊢
    rw [hfl, htr]
  rw [hideal, ← mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact fork_isSome_le_sum_pbsForkBranchPMF n d hm
    ⟨List Bool, BitString.uniformList clock, forge⟩ Qs q

end TwoPassBinders

end ReplayLaw

/-- Concrete word-ROM EUF-CMA bound for `pbsWordROMScheme` targeting the strict-PPT simulator
`pbsSampledSimulate` and an arbitrary upper bound `succ ≠ ⊤` on the fork probability of
`FiatShamir.forkingProgram`. -/
theorem succProbability_eufCmaGame_pbsWordROMScheme_sampled_le (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) {succ : ℝ≥0∞} (hsucc : succ ≠ ⊤)
    (hfork : (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
      Option.isSome true ≤ succ) :
    (Game.succProbability (eufCmaGame (F.pbsWordROMScheme d hm) A) : ℝ) ≤
      Qs * (Qs + Qro) / F.order d + (Qs + Qro) * (3 / 2 ^ n) + (Qro + 1) / 2 ^ m +
        √((Qro + 1) * succ.toReal) := by
  have hq : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  have h := succProbability_eufCmaGame_le_fork_of_closeTo (P := F.pbsWordSigma d hm)
    (δ := (F.order d : ℝ≥0)⁻¹) (δsim := 3 / 2 ^ n) (F.pbsHashPointEmbedding d)
    (fun _ hkey => F.mem_support_pbsIdealWitnessKeyGen d hkey)
    (F.pbsWordSigma_specialHVZK d hm)
    (fun key _ => closeTo_simulateConversation_pbsSampledSimulate F n d hm key.2)
    (fun key _ t => by
      rw [ENNReal.coe_inv hq, ENNReal.coe_natCast]
      exact F.pbsWordSigma_commit_map_fst_le d hm key.1 key.2 t)
    A hA hsucc hfork
  simpa [pbsWordROMScheme, div_eq_mul_inv] using h

/-- Generic two-pass coin-flipped forking bound for `pbsWordROMScheme`: any `Forger` backed by a
native two-pass `pass` and coin-flipped `adv` reduces its `pbsWordROMScheme` EUF-CMA success
probability to `F.discreteLogGame (fun _ => PMF.pure d) (fun _ input => adv input) n`. -/
theorem succProbability_eufCmaGame_pbsWordROMScheme_twoPass_le (F : PrimeOrderGroupFamily)
    (n clock q Qs m : ℕ) (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (forge : F.Carrier d × F.Carrier d → List Bool →
      OracleComp (ForgerSpec (List Bool) (List Bool)
        ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
        (List Bool × ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord)))
    (hA : (⟨List Bool, BitString.uniformList clock, forge⟩ :
      Forger (F.Carrier d × F.Carrier d) (List Bool)
        ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool)
        (BitString m)).CallBounded Qs q)
    (pass : List Bool → List Bool → PbsForkBanks → ProbComp (ℕ × List Bool × PbsSignatureWord))
    (pairFromKey : List Bool → Bool → ProbComp (List Bool))
    (hpair : ∀ pkz coin, pairFromKey pkz coin = do
      let tape ← BitString.sampleList clock
      let transcripts ← OracleComp.replicate (Qs + q) (pbsSampledTranscript F n d pkz m)
      let answers ← OracleComp.replicate (q + 1) (BitString.sampleList m)
      let answers' ← OracleComp.replicate (q + 1) (BitString.sampleList m)
      let first ← pass pkz tape ⟨transcripts, answers⟩
      let second ← pass pkz tape
        ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩
      return F.pbsForkOutput d coin answers answers' first second)
    (adv : F.Desc × List Bool → ProbComp (List Bool))
    (hadv : ∀ uWord, adv (d, uWord) = do
      let coinWord ← BitString.sampleList 1
      let coin := coinWord == [true]
      let β ← F.sampleExp n d
      let vWord := F.smul (d, β, F.encode d (F.generator d))
      let pkz := if coin then encPbsKeyPairWord (vWord, uWord) else encPbsKeyPairWord (uWord, vWord)
      pairFromKey pkz coin)
    (hpass : ∀ (y : F.Carrier d × F.Carrier d) (tape : List Bool), tape.length = clock →
      ∀ (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord)),
        Qs + q ≤ trs.length →
        ∀ (answers : Fin (q + 1) → BitString m) (default : BitString m),
          ProbComp.eval (pass (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) tape
              ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩) =
            PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (q + 1)
              (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
                ⟨List Bool, BitString.uniformList clock, forge⟩)
              (y, tape, trs) answers))) :
    (Game.succProbability (eufCmaGame (F.pbsWordROMScheme d hm)
        ⟨List Bool, BitString.uniformList clock, forge⟩) : ℝ) ≤
      Qs * (Qs + q) / F.order d + (Qs + q) * (3 / 2 ^ n) + (q + 1) / 2 ^ m +
        √((q + 1) * (2 * Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d)
          (fun _ input => adv input) n) + 2 / 2 ^ n)) := by
  have hforgery := F.succProbability_eufCmaGame_pbsWordROMScheme_sampled_le n d hm
    ⟨List Bool, BitString.uniformList clock, forge⟩ hA
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (PMF.apply_ne_top _ _))
    (fork_twoPass_le_two_mul_ideal n clock q Qs m d hm forge pass pairFromKey hpair hpass)
  have hdlog_eq : F.discreteLogGame (fun _ => PMF.pure d) (fun _ input => adv input) n =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype Bool).bind fun coin =>
          ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun β =>
            (ProbComp.eval (pairFromKey (encPbsKeyPairWord
              (F.encode d (pbsEmbedKeyPair d coin α β).1,
                F.encode d (pbsEmbedKeyPair d coin α β).2)) coin)).map fun guess =>
              decide ((ofBits guess : ZMod (F.order d)) = α) := by
    simp only [discreteLogGame, hadv, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, ProbComp.eval_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun α => ?_)
    rw [← eval_sampleList_one_eq_bool, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun coinWord => ?_)
    simp only [Function.comp_def, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun β => ?_)
    cases coinWord == [true] <;>
      simp only [pbsEmbedKeyPair, Bool.false_eq_true, ite_false, ite_true, F.smul_encode,
        ← PMF.bind_pure_comp] <;> rfl
  have hclose : CloseTo (pbsIdealTwoPassGame d pairFromKey)
      (F.discreteLogGame (fun _ => PMF.pure d) (fun _ input => adv input) n)
      (1 / 2 ^ n : ℝ≥0) := by
    rw [pbsIdealTwoPassGame, hdlog_eq]
    peel_binds _ _
    exact (F.closeTo_uniform_sampleExp n d).bind_left _
  have hdl := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hdl2 : (2 * pbsIdealTwoPassGame d pairFromKey true).toReal ≤
      2 * (Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d)
        (fun _ input => adv input) n) : ℝ) + 2 / 2 ^ n := by
    simp only [discreteLogGame] at hdl ⊢
    rw [← Game.coe_succProbability_ennreal]
    ennreal_to_real
    have h2 : (2 : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) = 2 / 2 ^ n := by simp [div_eq_mul_inv]
    linarith
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdl2 (by positivity : 0 ≤ (q + 1 : ℝ)))
  linarith

/-- Concrete single-parameter reduction bound from `wordEufCmaGame` on
`pbsStaticInfoNativeROMScheme` to `F.discreteLogGame` via `pbsForkingAdversary`. -/
private theorem succProbability_wordEufCmaGame_pbsStaticInfo_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) (n : ℕ)
    (hwq : 2 ^ width n ≤ F.order (description n))
    (hcall : (savedCoinForger machine (encBitString (width n)) c e keyC keyD n).CallBounded
      (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n))
    (hclose : CloseTo
      (wordEufCmaGame (encBitString (width n))
        (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n))
      (eufCmaGame (F.pbsWordROMScheme (description n) hwq)
        (pbsSavedForger machine c e keyC keyD width (description n) n))
      (((3 * savedCoinBudget c e keyC keyD n + 2 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) :
    (Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n)) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) * (3 / 2 ^ n) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          (2 * Game.succProbability (F.discreteLogGame (fun k => PMF.pure (description k))
            (F.pbsForkingAdversary machine c e keyC keyD width) n) + 2 / 2 ^ n)) +
        (3 * savedCoinBudget c e keyC keyD n + 2) / 2 ^ n := by
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hforgery := succProbability_eufCmaGame_pbsWordROMScheme_twoPass_le F n
    (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)
    (savedCoinBudget c e keyC keyD n) (width n) (description n) hwq
    (pbsSavedForger machine c e keyC keyD width (description n) n).forge
    (F.callBounded_pbsDecodedForger (description n) hcall)
    (fun pkz tape banks =>
      pbsForkPass F machine c e keyC keyD (description n) ⟨n, pkz, tape, banks⟩)
    (fun pkz coin => F.pbsForkPairFromKey machine c e keyC keyD width n (description n) pkz coin)
    (fun _ _ => rfl)
    (F.pbsForkingAdversary machine c e keyC keyD width n)
    (fun _ => rfl)
    (fun y tape _ trs htrs answers default =>
      eval_pbsForkPass F machine c e keyC keyD n (description n) hwq y tape trs (by omega) answers
        default)
  have hq : (savedCoinBudget c e keyC keyD n *
      (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) : ℝ) /
        F.order (description n) ≤
      savedCoinBudget c e keyC keyD n *
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hwq)
  have hdelta : ((((3 * savedCoinBudget c e keyC keyD n + 2 : ℕ) : ℝ≥0) *
      (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) =
      (3 * savedCoinBudget c e keyC keyD n + 2) / 2 ^ n := by
    push_cast; ring
  rw [hdelta] at hworld
  change (Game.succProbability (eufCmaGame (F.pbsWordROMScheme (description n) hwq)
    (pbsSavedForger machine c e keyC keyD width (description n) n)) : ℝ) ≤ _ at hforgery
  simp only [discreteLogGame] at hforgery ⊢
  linarith

/-- Unblinded static-info `ROMSignature.EUFCMA` step for the fixed-tag signature scheme
`pbsStaticInfoNativeROMScheme` under `F.DiscreteLog`, not interactive blind-signature one-more
unforgeability (OMUF; left open under `#5293`).

Proved as an intermediate step after Abe–Okamoto (CRYPTO 2000), [BonehShoup2023], Section 19.6,
and [BellareNeven2006], Lemma 1: flipping a coin to embed the discrete-logarithm challenge into
either `pk` or the shared public tag `z` reduces any native oracle-PPT EUF-CMA forger on
`pbsStaticInfoNativeROMScheme` to the strict-PPT solver `pbsForkingAdversary`. Unlike interactive
OMUF in Abe–Okamoto (CRYPTO 2000) (whose concurrent poly-many variant is strictly stronger and
broken under plain `DiscreteLog` by ROS attacks), signing queries here are unblinded on a single
static tag `z`. -/
theorem DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.pbsStaticInfoNativeROMScheme n (description n) (width n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme description hdescription width hwq
      hprogram
  have hadversary := F.isPPTOn_pbsForkingAdversary machine c e keyC keyD hwidth
  have hbreak := hDL _ hadversary
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound := fun n =>
    let ⟨hcall, hclose⟩ := hgame n
    succProbability_wordEufCmaGame_pbsStaticInfo_le machine c e keyC keyD description width
      program n (hwq n) hcall hclose
  negligible using hbound

end Law

/-! ### Constant-group EUF-CMA boundary refutation -/

/-- Hash query issued by `pbsConstGroupForger` on tag word `z` for the empty message. -/
private def constGroupQuery (d₀ : F.Desc) (z : List Bool) : List Bool :=
  encPbsHashInput (F.pbsSignerCommitWord d₀ z ⟨[], [], []⟩, z, [])

/-- Forged signature constructed from the recovered secret key and random-oracle answer `eps`. -/
private def constGroupSig (d₀ : F.Desc) (pk : List Bool) (eps : List Bool) : PbsSignatureWord :=
  let resp := F.pbsSignerRespondWord d₀ (F.findExpAux d₀ pk (F.order d₀ - 1)) eps ⟨[], [], []⟩
  ⟨resp.r, resp.c, resp.s, resp.d⟩

/-- Explicit 1-query fixed-group key-exhaustion word forger for `pbsStaticInfoNativeROMScheme`. -/
@[expose] noncomputable def pbsConstGroupForger (d₀ : F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pkz : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let k := F.findExpAux d₀ pk (F.order d₀ - 1)
  let scW : PbsSignerCoinsWord := ⟨[], [], []⟩
  let cmW := F.pbsSignerCommitWord d₀ z scW
  let eps ← List.take (width n) <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
      (true, encPbsHashInput (cmW, z, []))
  let resp := F.pbsSignerRespondWord d₀ k eps scW
  return ([], encPbsSignatureWord ⟨resp.r, resp.c, resp.s, resp.d⟩)

/-- `pbsConstGroupForger` is uniform strict oracle PPT for poly-time `width`. -/
theorem isOraclePPT_pbsConstGroupForger (d₀ : F.Desc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (pbsConstGroupForger F d₀ width) := by
  have _ := F.computableInPolyTime_findExpAux (F.order d₀ - 1)
  realize_ppt [pbsConstGroupForger]

private theorem constGroupForger_verify (d₀ : F.Desc) (x α : ZMod (F.order d₀)) (w : ℕ)
    (eps : BitString w) :
    F.pbsReconCommitWord d₀ (F.encode d₀ (x • F.generator d₀)) (F.encode d₀ (α • F.generator d₀))
        (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps)) =
      F.pbsSignerCommitWord d₀ (F.encode d₀ (α • F.generator d₀)) ⟨[], [], []⟩ ∧
    F.pbsVerifyWord d₀
        (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps))
        (List.ofFn eps) = true := by
  set pk := F.encode d₀ (x • F.generator d₀)
  set z := F.encode d₀ (α • F.generator d₀)
  set i₀ := F.findExpAux d₀ pk (F.order d₀ - 1)
  have hsk : (ofBits i₀ : ZMod (F.order d₀)) • F.generator d₀ = x • F.generator d₀ := by
    rw [F.ofBits_findExpAux_eq d₀ x (F.order d₀ - 1) (Nat.le_sub_one_of_lt (ZMod.val_lt x))]
  -- Specialize honest session verification to zero signer and blinding coins.
  have h0 := F.pbsVerifyWord_unblind_honest d₀ i₀ (x • F.generator d₀) (α • F.generator d₀)
    hsk ⟨[], [], []⟩ ⟨[], [], [], []⟩ (List.ofFn eps)
  have hbc0 : F.pbsBlindCommitWord d₀ pk z (F.pbsSignerCommitWord d₀ z ⟨[], [], []⟩)
      ⟨[], [], [], []⟩ = F.pbsSignerCommitWord d₀ z ⟨[], [], []⟩ := by
    rw [F.pbsSignerCommitWord_encode, F.pbsBlindCommitWord_encode]
    congr 1
    ext <;> simp [blindCommit, decodePbsBlindingCoins, ofBits]
  have hresp0 : F.pbsSignerRespondWord d₀ i₀
      (F.pbsBlindChallengeWord d₀ (List.ofFn eps) ⟨[], [], [], []⟩) ⟨[], [], []⟩ =
      F.pbsSignerRespondWord d₀ i₀ (List.ofFn eps) ⟨[], [], []⟩ := by
    have hc : ofBits (F.pbsBlindChallengeWord d₀ (List.ofFn eps) ⟨[], [], [], []⟩) =
        ofBits (List.ofFn eps) % F.order d₀ := by
      simp [pbsBlindChallengeWord, ofBits]
    simp [pbsSignerRespondWord, hc, Nat.add_mod]
  have hunb : ∀ r : PbsSignerRespWord, F.pbsUnblindWord d₀ r ⟨[], [], [], []⟩ =
      ⟨(ofBits r.r % F.order d₀).bits, (ofBits r.c % F.order d₀).bits,
        (ofBits r.s % F.order d₀).bits, (ofBits r.d % F.order d₀).bits⟩ := fun r => by
    have h0b : ofBits ([] : List Bool) = 0 := rfl
    ext <;> simp [pbsUnblindWord, h0b]
  have hsig : constGroupSig F d₀ pk (List.ofFn eps) =
      F.pbsUnblindWord d₀ (F.pbsSignerRespondWord d₀ i₀
        (F.pbsBlindChallengeWord d₀ (List.ofFn eps) ⟨[], [], [], []⟩) ⟨[], [], []⟩)
        ⟨[], [], [], []⟩ := by
    rw [hresp0, hunb]
    simp [constGroupSig, i₀, pbsSignerRespondWord]
  exact ⟨hsig.symm ▸ (h0.1.trans hbc0), hsig.symm ▸ h0.2⟩

private theorem constGroupForger_route (d₀ : F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (x α : ZMod (F.order d₀)) :
    routeWordProgram (encBitString (width n))
        (pbsConstGroupForger F d₀ width n
          (encPbsKeyPairWord (F.encode d₀ (x • F.generator d₀),
            F.encode d₀ (α • F.generator d₀)))) =
      liftOracleForger
        ((fun eps =>
            ([], encPbsSignatureWord
              (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps)))) <$>
          OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool)
            (BitString (width n)))
            (.inr (constGroupQuery F d₀ (F.encode d₀ (α • F.generator d₀))))) := by
  unfold pbsConstGroupForger
  rw [Decoder.decode_enc (Decoder.bits.pair Decoder.bits) _]
  simp only [routeWordProgram, liftOracleForger, wordQuery, ProbOracleComp.query]
  simp only [OracleComp.interpret_map, OracleComp.interpret_query, bind_pure_comp, Functor.map_map]
  refine congrArg
    (· <$> OracleComp.query (Sum.inr (Sum.inr
      (constGroupQuery F d₀ (F.encode d₀ (α • F.generator d₀)))))) (funext fun eps => ?_)
  have hlen : List.take (width n) (List.ofFn eps) = List.ofFn eps :=
    List.take_of_length_le (by rw [List.length_ofFn])
  simp [constGroupSig, hlen]

/-- On fixed group `d₀`, `pbsConstGroupForger` wins `wordEufCmaGame` with probability `1`. -/
theorem wordEufCmaGame_pbsConstGroupForger_eq_true (d₀ : F.Desc) (width : ℕ → ℕ) (n : ℕ) :
    wordEufCmaGame (encBitString (width n)) (F.pbsStaticInfoNativeROMScheme n d₀ (width n))
      (pbsConstGroupForger F d₀ width n) = PMF.pure true := by
  simp only [wordEufCmaGame, worldGame, pbsStaticInfoNativeROMScheme, PMF.monad_bind_eq_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  unfold pbsStaticInfoEncodedROMScheme pbsStaticInfoKeyGen at hkeys
  simp only [ProbComp.eval_bind, eval_schnorrSigKeyGen, ProbComp.eval_pure] at hkeys
  supp_cases hkeys with ⟨_, ⟨x, -, rfl⟩, _, ⟨α, -, rfl⟩, rfl⟩
  set pk := F.encode d₀ (x • F.generator d₀)
  set z := F.encode d₀ (α • F.generator d₀)
  set q := constGroupQuery F d₀ z
  set sigOf : BitString (width n) → PbsSignatureWord :=
    fun eps => constGroupSig F d₀ pk (List.ofFn eps)
  -- Execute the single fresh random-oracle query against the empty cache.
  have hrun : ProbOracleComp.runWith
      (forgerWorldImpl (F.pbsStaticInfoEncodedROMScheme d₀ (width n)
          (ProbComp.eval (F.pbsStaticInfoKeyGen n d₀))
          ((ProbComp.eval (F.pbsSampleSignerCoins n d₀)).map fun sc =>
            (ofBits sc.u, ofBits sc.s, ofBits sc.d)))
        (encPbsKeyPairWord (F.encScalar d₀ x, z)))
      (runLoggedForger (liftOracleForger
        ((fun eps => (([] : List Bool), encPbsSignatureWord (sigOf eps))) <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (width n))) (.inr q)))) [] =
      (PMF.uniformOfFintype (BitString (width n))).map fun eps =>
        ((([], encPbsSignatureWord (sigOf eps)), []), [(q, eps)]) := by
    unfold runLoggedForger liftOracleForger forgerWorldImpl
    simp only [OracleComp.interpret_map, OracleComp.interpret_query]
    change ((oracle (BitString (width n)) q).run []).map
        (fun p => ((([], encPbsSignatureWord (sigOf p.1)), []), p.2)) = _
    rw [run_oracle_of_lookup_eq_none rfl]
    simp only [PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    rfl
  -- Replay verification hits the cached query `q` and accepts with probability `1`.
  rw [eval_world_worldRealize, constGroupForger_route, hrun, PMF.monad_bind_eq_bind, PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ _ fun eps _ => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hrecon, hver⟩ := constGroupForger_verify F d₀ x α (width n) eps
  simp only [Function.comp_def, pbsStaticInfoEncodedROMScheme, Decoder.decode_enc]
  rw [hrecon]
  simp only [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map, pmf_norm]
  simp only [List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true]
  change ((oracle (BitString (width n)) q).run [(q, eps)]).bind (fun p =>
      PMF.pure (F.pbsVerifyWord d₀ (sigOf eps) (List.ofFn p.1))) = PMF.pure true
  rw [run_oracle_of_lookup_eq_some (c := eps) (by simp [List.lookup]), PMF.pure_bind]
  simpa only [sigOf] using congrArg PMF.pure hver

/-- **Necessity of an asymptotic group family for EUF-CMA**: over any fixed constant group
description `d₀`, `pbsStaticInfoNativeROMScheme` fails `ROMSignature.EUFCMA`. -/
theorem not_eufCma_pbsStaticInfo_const_group (d₀ : F.Desc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ¬ ROMSignature.EUFCMA (fun n => encBitString (width n))
        (fun n => F.pbsStaticInfoNativeROMScheme n d₀ (width n)) := by
  intro heuf
  apply not_negligible_const one_ne_zero
  refine (heuf.negligible (pbsConstGroupForger F d₀ width)
    (isOraclePPT_pbsConstGroupForger F d₀ hwidth)).congr fun n => ?_
  simp [wordEufCmaGame_pbsConstGroupForger_eq_true, Game.succProbability]

end Cslib.Crypto.PrimeOrderGroupFamily
