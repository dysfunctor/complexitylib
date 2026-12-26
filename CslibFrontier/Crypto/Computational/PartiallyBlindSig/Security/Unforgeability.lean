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
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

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
  asymptotic unblinded static-info ROM EUF-CMA step for
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoNativeROMScheme` under `F.DiscreteLog`
  (not interactive OMUF; `#5293`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_eufCma_pbsStaticInfo_const_group`: boundary
  refutation showing `ROMSignature.EUFCMA` fails over any fixed constant group description `d₀`.

## Implementation notes

The forking adversary `pbsForkingAdversary` immediately returns `[]` on the zero challenge
`F.encode d 0` and otherwise flips a single fair bit `coin` to embed its discrete-logarithm
challenge `u` into either the public key `pk` (`coin = false`) or the public tag `z`
(`coin = true`), sampling the complementary nonzero exponent `β ← F.sampleNonzeroExp n d`. When two
replayed `pbsForkPass` runs fork on the same random-oracle query with distinct challenges,
`pbsWordSigma_specialSoundness` guarantees at least one of the two OR-branches (`ω₁ ≠ ω₂` or
`δ₁ ≠ δ₂`) extracts a valid discrete logarithm, losing at most a factor of `2` in extraction
probability (`fork_twoPass_le_two_mul_ideal`) and transferring from uniform units to `ZMod q` via
`uniformOfFintype_units_bind_le_uniformOfFintype` without additional slack.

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
open Protocols.SigmaProtocol Protocols.SigmaProtocol.FiatShamir Protocols.ROMSignature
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
any replay machine `machine`. Short-circuits on `uWord == F.encode d 0` with `[]` (`0`) and
otherwise embeds `uWord` alongside a nonzero complementary exponent `β ← F.sampleNonzeroExp n d`. -/
noncomputable def pbsForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, uWord) := input
  if uWord == F.encode d 0 then
    return []
  else
    let coinWord ← BitString.sampleList 1
    let coin := coinWord == [true]
    let β ← F.sampleNonzeroExp n d
    let vWord := F.smul (d, β, F.encode d (F.generator d))
    let pkz := if coin then encPbsKeyPairWord (vWord, uWord) else encPbsKeyPairWord (uWord, vWord)
    F.pbsForkPairFromKey machine c e keyC keyD width n d pkz coin

attribute [local fun_prop] IsPPTOn.replicate PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp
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
  refine .ite_decide (.decide_and (.decide_ne (encB := encUnary) (by realize_ppt) (by realize_ppt))
      (.decide_and (.decide_eq' (encB := encUnary) (by realize_ppt) (by realize_ppt))
        (.decide_ne (encB := encBits) (by realize_ppt) (by realize_ppt))))
    (.ite (by realize_ppt)
      (.ite_decide (.decide_ne (encB := encNat) (by realize_ppt) (by realize_ppt))
        (by realize_ppt) (by realize_ppt))
      (.ite_decide (.decide_ne (encB := encNat) (by realize_ppt) (by realize_ppt))
        (by realize_ppt) (by realize_ppt)))
    (by realize_ppt)

/-- `pbsForkingAdversary` is uniform strict PPT whenever `width` is computable in polynomial
time. -/
theorem isPPTOn_pbsForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.pbsForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  have := computableInPolyTime_pbsForkOutput F
  have := isPPTOn_pbsSampledTranscript F
  have := isPPTOn_pbsForkPass F machine c e keyC keyD
  realize_ppt [pbsForkingAdversary, pbsForkPairFromKey]

end ForgingAdversary

/-! ### Adversary law and static-info ROM EUF-CMA reduction -/

section Law

variable {F}

/-- Evaluate `OracleComp.forkingAlgorithm` on the `pbsWordSigma` Fiat–Shamir forking program. -/
private noncomputable abbrev pbsForkEval {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (s : (F.Carrier d × F.Carrier d) × A.Coins ×
      List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers : Fin q → BitString m) :=
  OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) q
    (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A) s answers

private noncomputable def pbsBranchExtract (d : F.Desc) (coin : Bool)
    (sigW₁ sigW₂ : PbsSignatureWord) : ZMod (F.order d) :=
  let s₁ := F.decodePbsSignature d sigW₁
  let s₂ := F.decodePbsSignature d sigW₂
  if coin then
    if s₁.delta = s₂.delta then 0 else extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta
  else
    if s₁.omega = s₂.omega then 0 else extractDlog s₁.rho s₁.omega s₂.rho s₂.omega

private theorem pbsForkOutput_eq_fork {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (coin : Bool)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (y : F.Carrier d × F.Carrier d) (coins : A.Coins)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers answers' : Fin (q + 1) → BitString m) :
    (ofBits (F.pbsForkOutput d coin ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn)
        (forkRunWords (pbsForkEval d hm A (y, coins, trs) answers))
        (forkRunWords (pbsForkEval d hm A (y, coins, trs)
          (Forking.splice ((pbsForkEval d hm A (y, coins, trs) answers).1.getD 0)
            answers answers')))) : ZMod (F.order d)) =
      (Forking.onTapes (pbsForkEval d hm A) (y, coins, trs) answers answers').elim 0
        fun (_, ((_, o₁), _), ((_, o₂), _)) =>
          pbsBranchExtract d coin o₁.response o₂.response := by
  unfold Forking.onTapes
  rcases h₁ : pbsForkEval d hm A (y, coins, trs) answers with ⟨_ | j, ⟨_, o₁⟩, _⟩
  · simp [pbsForkOutput, forkRunWords, forkIndexCode, show ofBits [] = 0 from rfl]
  · rcases h₂ : pbsForkEval d hm A (y, coins, trs) (Forking.splice j answers answers')
        with ⟨idx₂, ⟨_, o₂⟩, _⟩
    by_cases h : idx₂ = some j ∧ answers j ≠ answers' j
    · rcases h with ⟨rfl, hne⟩
      cases coin <;>
        simp +contextual [pbsForkOutput, forkRunWords, forkIndexCode, List.getD_eq_getElem?_getD,
          -List.ofFn_succ, Nat.le_of_lt_succ j.isLt, h₂, hne, List.ofFn_injective.ne hne,
          pbsBranchExtract, decodePbsSignature, ← ZMod.natCast_eq_natCast_iff',
          apply_ite (Nat.cast : ℕ → ZMod _), apply_ite ofBits, ofBits_bits, extractNat_cast,
          extractDlog, show ofBits [] = 0 from rfl] <;> congr 1
    · cases idx₂ <;> simp_all [pbsForkOutput, forkRunWords, forkIndexCode, -not_and,
        List.getD_eq_getElem?_getD, -List.ofFn_succ, Nat.le_of_lt_succ j.isLt, Fin.val_inj,
        List.ofFn_injective.eq_iff, show ofBits [] = 0 from rfl]

private noncomputable def pbsForkBranchPMF (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (n : ℕ) (coin : Bool)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (Qs Qro : ℕ) (y : F.Carrier d × F.Carrier d) : PMF (ZMod (F.order d)) :=
  (Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) y)
    (pbsForkEval (q := Qro + 1) d hm A)).map fun result =>
      result.elim 0 fun (_, ((_, o₁), _), ((_, o₂), _)) =>
        pbsBranchExtract d coin o₁.response o₂.response

private noncomputable abbrev pbsSavedForger {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (d : F.Desc) (n : ℕ) :=
  F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)

/-- Embed the discrete-logarithm challenge exponent `α` into `pk` (`coin = false`) or `z`
(`coin = true`), pairing it with the auxiliary exponent `β`. -/
private def pbsEmbedKeyPair (d : F.Desc) (coin : Bool) (α β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d :=
  if coin then (β • F.generator d, α • F.generator d)
  else (α • F.generator d, β • F.generator d)

private def pbsEmbedWords (d : F.Desc) (coin : Bool) (α β : ZMod (F.order d)) : List Bool :=
  let y := pbsEmbedKeyPair d coin α β
  encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)

section ReplayLaw

private noncomputable def pbsIdealTwoPassGame (d : F.Desc)
    (pairFromKey : List Bool → Bool → ProbComp (List Bool)) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let coin ← PMF.uniformOfFintype Bool
  let β ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let guess ← ProbComp.eval (pairFromKey (pbsEmbedWords d coin α β) coin)
  return decide ((ofBits guess : ZMod (F.order d)) = (α : ZMod (F.order d)))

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
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind (fun x =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun α =>
        (pbsForkBranchPMF d hm n false A Qs Qro
          ((x : ZMod (F.order d)) • F.generator d, (α : ZMod (F.order d)) • F.generator d)).map
          fun g => decide (g = (x : ZMod (F.order d)))) true +
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind (fun x =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun α =>
        (pbsForkBranchPMF d hm n true A Qs Qro
          ((x : ZMod (F.order d)) • F.generator d, (α : ZMod (F.order d)) • F.generator d)).map
          fun g => decide (g = (α : ZMod (F.order d)))) true := by
  have hfk {α β γ : Type} (μ : PMF α) (g : α → PMF β) (a : β → (Fin (Qro + 1) → BitString m) →
      Option _ × γ) : Forking.fork (μ.bind g) a = μ.bind fun k => Forking.fork (g k) a :=
    by simp [Forking.fork, pmf_norm]
  simp only [pbsIdealWitnessKeyGen, hfk, pbsForkBranchPMF, pmf_norm, ← PMF.bind_pure_comp]
  refine PMF.bind_apply_le_add_on_support _ _ fun x _ => PMF.bind_apply_le_add_on_support _ _
    fun α _ => PMF.bind_apply_le_add_on_support _ _ fun result hresult => ?_
  rcases result with _ | ⟨j, ⟨⟨_, o₁⟩, _⟩, ⟨⟨_, o₂⟩, _⟩⟩
  · simp
  · obtain ⟨_, hs, hpt, hne, hv₁, hv₂⟩ := ForkingReduction.exists_of_mem_support_fork
      (first := FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro)
        ((x : ZMod (F.order d)) • F.generator d, (α : ZMod (F.order d)) • F.generator d))
      (signer _) (fun s => check _ (F.pbsWordSigma d hm) s.1) (fun _ => rejectsProgrammed _ _ _)
      (fun s => A.forge s.1 s.2.1) (fun s => s.2.2) hresult
    supp_cases hs [FiatShamir.coins]
    have hw := F.pbsWordSigma_specialSoundness d hm _ _ _ _ _ _ hne hv₁
      ((Prod.mk.inj ((F.pbsHashPointEmbedding d).injective hpt)).2 ▸ hv₂)
    simp only [Option.elim_some, pbsBranchExtract, pbsWordExtract] at hw ⊢
    obtain ⟨-, -, -, -, hω1⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₁
    obtain ⟨-, -, -, -, hω2⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₂
    have hδ (hω) (h) := (F.challengeEmbedding d hm).injective.ne hne
      (hω1.symm.trans ((congrArg₂ (· + ·) hω h).trans hω2))
    by_cases hω : (F.decodePbsSignature d o₁.response).omega =
        (F.decodePbsSignature d o₂.response).omega <;>
      simp_all [PbsOrWitnessRel, (F.smul_generator_injective d).eq_iff]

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

private theorem map_eval_twoPassPairFromKey (y : F.Carrier d × F.Carrier d) (coin : Bool)
    (t : ZMod (F.order d)) :
    ((ProbComp.eval (pairFromKey (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)).bind
        fun g => PMF.pure (decide ((ofBits g : ZMod (F.order d)) = t))) =
      (pbsForkBranchPMF d hm n coin ⟨List Bool, BitString.uniformList clock, forge⟩ Qs q y).map
        fun g => decide (g = t) := by
  rw [hpair]
  simp only [pbsForkBranchPMF, pmf_norm, BitString.eval_sampleList, Forking.fork,
    ProbComp.eval_replicate_sampleList, FiatShamir.coins]
  simp only [ProbComp.eval_replicate_iid, eval_pbsSampledTranscript F n d hm, PMF.iid_map, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun tape htape =>
    congrArg _ (funext fun trs => congrArg _ (funext fun ans => congrArg _ (funext fun ans' => ?_)))
  have hc := BitString.length_of_mem_support_uniformList htape
  rw [show (List.ofFn fun i => F.pbsTranscriptWords d (trs i)) = (List.ofFn trs).map
      (pbsTranscriptWords F d) by simp [Function.comp_def], hpass y tape hc _ (by simp) ans
      (Classical.arbitrary _), PMF.pure_bind, take_append_drop_forkRunWords,
    hpass y tape hc _ (by simp) _ (Classical.arbitrary _), PMF.pure_bind]
  exact congrArg (fun z => PMF.pure (decide (z = t))) (pbsForkOutput_eq_fork d hm coin
    ⟨List Bool, BitString.uniformList clock, forge⟩ y tape (List.ofFn trs) ans ans')

private theorem fork_twoPass_le_two_mul_ideal :
    (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm)
          ⟨List Bool, BitString.uniformList clock, forge⟩ (Qs + q) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
          ⟨List Bool, BitString.uniformList clock, forge⟩))).map
      Option.isSome true ≤
      2 * (pbsIdealTwoPassGame d pairFromKey true) := by
  refine (fork_isSome_le_sum_pbsForkBranchPMF n d hm _ Qs q).trans_eq ?_
  simp only [pbsIdealTwoPassGame, pbsEmbedWords, pmf_norm]
  conv_rhs =>
    rw [PMF.bind_comm (_ : PMF (ZMod (F.order d))ˣ) (PMF.uniformOfFintype Bool), PMF.bind_apply]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool,
      map_eval_twoPassPairFromKey n clock q Qs m d hm forge pass pairFromKey hpair hpass,
      pbsEmbedKeyPair, Bool.false_eq_true, ↓reduceIte, mul_add, ← mul_assoc, one_mul,
      ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num)]
  rw [PMF.bind_comm (_ : PMF (ZMod (F.order d))ˣ) _ fun _ _ =>
    (pbsForkBranchPMF d hm n true _ Qs q _).map _]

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
      (Qs + 2) * (Qs + Qro) / F.order d + (Qs + Qro) * (3 / 2 ^ n) + (Qro + 1) / 2 ^ m +
        √((Qro + 1) * succ.toReal) := by
  have hraw :=
    succProbability_eufCmaGame_le_fork_of_closeTo (P := F.pbsWordSigma d hm)
      (δ := (F.order d : ℝ≥0)⁻¹) (δsim := 2 / (F.order d : ℝ≥0) + 3 / 2 ^ n)
      (F.pbsHashPointEmbedding d)
      (fun _ hkey => F.mem_support_pbsIdealWitnessKeyGen d hkey)
      (F.pbsWordSigma_specialHVZK d hm)
      (fun key _ => closeTo_simulateConversation_pbsSampledSimulate F n d hm key.2)
      (fun key _ t => by
        rw [ENNReal.coe_inv (by exact_mod_cast (F.prime_order d).ne_zero), ENNReal.coe_natCast]
        exact F.pbsWordSigma_commit_map_fst_le d hm key.1 key.2 t)
      A hA hsucc hfork
  rw [pbsWordROMScheme]
  refine hraw.trans_eq ?_
  rw [show Fintype.card (BitString m) = 2 ^ m by simp [BitString]]
  push_cast
  ring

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
    (hadv : ∀ uWord, adv (d, uWord) =
      if uWord == F.encode d 0 then
        pure []
      else do
        let coinWord ← BitString.sampleList 1
        let coin := coinWord == [true]
        let β ← F.sampleNonzeroExp n d
        let vWord := F.smul (d, β, F.encode d (F.generator d))
        let pkz :=
          if coin then encPbsKeyPairWord (vWord, uWord) else encPbsKeyPairWord (uWord, vWord)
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
      (Qs + 2) * (Qs + q) / F.order d + (Qs + q) * (3 / 2 ^ n) + (q + 1) / 2 ^ m +
        √((q + 1) * (2 * Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d)
          (fun _ input => adv input) n) + 2 / 2 ^ n)) := by
  let f (α : ZMod (F.order d)) : Game := (adv (d, F.encode d (α • F.generator d))).eval.map fun g =>
    decide (ofBits g = (α : ZMod (F.order d)))
  have hclose : CloseTo (pbsIdealTwoPassGame d pairFromKey)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u => f u) (1 / 2 ^ n : ℝ≥0) := by
    simp only [pbsIdealTwoPassGame, f, hadv, pmf_norm]
    peel_binds α
    simp only [beq_eq_false_iff_ne.mpr
      ((F.encode_injective d).ne (smul_ne_zero α.ne_zero (F.generator_ne_zero d))),
      Bool.false_eq_true, ↓reduceIte, BitString.eval_sampleList, BitString.uniformList_succ,
      BitString.uniformList_zero, F.smul_encode, pmf_norm]
    peel_binds c
    have hstep := (F.closeTo_sampleNonzeroExp_units n d).symm.bind_left fun β =>
      (pairFromKey (pbsEmbedWords d c α β) c).eval.map fun g => decide (ofBits g = α.val)
    cases c <;> simpa [pbsEmbedWords, pbsEmbedKeyPair, pmf_norm, ← PMF.bind_pure_comp,
      Function.comp_def] using hstep
  refine (F.succProbability_eufCmaGame_pbsWordROMScheme_sampled_le n d hm _ hA
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
    ((fork_twoPass_le_two_mul_ideal n clock q Qs m d hm forge pass pairFromKey hpair hpass).trans
      (mul_le_mul' le_rfl (d := ((Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d)
        (fun _ input => adv input) n) + 1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) ?_))).trans_eq
    (congrArg _ (congrArg Real.sqrt (congrArg _ ?_)))
  · exact le_trans (by simpa only [PMF.toOuterMeasure_apply_singleton] using hclose {true}) <| by
      simpa only [ENNReal.coe_add, Game.coe_succProbability_ennreal, discreteLogGame, f, pmf_norm,
        ← PMF.bind_pure_comp] using add_le_add
        (PMF.uniformOfFintype_units_bind_le_uniformOfFintype f (by simp [f, hadv, ofBits])) le_rfl
  · rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_toReal]
    simp [mul_add, div_eq_mul_inv]

/-- Concrete single-parameter reduction bound from `wordEufCmaGame` on
`pbsStaticInfoNativeROMScheme` to `F.discreteLogGame` via `pbsForkingAdversary`. -/
private theorem succProbability_wordEufCmaGame_pbsStaticInfo_le
    {F : DecodablePrimeOrderGroupFamily} {k : ℕ} {Control : Type}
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
        (pbsSavedForger (F := F.toPrimeOrderGroupFamily) machine c e keyC keyD width
          (description n) n))
      (((3 * savedCoinBudget c e keyC keyD n + 2 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) :
    (Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n)) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 2) *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) * (3 / 2 ^ n) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          (2 * Game.succProbability (F.discreteLogGame (fun k => PMF.pure (description k))
            (F.pbsForkingAdversary machine c e keyC keyD width) n) + 2 / 2 ^ n)) +
        (3 * savedCoinBudget c e keyC keyD n + 2) / 2 ^ n := by
  set B := savedCoinBudget c e keyC keyD n
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hforgery := succProbability_eufCmaGame_pbsWordROMScheme_twoPass_le
    F.toPrimeOrderGroupFamily n B B B (width n)
    (description n) hwq
    (pbsSavedForger (F := F.toPrimeOrderGroupFamily) machine c e keyC keyD width
      (description n) n).forge
    (F.callBounded_pbsDecodedForger (description n) hcall)
    (fun pkz tape bk =>
      pbsForkPass F.toPrimeOrderGroupFamily machine c e keyC keyD (description n)
        ⟨n, pkz, tape, bk⟩)
    (fun pkz coin =>
      F.toPrimeOrderGroupFamily.pbsForkPairFromKey machine c e keyC keyD width n (description n)
        pkz coin)
    (fun _ _ => rfl) (F.pbsForkingAdversary machine c e keyC keyD width n) (fun _ => rfl)
    (fun y tape _ trs htrs answers default =>
      eval_pbsForkPass F.toPrimeOrderGroupFamily machine c e keyC keyD n (description n) hwq y tape
        trs (by omega) answers default)
  have hq : ((B + 2) * (B + B) : ℝ) / F.order (description n) ≤
      (B + 2) * (B + B) / 2 ^ width n :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hwq)
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_one_div] at hworld
  change (Game.succProbability (eufCmaGame (F.pbsWordROMScheme (description n) hwq)
    (pbsSavedForger (F := F.toPrimeOrderGroupFamily) machine c e keyC keyD width
      (description n) n)) : ℝ) ≤ _ at hforgery
  simp only [discreteLogGame] at hforgery ⊢
  linarith

/-- Unblinded static-info `ROMSignature.EUFCMA` step for the fixed-tag signature scheme
`pbsStaticInfoNativeROMScheme` under `F.DiscreteLog`, not interactive blind-signature one-more
unforgeability (OMUF; left open under `#5293`).

Proved as an intermediate step after Abe-Okamoto (CRYPTO 2000), [BonehShoup2023], Section 19.6,
and [BellareNeven2006], Lemma 1: flipping a coin to embed the discrete-logarithm challenge into
either `pk` or the shared public tag `z` reduces any native oracle-PPT EUF-CMA forger on
`pbsStaticInfoNativeROMScheme` to the strict-PPT solver `pbsForkingAdversary`. Unlike interactive
OMUF in Abe-Okamoto (CRYPTO 2000) (whose concurrent poly-many variant is strictly stronger and
broken under plain `DiscreteLog` by ROS attacks), signing queries here are unblinded on a single
static tag `z`. -/
theorem DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme {F : DecodablePrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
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
  have hbreak := hDL _ (F.isPPTOn_pbsForkingAdversary machine c e keyC keyD hwidth)
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  negligible using fun n =>
    succProbability_wordEufCmaGame_pbsStaticInfo_le machine c e keyC keyD description width
      program n (hwq n) (hgame n).1 (hgame n).2

end Law

/-! ### Constant-group EUF-CMA boundary refutation -/

/-- Hash query issued by `pbsConstGroupForger` on tag word `z` for the empty message. -/
private def constGroupQuery (d₀ : F.Desc) (z : List Bool) : List Bool :=
  encPbsHashInput (F.pbsSignerCommitWord d₀ z ⟨[true], [], []⟩, z, [])

/-- Forged signature constructed from the recovered secret key and random-oracle answer `eps`. -/
private def constGroupSig (d₀ : F.Desc) (pk : List Bool) (eps : List Bool) : PbsSignatureWord :=
  let resp := F.pbsSignerRespondWord d₀ (F.findExpAux d₀ pk (F.order d₀ - 1)) eps ⟨[true], [], []⟩
  ⟨resp.r, resp.c, resp.s, resp.d⟩

/-- Explicit 1-query fixed-group key-exhaustion word forger for `pbsStaticInfoNativeROMScheme`. -/
@[expose] noncomputable def pbsConstGroupForger (d₀ : F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pkz : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let k := F.findExpAux d₀ pk (F.order d₀ - 1)
  let scW : PbsSignerCoinsWord := ⟨[true], [], []⟩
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
      F.pbsSignerCommitWord d₀ (F.encode d₀ (α • F.generator d₀)) ⟨[true], [], []⟩ ∧
    F.pbsVerifyWord d₀ (F.encode d₀ (x • F.generator d₀))
        (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps))
        (List.ofFn eps) = true := by
  have : Fact (F.order d₀).Prime := ⟨F.prime_order d₀⟩
  have h1 : ofBits [true] = 1 := rfl
  have hfk : (ofBits (F.findExpAux d₀ (F.encode d₀ (x • F.generator d₀)) (F.order d₀ - 1)) :
      ZMod (F.order d₀)) = x :=
    F.ofBits_findExpAux_eq d₀ x (F.order d₀ - 1) (Nat.le_sub_one_of_lt (ZMod.val_lt x))
  have hv := viewValid_honest (F.generator d₀) (α • F.generator d₀) x
    (F.decodePbsSignerCoins d₀ ⟨[true], [], []⟩) (ofBits (List.ofFn eps))
  have hsig : F.decodePbsSignature d₀
      (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps)) =
      let r := signerRespond x (F.decodePbsSignerCoins d₀ ⟨[true], [], []⟩) (ofBits (List.ofFn eps))
      ⟨r.r, r.c, r.s, r.d⟩ := by
    have hr := F.decodePbsSignerResp_pbsSignerRespondWord d₀
      (F.findExpAux d₀ (F.encode d₀ (x • F.generator d₀)) (F.order d₀ - 1))
      (List.ofFn eps) ⟨[true], [], []⟩
    rw [hfk] at hr
    exact congrArg (fun r : SignerResp (F.order d₀) => (⟨r.r, r.c, r.s, r.d⟩ : Signature _)) hr
  have hrec : F.pbsReconCommitWord d₀ (F.encode d₀ (x • F.generator d₀))
      (F.encode d₀ (α • F.generator d₀))
      (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps)) =
      F.pbsSignerCommitWord d₀ (F.encode d₀ (α • F.generator d₀)) ⟨[true], [], []⟩ := by
    rw [F.pbsReconCommitWord_encode, F.pbsSignerCommitWord_encode, hsig]
    exact congrArg (F.toPbsCommitPairWord d₀) (CommitPair.ext hv.commitA_eq.symm hv.commitB_eq.symm)
  refine ⟨hrec, (F.pbsVerifyWord_eq_true_iff d₀ _ _ _).mpr
    ⟨?_, F.pbsSigCanonical_pbsSignerRespondWord d₀ _ _ _, ?_⟩⟩
  · change (F.pbsReconCommitWord d₀ (F.encode d₀ (x • F.generator d₀))
      (F.encode d₀ (α • F.generator d₀))
      (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps))).a ≠ F.encode d₀ 0
    rw [hrec, F.pbsSignerCommitWord_encode]
    simp only [toPbsCommitPairWord, signerCommit, decodePbsSignerCoins, h1, Nat.cast_one,
      one_smul, (F.encode_injective d₀).ne_iff]
    exact F.generator_ne_zero d₀
  · rw [hsig]
    exact hv.chal_eq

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
  simp only [routeWordProgram, liftOracleForger, wordQuery, ProbOracleComp.query,
    OracleComp.interpret_map, OracleComp.interpret_query, bind_pure_comp, Functor.map_map]
  exact congrArg (· <$> OracleComp.query (Sum.inr (Sum.inr _))) (funext fun eps => by
    simp [constGroupSig, List.take_of_length_le (List.length_ofFn (f := eps)).le])

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
open Protocols.SigmaProtocol Protocols.ROMSignature PrimeOrderGroupFamily
open scoped ENNReal NNReal

variable (F : DecodablePrimeOrderGroupFamily)

/-- On fixed group `d₀`, `pbsConstGroupForger` wins `wordEufCmaGame` with probability `1`. -/
theorem wordEufCmaGame_pbsConstGroupForger_eq_true (d₀ : F.Desc) (width : ℕ → ℕ) (n : ℕ) :
    wordEufCmaGame (encBitString (width n)) (F.pbsStaticInfoNativeROMScheme n d₀ (width n))
      (F.pbsConstGroupForger d₀ width n) = PMF.pure true := by
  simp only [wordEufCmaGame, worldGame, pbsStaticInfoNativeROMScheme, PMF.monad_bind_eq_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  obtain ⟨x, α, -, -, hxg, hαg, rfl⟩ :=
    F.exists_of_mem_support_pbsStaticInfoKeyGen n d₀ hkeys
  rw [eval_world_worldRealize, F.toPrimeOrderGroupFamily.constGroupForger_route]
  simp only [runLoggedForger, liftOracleForger, forgerWorldImpl, OracleComp.interpret_map,
    OracleComp.interpret_query]
  change (((oracle (BitString (width n)) _).run []).map fun p =>
    ((([], encPbsSignatureWord
        (PrimeOrderGroupFamily.constGroupSig F.toPrimeOrderGroupFamily d₀ _ (List.ofFn p.1))), []),
      p.2)).bind _ = _
  rw [run_oracle_of_lookup_eq_none rfl]
  simp only [pmf_norm]
  refine (PMF.bind_congr_on_support _ _ _ fun eps _ => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hrecon, hver⟩ := F.toPrimeOrderGroupFamily.constGroupForger_verify d₀ x α (width n) eps
  obtain ⟨-, hcan, -⟩ := (F.pbsVerifyWord_eq_true_iff d₀ _ _ (List.ofFn eps)).mp hver
  simp only [pbsStaticInfoEncodedROMScheme, Decoder.decode_enc, beq_self_eq_true,
    F.pbsKeyValid_encode, hxg, hαg, ne_eq, not_false_eq_true, decide_true, hcan, Bool.and_self,
    ↓reduceIte, hrecon, OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map,
    pmf_norm, List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true]
  rw [show (oracle (BitString (width n)) _).run [(_, eps)] = PMF.pure (eps, _) from
    run_oracle_of_lookup_eq_some (by simp [List.lookup, PrimeOrderGroupFamily.constGroupQuery])]
  simp only [pmf_norm, hver]

/-- **Necessity of an asymptotic group family for EUF-CMA**: over any fixed constant group
description `d₀`, `pbsStaticInfoNativeROMScheme` fails `ROMSignature.EUFCMA`. -/
theorem not_eufCma_pbsStaticInfo_const_group (d₀ : F.Desc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ¬ ROMSignature.EUFCMA (fun n => encBitString (width n))
        (fun n => F.pbsStaticInfoNativeROMScheme n d₀ (width n)) := by
  intro heuf
  apply not_negligible_const one_ne_zero
  refine (heuf.negligible (F.pbsConstGroupForger d₀ width)
    (F.isOraclePPT_pbsConstGroupForger d₀ hwidth)).congr fun n => ?_
  simp [F.wordEufCmaGame_pbsConstGroupForger_eq_true, Game.succProbability]

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
