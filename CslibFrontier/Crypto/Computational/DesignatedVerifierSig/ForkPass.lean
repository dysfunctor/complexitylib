/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# One native pass of the DVS forking reduction

This module realizes one native pass (`dvsForkPass`) of `FiatShamir.forkingProgram` for a native
DVS word forger (`savedWordReplay`), proves that the pass is uniform strict PPT in its full
input, and establishes exact agreement (`eval_dvsForkPass`) with `OracleComp.forkingAlgorithm`
over `FiatShamir.forkingProgram dvsHashPoint (F.dvsWordSigma d m)` by reusing the shared
`SchnorrForkState` machinery in `SchnorrSignature.ForkPass`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.DVSWordTranscript`, `DVSForkBanks`, `DVSForkPassInput`:
  `enc_structure`-encoded transcript, bank, and pass-input structures (reusing
  `SchnorrForkEntry` and `SchnorrForkState` from `SchnorrSignature.ForkPass`).
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsForkPass`: the combined native forking replay pass.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsTranscriptToWord`: projection from typed
  `DVSCommitWord × BitString m × List Bool` transcripts to `DVSWordTranscript`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dvsForkPass`:
  uniform strict-PPT certificate for one native replay pass.
* `Cslib.Crypto.PrimeOrderGroupFamily.eval_dvsForkPass`: exact agreement between `dvsForkPass` and
  `OracleComp.forkingAlgorithm` on `FiatShamir.forkingProgram`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.6.1.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

/-! ### 1. Native pass structures and `enc_structure` encodings -/

/-- Simulated transcript stored in a native DVS pass: commitment words, challenge, and signature. -/
structure DVSWordTranscript where
  /-- Encoded signer-branch commitment `R₁`. -/
  r1Word : List Bool
  /-- Encoded verifier-branch commitment `R₂`. -/
  r2Word : List Bool
  /-- Simulated challenge word. -/
  challengeWord : List Bool
  /-- Encoded DVS signature `encDVSSigWord`. -/
  sigWord : List Bool

/-- Encoding of `DVSWordTranscript` as framed word components. -/
enc_structure encDVSWordTranscript : DVSWordTranscript where
  r1Word : encBits, r2Word : encBits, challengeWord : encBits, sigWord : encBits

/-- Presampled values and fixed public-key words of a native DVS pass. -/
structure DVSForkBanks where
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool
  /-- Simulated transcripts, one consumed per call. -/
  transcripts : List DVSWordTranscript
  /-- Challenge answers, one consumed per own hash query. -/
  answers : List (List Bool)

/-- Encoding of `DVSForkBanks`. -/
enc_structure encDVSForkBanks : DVSForkBanks where
  pkSWord : encBits, pkVWord : encBits, transcripts : (encList encDVSWordTranscript),
  answers : (encList encBits)

/-- Input of one native DVS forking pass. -/
structure DVSForkPassInput where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Encoded `DVSPublicKey` passed to the forger. -/
  publicKey : List Bool
  /-- Saved coin tape. -/
  tape : List Bool
  /-- Fixed key words and presampled transcripts/answers. -/
  banks : DVSForkBanks

/-- Encoding of `DVSForkPassInput`. -/
enc_structure encDVSForkPassInput : DVSForkPassInput where
  secParam : encUnary, publicKey : encBits, tape : encBits, banks : encDVSForkBanks

/-- Project a typed `dvsWordSigma` conversation `(t, c, sigWord)` to `DVSWordTranscript`. -/
@[expose] def dvsTranscriptToWord {m : ℕ} :
    DVSCommitWord × BitString m × List Bool → DVSWordTranscript
  | (t, c, sigWord) => ⟨t.r1Word, t.r2Word, List.ofFn c, sigWord⟩

/-! ### 2. Native step and strict-PPT run certificate -/

/-- One raw step of the native DVS pass. Signing consumes `transcripts[used]` and programs
`encDVSHashQuery ⟨pkSWord, pkVWord, r1Word, r2Word, word⟩`; hash queries delegate to
`schnorrForkStep` on `SchnorrForkState`. -/
private def dvsForkStep (banks : DVSForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  if request.1 then
    schnorrForkStep ⟨[], banks.answers⟩ (true, request.2) state
  else
    let tr := banks.transcripts.getD state.used ⟨[], [], [], []⟩
    let pt := encDVSHashQuery ⟨banks.pkSWord, banks.pkVWord, tr.r1Word, tr.r2Word, request.2⟩
    (tr.sigWord,
      ⟨⟨pt, tr.challengeWord, 0⟩ :: state.table, request.2 :: state.log, state.count,
        state.used + 1⟩)

@[local fun_prop]
private theorem computableInPolyTime_encDVSHashQuery {α : Type} {enc : α ↪ List Bool}
    {f : α → DVSHashQuery} (hf : ComputableInPolyTime f enc encDVSHashQuery) :
    ComputableInPolyTime (fun a => encDVSHashQuery (f a)) enc encBits :=
  hf.encoding_comp

/-- `dvsForkStep` is computable in polynomial time. -/
private theorem computableInPolyTime_dvsForkStep :
    ComputableInPolyTime (fun (banks, request, state) => dvsForkStep banks request state)
      (encProd encDVSForkBanks (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) := by
  have := computableInPolyTime_schnorrForkStep
  realize_ppt [dvsForkStep]

/-- Run a guarded saved-coin replay of a native forger against `dvsForkStep`. -/
private noncomputable def dvsForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : DVSForkPassInput) : ProbComp ((List Bool × List Bool) × SchnorrForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (forkNativeHandler (dvsForkStep input.banks)))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      (input.secParam, input.publicKey, input.tape))).run ⟨[], [], 0, 0⟩

private theorem dvsForkStep_invariant_false (banks : DVSForkBanks) (word : List Bool)
    (state : SchnorrForkState) (h : ForkTableBounded (encDVSForkBanks banks).length state) :
    ForkTableBounded (encDVSForkBanks banks).length (dvsForkStep banks (false, word) state).2 ∧
      (dvsForkStep banks (false, word) state).1.length ≤ 128 * (encDVSForkBanks banks).length + 1 ∧
      (encSchnorrForkState (dvsForkStep banks (false, word) state).2).length ≤
        (encSchnorrForkState state).length +
          128 * ((encDVSForkBanks banks).length + word.length + 1) := by
  obtain ⟨pkS, pkV, trs, ans⟩ := banks
  obtain ⟨table, log, count, used⟩ := state
  have hbanks : pkS.length + pkV.length +
      (encList encDVSWordTranscript trs).length + (encList encBits ans).length ≤
      (encDVSForkBanks ⟨pkS, pkV, trs, ans⟩).length := by
    enc_len [encDVSForkBanks_apply]
  have hmem : (encDVSWordTranscript (trs.getD used ⟨[], [], [], []⟩)).length ≤
      (encList encDVSWordTranscript trs).length + 4 := by
    rw [List.getD_eq_getElem?_getD]
    cases hget : trs[used]? with
    | none => simp [encDVSWordTranscript_apply]
    | some tr =>
      have htr := length_le_encList_of_mem encDVSWordTranscript (List.mem_of_getElem? hget)
      simp only [Option.getD_some]; omega
  simp only [dvsForkStep, Bool.false_eq_true, ite_false]
  generalize trs.getD used ⟨[], [], [], []⟩ = tr at hmem ⊢
  obtain ⟨r1, r2, ch, sw⟩ := tr
  refine ⟨?_, by enc_len [encDVSWordTranscript_apply] at hmem hbanks ⊢,
    by enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply, encDVSHashQuery_apply,
      encDVSWordTranscript_apply] at hmem hbanks ⊢⟩
  intro entry hentry
  rcases List.mem_cons.mp hentry with rfl | hentry
  · dsimp only; enc_len [encDVSWordTranscript_apply] at hmem hbanks ⊢
  · exact h entry hentry

/-- `dvsForkRun` is uniformly strict PPT in `encDVSForkPassInput`. -/
private theorem isPPTOn_dvsForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn encDVSForkPassInput (encProd (encProd encBits encBits) encSchnorrForkState)
      (dvsForkRun machine c e keyC keyD) := by
  have _ := computableInPolyTime_dvsForkStep
  refine (isOraclePPTOn_savedWordReplay machine c e keyC keyD).run_interpret_preprocess
    (input := encDVSForkPassInput) (operationEncoding := encBool)
    (stateEncoding := encSchnorrForkState)
    (handler := fun caller => forkNativeHandler (dvsForkStep caller.banks))
    (prepare := fun caller : DVSForkPassInput =>
      (caller.secParam, caller.publicKey, caller.tape))
    (initial := fun _ => (⟨[], [], 0, 0⟩ : SchnorrForkState))
    (resources := fun caller word =>
      128 * ((encDVSForkPassInput caller).length + word.length + 1))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun caller state => ForkTableBounded (encDVSForkBanks caller.banks).length state)
    (fun _ _ => by simp) (by fun_prop) ?_
  intro caller request state hstate result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst hresult
  have hbanks : (encDVSForkBanks caller.banks).length ≤
      (encDVSForkPassInput caller).length := by
    enc_len [encDVSForkPassInput_apply]
  obtain ⟨op, w⟩ := request
  cases op with
  | false =>
    have hstep := dvsForkStep_invariant_false caller.banks w state hstate
    exact ⟨hstep.1, by dsimp only; omega, by dsimp only; omega⟩
  | true =>
    have hans : (encList encBits caller.banks.answers).length ≤
        (encDVSForkBanks caller.banks).length := by
      cases caller.banks; enc_len [encDVSForkBanks_apply]
    have hstep := forkTableBounded_schnorrForkStep_hash [] caller.banks.answers hans w state hstate
    exact ⟨hstep.1, by simp only [dvsForkStep, ↓reduceIte]; omega,
      by simp only [dvsForkStep, ↓reduceIte]; omega⟩

/-! ### 3. Final check and native pass -/

variable (F : PrimeOrderGroupFamily)

/-- Final check of one native DVS pass via `forkResolve`. -/
private def dvsForkFinish (d : F.Desc) (pkWord : List Bool) (answers : List (List Bool))
    (out : (List Bool × List Bool) × SchnorrForkState) : ℕ × List Bool × List Bool :=
  let ((msg, sigWord), state) := out
  let pk := dvsPKDecoder.decode pkWord
  let sw := dvsSigWordDecoder.decode sigWord
  let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord sw
  let pt := encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, r.1, r.2, msg⟩
  forkResolve answers pt sigWord (F.dvsVerifyBits d sigWord) (!state.log.contains msg) state

/-- `dvsForkFinish` is computable in polynomial time. -/
private theorem computableInPolyTime_dvsForkFinish :
    ComputableInPolyTime (fun ((d, pk, answers), out) => F.dvsForkFinish d pk answers out)
      (encProd (encProd F.encDesc (encProd encBits (encList encBits)))
        (encProd (encProd encBits encBits) encSchnorrForkState))
      encSchnorrForkPassOutput := by
  unfold dvsForkFinish forkResolve
  realize_ppt

/-- **One native pass of the DVS forking reduction**. -/
noncomputable def dvsForkPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (d : F.Desc)
    (input : DVSForkPassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  F.dvsForkFinish d input.publicKey input.banks.answers <$>
    dvsForkRun machine c e keyC keyD input

/-- **One native DVS forking pass is uniform strict PPT**. -/
theorem isPPTOn_dvsForkPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encDVSForkPassInput) encSchnorrForkPassOutput
      (fun (d, input) => F.dvsForkPass machine c e keyC keyD d input) := by
  have hrun := isPPTOn_dvsForkRun machine c e keyC keyD
  have hfin := F.computableInPolyTime_dvsForkFinish
  unfold dvsForkPass
  realize_ppt

/-! ### 4. Agreement with `FiatShamir.forkingProgram` -/

section Agreement

open OracleComp

private abbrev DVSTypedState (m : ℕ) :=
  ForkingReduction.State (List Bool) (BitString m) (List Bool)
    (DVSCommitWord × BitString m × List Bool)

private noncomputable def dvsTypedRawStep {m : ℕ} (request : Bool × List Bool) :
    StateT (DVSTypedState m) (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  interpret (ForkingReduction.handler (FiatShamir.signer dvsHashPoint))
    (interpret (sumHandler
      (fun msg => Prod.snd <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (DVSCommitWord × List Bool)
          (BitString m)) (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (DVSCommitWord × List Bool) (BitString m)) (Sum.inr word)))
      (wordQuery (encBitString m) request.1 request.2))

private theorem dvsForkStep_nativeState {m : ℕ} (pkS pkV : List Bool)
    (trs : List (DVSCommitWord × BitString m × List Bool))
    (htrsPk : ∀ t c sig, (t, c, sig) ∈ trs → t.pkSWord = pkS ∧ t.pkVWord = pkV)
    (answers : List (BitString m)) (default : BitString m) (st : DVSTypedState m) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used < trs.length)
    (hcount : st.count < answers.length) (request : Bool × List Bool) :
    let ((reply, nextState), queries) :=
      runWithAnswers default ((dvsTypedRawStep request).run st) (answers.drop st.count)
    dvsForkStep ⟨pkS, pkV, trs.map dvsTranscriptToWord, answers.map List.ofFn⟩
        request (forkNativeState st used) =
      (reply, forkNativeState nextState (used + 1)) ∧ nextState.samples = trs.drop (used + 1) ∧
      nextState.count = st.count + queries.length ∧ queries.length ≤ 1 := by
  obtain ⟨op, word⟩ := request
  cases op with
  | true =>
    have hraw : dvsTypedRawStep (m := m) (true, word) =
        List.ofFn <$> ForkingReduction.handler (FiatShamir.signer dvsHashPoint) (Sum.inr word) := by
      simp only [dvsTypedRawStep, wordQuery, interp_norm]; rfl
    rw [hraw]
    exact schnorrForkStep_hash_nativeState _ [] trs answers default st used hsamples hcount word
  | false =>
    obtain ⟨tr, htr⟩ : ∃ tr, trs[used]? = some tr := ⟨trs[used], List.getElem?_eq_getElem hused⟩
    obtain ⟨t, c, sig⟩ := tr
    obtain ⟨hpkS, hpkV⟩ := htrsPk t c sig (List.mem_of_getElem? htr)
    have hhead : st.samples.headD (Classical.arbitrary (DVSCommitWord × BitString m × List Bool)) =
        (t, c, sig) := by
      rw [hsamples, List.headD_eq_head?_getD, List.head?_drop, htr, Option.getD_some]
    have htail : st.samples.tail = trs.drop (used + 1) := by rw [hsamples, List.tail_drop]
    have hget : (trs.map dvsTranscriptToWord).getD used ⟨[], [], [], []⟩ =
        ⟨t.r1Word, t.r2Word, List.ofFn c, sig⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, htr]; rfl
    have hraw : dvsTypedRawStep (m := m) (false, word) =
        Prod.snd <$> ForkingReduction.handler (FiatShamir.signer dvsHashPoint) (Sum.inl word) := by
      simp only [dvsTypedRawStep, wordQuery, interp_norm]
    rw [hraw]
    dsimp only
    rw [StateT.run_map, OracleComp.runWithAnswers_map]
    simp only [ForkingReduction.handler, StateT.run, runWithAnswers_pure, FiatShamir.signer,
      ForkingReduction.State.record]
    refine ⟨?_, htail, by simp, by simp⟩
    simp only [dvsForkStep, Bool.false_eq_true, ite_false, forkNativeState, hget, hhead,
      dvsHashPoint, List.map_cons, forkNativeEntry, forkPositionTag, ← hpkS, ← hpkV]
    rfl

/-- **One native DVS pass agrees with `OracleComp.forkingAlgorithm` over
`FiatShamir.forkingProgram`**. -/
theorem eval_dvsForkPass {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (y : F.Carrier d × F.Carrier d) (coins : List Bool)
    (trs : List (DVSCommitWord × BitString m × List Bool))
    (htrsPk : ∀ t c sig, (t, c, sig) ∈ trs →
      t.pkSWord = F.encode d y.1 ∧ t.pkVWord = F.encode d y.2)
    (htrsLen : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    let pkS := F.encode d y.1
    let pkV := F.encode d y.2
    let pkWord := encDVSPublicKey ⟨pkS, pkV⟩
    ProbComp.eval (F.dvsForkPass machine c e keyC keyD d
        ⟨n, pkWord, coins, ⟨pkS, pkV, trs.map dvsTranscriptToWord,
          (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (FiatShamir.forkingProgram dvsHashPoint (F.dvsWordSigma d m)
          (F.dvsDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n)))
        (y, coins, trs) answers)) := by
  dsimp only
  let pkS := F.encode d y.1
  let pkV := F.encode d y.2
  let pkWord := encDVSPublicKey ⟨pkS, pkV⟩
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n pkWord coins
  have hpass := eval_forkPass_of_raw
    (FiatShamir.signer (Z := List Bool) dvsHashPoint)
    (FiatShamir.check dvsHashPoint (F.dvsWordSigma d m) y)
    (fun sigWord =>
      let r := F.dvsCommitWords d pkS pkV (dvsSigWordDecoder.decode sigWord)
      (⟨pkS, pkV, r.1, r.2⟩, sigWord))
    (dvsForkStep ⟨pkS, pkV, trs.map dvsTranscriptToWord, (List.ofFn answers).map List.ofFn⟩)
    dvsTypedRawStep
    (F.dvsForkFinish d pkWord ((List.ofFn answers).map List.ofFn))
    trs htrsLen answers default
    (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
      c e keyC keyD (n, pkWord, coins))
    hR
    (fun st used hsamples hused hcount req =>
      dvsForkStep_nativeState pkS pkV trs htrsPk (List.ofFn answers) default st used hsamples
        hused hcount req)
    ((F.dvsDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n)).forge y
      coins)
    (fun st => by
      simp only [dvsDecodedForger, savedCoinForger]
      rw [savedWordReplay_eq_interpret, interpret_interpret, interpret_map, interpret_interpret,
        StateT.run_map]; rfl)
    fun msg sig st used queries hcount hlt => by
      let r := F.dvsCommitWords d pkS pkV (dvsSigWordDecoder.decode sig)
      have hfin := forkResolve_nativeState
        (FiatShamir.check dvsHashPoint (F.dvsWordSigma d m) y)
        (List.ofFn answers) default msg ⟨pkS, pkV, r.1, r.2⟩ sig
        (F.dvsVerifyBits d sig) (!st.log.contains msg) st used
        (fun c => by
          simp only [FiatShamir.check, dvsWordSigma, pkS, pkV, r, beq_self_eq_true, Bool.true_and])
        (by apply Bool.eq_iff_iff.mpr; simp [FiatShamir.check])
        queries hcount hlt
      have hdvs (m : List Bool) (t : DVSCommitWord) :
          dvsHashPoint (m, t) =
            encDVSHashQuery ⟨t.pkSWord, t.pkVWord, t.r1Word, t.r2Word, m⟩ := rfl
      rw [List.length_ofFn] at hfin
      dsimp only [dvsForkFinish, pkWord, r]
      rw [dvsPKDecoder.decode_enc]
      simpa only [FiatShamir.check, hdvs, forkNativeState] using hfin
  simpa only [dvsForkPass, dvsForkRun, interpret_sumHandler_savedWordReplay, pkS, pkV, pkWord,
    OracleComp.forkingAlgorithm, FiatShamir.forkingProgram] using hpass

end Agreement

end Cslib.Crypto.PrimeOrderGroupFamily
