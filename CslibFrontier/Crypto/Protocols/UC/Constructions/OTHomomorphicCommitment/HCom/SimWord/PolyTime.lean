/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.PolyTimeHelpers
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PolyTimeSub
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Handler Certificate for `hComSim0Word`

Certifies the outer-network handlers of `hComSim0Word cap` (`HCom.SimWord.Core`, #1212) atop
`HCom.SimWord.Ports`, `HCom.PolyTimeHelpers`, and `HCom.SimWord.PolyTimeSub`, yielding the lowered
activation certificate `HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle` over
`hComIdealNetPort` and `hComRealNetPort`, together with an inline instantiation example.
State-growth bounds and composed `compSim` PPT certificates live in a companion module (#1212).

## Main results

* `Cslib.Crypto.Protocols.UC.HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle`: one lowered
  activation of `hComSim0Word cap` is uniform strict oracle PPT for every `cap` computable in
  polynomial time from unary `κ` to unary `cap κ`.

## Scope and guarantees

All certificates operate inside this library's two-party, static-corruption, pull-based word-port
UC model (`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, #1212); no equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString HCom

namespace HComWordInternal

private abbrev idealIf := WordInterface.net hComIdealNetPort

private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp HComIdealNetSpec α) :
    FunctionOracleComp Unit α :=
  ProbOracleComp.lowerWith idealIf b p

private abbrev encNetOut : (HComNetR × HComSimWordState) ↪ List Bool :=
  encProd encHComNetR encHComSimWordState

private structure SimCtx where
  param : PPTParam 2
  capVal : ℕ
  state : HComSimWordState

noncomputable section

private enc_structure encSimCtx : SimCtx where
  param : (encPPTParam 2),
  capVal : encUnary,
  state : encHComSimWordState

end

attribute [local fun_prop] encSimCtx_param_polyTime encSimCtx_capVal_polyTime
  encSimCtx_state_polyTime encSimCtx_mk_polyTime
attribute [local fun_prop] WordPort.lowerWith_pure

/-! ### Wire-format reply tests -/

private def isCommittedReply : RoutedNetR HComOutput (Option HComOutput) → Bool
  | .inr (some (.committed _)) => true
  | _ => false

private def openedVal? : RoutedNetR HComOutput (Option HComOutput) → Option Bool
  | .inr (some (.openedLin _ v)) => some v
  | _ => none

@[local fun_prop]
private theorem computable_isCommittedReply :
    ComputableInPolyTime isCommittedReply hComIdealNetPort.reply encBool := by
  have hho : ComputableInPolyTime (fun p : Option HComOutput × HComOutput =>
      match p.2 with | .committed _ => true | _ => false)
      (encProd hcomBackPort.reply encHComOutput) encBool :=
    (encHComOutput_elim_polyTime
      (g0 := fun _ => true) (g1 := fun _ => false) (g2 := fun _ => false)
      (ComputableInPolyTime.const true) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const false)).of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl
  have hback : ComputableInPolyTime
      (fun r : Option HComOutput => Option.elim r false fun o =>
        match o with | .committed _ => true | _ => false)
      hcomBackPort.reply encBool :=
    ComputableInPolyTime.optionElimWithInput .id' (ComputableInPolyTime.const false) hho
  refine (ComputableInPolyTime.sumElimSnd
    (left := fun _ _ => false)
    (right := fun _ r => Option.elim r false fun o =>
      match o with | .committed _ => true | _ => false)
    (by realize_ppt) (hback.comp (by realize_ppt))).comp
    (by realize_ppt : ComputableInPolyTime (fun r => ((), r))
      hComIdealNetPort.reply (encProd encUnit hComIdealNetPort.reply)) |>.of_enc_eq fun r => ?_
  rcases r with _ | (_ | (_ | _ | _)) <;> rfl

@[local fun_prop]
private theorem computable_openedVal? :
    ComputableInPolyTime openedVal? hComIdealNetPort.reply (encSilentOption encBool) := by
  have h1 : ComputableInPolyTime (fun p : Option HComOutput × (List ℕ × Bool) => some p.2.2)
      (encProd hcomBackPort.reply (encProd (encList encNat) encBool))
      (encSilentOption encBool) := by
    realize_ppt
  have hho : ComputableInPolyTime (fun p : Option HComOutput × HComOutput =>
      match p.2 with | .openedLin _ v => some v | _ => none)
      (encProd hcomBackPort.reply encHComOutput) (encSilentOption encBool) :=
    (encHComOutput_elim_polyTime
      (g0 := fun _ => none) (g1 := fun p => some p.2.2) (g2 := fun _ => none)
      (ComputableInPolyTime.const none) h1 (ComputableInPolyTime.const none)).of_enc_eq
      fun ⟨_, o⟩ => by cases o <;> rfl
  have hback : ComputableInPolyTime
      (fun r : Option HComOutput => Option.elim r none fun o =>
        match o with | .openedLin _ v => some v | _ => none)
      hcomBackPort.reply (encSilentOption encBool) :=
    ComputableInPolyTime.optionElimWithInput .id' (ComputableInPolyTime.const none) hho
  refine (ComputableInPolyTime.sumElimSnd
    (left := fun _ _ => none)
    (right := fun _ r => Option.elim r none fun o =>
      match o with | .openedLin _ v => some v | _ => none)
    (ComputableInPolyTime.const none)
    (hback.comp (ComputableInPolyTime.snd encUnit _))).comp
    ((ComputableInPolyTime.const ()).prod .id') |>.of_enc_eq fun r => ?_
  rcases r with _ | (_ | (_ | _ | _)) <;> rfl

/-! ### Lowered outer-network handlers and final handler certificate -/

private theorem oppt_netStartCommitterSetup :
    IsOraclePPTOn (Operation := Unit) encSimCtx encNetOut
      fun x => low x.param.replyBound
        (pure (x.state.netStartCommitterSetup x.capVal x.param.secParam x.param.corrupted)) := by
  realize_ppt [HComSimWordState.netStartCommitterSetup]

private theorem oppt_netStartVerifierSetup :
    IsOraclePPTOn (Operation := Unit) encSimCtx encNetOut
      fun x => low x.param.replyBound
        (pure (x.state.netStartVerifierSetup x.param.secParam x.param.corrupted)) := by
  realize_ppt [HComSimWordState.netStartVerifierSetup]

private theorem oppt_netSendSetupChallenge :
    IsOraclePPTOn (Operation := Unit) encSimCtx encNetOut
      fun x => low x.param.replyBound
        (x.state.netSendSetupChallenge x.capVal x.param.secParam x.param.corrupted) := by
  have heq (x : SimCtx) :
      x.state.netSendSetupChallenge x.capVal x.param.secParam x.param.corrupted =
        if (1 : Fin 2) ∈ x.param.corrupted then pure (.challenge none, x.state)
        else x.state.chalEs.elim
          (if x.state.aborted || !x.state.verifierSetup then pure (.challenge none, x.state)
          else ((List.range (4 * x.param.secParam)).foldl (pollStep x.state.sub) (some true)).elim
            (pure (.challenge none, x.state)) fun b =>
              if b then do
                let es ← ProbOracleComp.sample (OracleComp.replicate x.param.secParam
                  (uniformBits x.capVal))
                return (.challenge (some es), { x.state with
                  chalEs := some es
                  extractedU := if (0 : Fin 2) ∈ x.param.corrupted then
                    strictMajorityWord ((List.range (4 * x.param.secParam)).map
                      (x.state.sub.mainDiff x.capVal (x.capVal + x.param.secParam)))
                    else none })
              else qIdeal (.inr .abort) >>= fun _ =>
                pure (.challenge none, { x.state with aborted := true }))
          fun es => pure (.challenge (some es), x.state) := by
    dsimp only [HComSimWordState.netSendSetupChallenge]
    refine if_congr Iff.rfl rfl ?_
    cases x.state.chalEs with
    | some _ => rfl
    | none =>
      refine if_congr Iff.rfl rfl ?_
      refine (match_pollFixedLenSubState_eq _ _ _ _ _ _).trans ?_
      cases (List.range (4 * x.param.secParam)).foldl (pollStep x.state.sub) (some true) with
      | none => rfl
      | some b => cases b <;> rfl
  simp only [heq]
  refine hComIdealNetPort.lowerWith_ite (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine idealIf.isOraclePPTOn_lowerWith_optionCases (encList encBits) (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine hComIdealNetPort.lowerWith_cond (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine idealIf.isOraclePPTOn_lowerWith_optionCases encBool (by realize_ppt) ?_
    (hComIdealNetPort.lowerWith_pure (by realize_ppt))
  refine hComIdealNetPort.lowerWith_cond (by realize_ppt)
    (hComIdealNetPort.lowerWith_sampleBind
      ((ComputableInPolyTime.uniformBits (by realize_ppt)).replicate (by realize_ppt))
      (hComIdealNetPort.lowerWith_pure (by realize_ppt)))
    (hComIdealNetPort.lowerWith_queryPure (by realize_ppt)
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
      (by realize_ppt))

private theorem oppt_netSendSetupResponse :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encList encBits)) encNetOut
      fun p => low p.1.param.replyBound
        (p.1.state.netSendSetupResponse p.1.capVal p.1.param.secParam p.1.param.corrupted p.2) := by
  have heq (p : SimCtx × List (List Bool)) :
      p.1.state.netSendSetupResponse p.1.capVal p.1.param.secParam p.1.param.corrupted p.2 =
        if (0 : Fin 2) ∈ p.1.param.corrupted then pure (.setupResp none, p.1.state)
        else p.1.state.setupResp.elim
          (if p.1.state.committerSetup &&
              (if (1 : Fin 2) ∈ p.1.param.corrupted then true else p.1.state.chalEs == some p.2) &&
              (p.2.length == p.1.param.secParam) then do
            let ys ← ProbOracleComp.sample (uniformBits p.1.param.secParam)
            let cols ← ProbOracleComp.sample (setupTagsLoopWord p.1.capVal p.1.param.secParam p.2
              ys p.1.state.delQ (4 * p.1.param.secParam))
            let tags := (List.range p.1.param.secParam).map fun t =>
              (List.range (4 * p.1.param.secParam)).map fun j =>
                ((cols.lookup j).getD []).getD t false
            return (.setupResp (some ⟨ys, tags⟩),
              { p.1.state with setupResp := some (p.2, (ys, tags)) })
          else pure (.setupResp none, p.1.state))
          fun r => pure (.setupResp (some ⟨r.2.1, r.2.2⟩), p.1.state) := by
    dsimp only [HComSimWordState.netSendSetupResponse]
    refine if_congr Iff.rfl rfl ?_
    cases p.1.state.setupResp <;> rfl
  simp only [heq]
  refine hComIdealNetPort.lowerWith_ite (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine idealIf.isOraclePPTOn_lowerWith_optionCases
    (encProd (encList encBits) (encProd encBits (encList encBits))) (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine hComIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hComIdealNetPort.lowerWith_pure (by realize_ppt))
  refine hComIdealNetPort.lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt)) ?_
  refine hComIdealNetPort.lowerWith_sampleBind
    (isPPTOn_setupTagsLoopWord (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)) ?_
  exact hComIdealNetPort.lowerWith_pure (by realize_ppt)

private theorem oppt_netVerifySetup :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encSetupResp) encNetOut
      fun p => low p.1.param.replyBound
        (p.1.state.netVerifySetup p.1.capVal p.1.param.secParam p.1.param.corrupted p.2) := by
  have heq (p : SimCtx × SetupResp) :
      p.1.state.netVerifySetup p.1.capVal p.1.param.secParam p.1.param.corrupted p.2 =
        if (1 : Fin 2) ∈ p.1.param.corrupted || p.1.state.aborted || p.1.state.setupPassed ||
            !p.1.state.verifierSetup then pure (.ack, p.1.state)
        else p.1.state.chalEs.elim (pure (.ack, p.1.state)) fun es =>
          if (0 : Fin 2) ∈ p.1.param.corrupted then do
            let known := p.1.state.setupSampleMask p.1.capVal p.1.param.secParam es p.2.ys
            let w ← ProbOracleComp.sample (uniformBits (4 * p.1.param.secParam))
            let delta := (List.range (4 * p.1.param.secParam)).map fun j =>
              if known.getD j false then w.getD j false else false
            if checkSetupResp p.1.capVal p.1.param.secParam delta
                (p.1.state.sub.selectAll (4 * p.1.param.secParam) delta) es p.2 then
              return (.ack, { p.1.state with
                setupPassed := true, deltaKnown := known, deltaVals := delta })
            else do
              let _ ← qIdeal (.inr .abort)
              return (.ack, { p.1.state with
                aborted := true, deltaKnown := known, deltaVals := delta })
          else if p.1.state.setupResp.map Prod.snd == some (p.2.ys, p.2.tags) then
            pure (.ack, { p.1.state with setupPassed := true })
          else pure (.ack, p.1.state) := by
    dsimp only [HComSimWordState.netVerifySetup]
    refine if_congr Iff.rfl rfl ?_
    cases p.1.state.chalEs <;> rfl
  simp only [heq]
  refine hComIdealNetPort.lowerWith_cond (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine idealIf.isOraclePPTOn_lowerWith_optionCases (encList encBits) (by realize_ppt) ?_
    (hComIdealNetPort.lowerWith_pure (by realize_ppt))
  refine hComIdealNetPort.lowerWith_ite (by realize_ppt) ?_
    (hComIdealNetPort.lowerWith_cond (by realize_ppt)
      (hComIdealNetPort.lowerWith_pure (by realize_ppt))
      (hComIdealNetPort.lowerWith_pure (by realize_ppt)))
  refine hComIdealNetPort.lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt)) ?_
  refine hComIdealNetPort.lowerWith_cond (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt))
    (hComIdealNetPort.lowerWith_queryPure (by realize_ppt)
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
      (by realize_ppt))

private theorem oppt_committerCachedQuery {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {cache : SimCtx × α → Option β} {guard : SimCtx × α → Bool}
    {q : SimCtx × α → HComBackdoor} {emptyR : HComNetR} {hitR : β → HComNetR}
    {afterQ : (SimCtx × α) → RoutedNetR HComOutput (Option HComOutput) →
      ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState)}
    (hcache : ComputableInPolyTime cache (encProd encSimCtx ea) (encSilentOption eb))
    (hguard : ComputableInPolyTime guard (encProd encSimCtx ea) encBool)
    (hq : ComputableInPolyTime q (encProd encSimCtx ea) hcomBackPort.query)
    (hhit : ComputableInPolyTime hitR eb encHComNetR)
    (hafter : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encSimCtx ea) hComIdealNetPort.reply) encNetOut
      fun z => low z.1.1.param.replyBound (afterQ z.1 z.2)) :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx ea) encNetOut
      fun p => low p.1.param.replyBound
        (if (0 : Fin 2) ∈ p.1.param.corrupted then pure (emptyR, p.1.state)
        else (cache p).elim
          (if guard p then pure (emptyR, p.1.state)
          else qIdeal (.inr (q p)) >>= afterQ p)
          fun b => pure (hitR b, p.1.state)) := by
  refine hComIdealNetPort.lowerWith_ite (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine idealIf.isOraclePPTOn_lowerWith_optionCases eb hcache
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine hComIdealNetPort.lowerWith_cond hguard
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  exact hComIdealNetPort.lowerWith_bind
    (hComIdealNetPort.isOraclePPTOn_netCall
      (by realize_ppt [hComIdealNetPort, WordPort.sum]) (by realize_ppt)) hafter

private theorem oppt_netSendCommit :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encNat) encNetOut
      fun p => low p.1.param.replyBound
        (p.1.state.netSendCommit p.1.param.corrupted p.2) := by
  have heq (p : SimCtx × ℕ) :
      p.1.state.netSendCommit p.1.param.corrupted p.2 =
        if (0 : Fin 2) ∈ p.1.param.corrupted then pure (.commitBit none, p.1.state)
        else (p.1.state.sentD.lookup p.2).elim
          (if !p.1.state.committerSetup then pure (.commitBit none, p.1.state)
          else qIdeal (.inr (.queryCommit p.2)) >>= fun r =>
            if isCommittedReply r then
              ProbOracleComp.sample unifBool >>= fun d =>
                pure (.commitBit (some d), { p.1.state with sentD := (p.2, d) :: p.1.state.sentD })
            else pure (.commitBit none, p.1.state))
          fun d => pure (.commitBit (some d), p.1.state) := by
    dsimp only [HComSimWordState.netSendCommit]
    refine if_congr Iff.rfl rfl ?_
    cases p.1.state.sentD.lookup p.2 with
    | some _ => rfl
    | none =>
      refine if_congr Iff.rfl rfl (congrArg _ (funext fun r => ?_))
      rcases r with _ | (_ | (_ | _ | _)) <;> rfl
  simp only [heq]
  refine oppt_committerCachedQuery (eb := encBool)
    (by realize_ppt) (by realize_ppt) (by realize_ppt [hcomBackPort]) (by realize_ppt) ?_
  exact hComIdealNetPort.lowerWith_cond (by realize_ppt)
    (idealIf.isOraclePPTOn_lowerWith_sampleBool eval_unifBool
      (hComIdealNetPort.lowerWith_pure (by realize_ppt)))
    (hComIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_netRecvCommit :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encProd encNat encBool)) encNetOut
      fun p => low p.1.param.replyBound
        (p.1.state.netRecvCommit p.1.capVal p.1.param.corrupted p.2.1 p.2.2) := by
  have _ : ComputableInPolyTime
      (fun p : SimCtx × (ℕ × Bool) => (p.1.state.extractedU.getD []).getD p.2.1 false)
      (encProd encSimCtx (encProd encNat encBool)) encBool :=
    ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encBits) false
      (by realize_ppt) (by realize_ppt)
  dsimp only [HComSimWordState.netRecvCommit]
  refine hComIdealNetPort.lowerWith_cond (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine hComIdealNetPort.lowerWith_ite (by realize_ppt) ?_ ?_
  · refine hComIdealNetPort.lowerWith_bind
      (hComIdealNetPort.isOraclePPTOn_netCall
        (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomPartyPort, hcomIn]) (by realize_ppt))
      ?_
    exact hComIdealNetPort.lowerWith_queryPure (by realize_ppt)
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
      (by realize_ppt)
  · exact hComIdealNetPort.lowerWith_cond (by realize_ppt)
      (hComIdealNetPort.lowerWith_queryPure (by realize_ppt)
        (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
        (by realize_ppt))
      (hComIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_settleOpen :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool (encProd encBits encBits))))
      encNetOut
      fun p => low p.1.param.replyBound
        (p.1.state.settleOpen p.1.param.secParam p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  dsimp only [HComSimWordState.settleOpen]
  refine hComIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hComIdealNetPort.lowerWith_queryPure (by realize_ppt)
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
      (by realize_ppt))
  refine hComIdealNetPort.lowerWith_bind
    (hComIdealNetPort.isOraclePPTOn_netCall
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomPartyPort, hcomIn]) (by realize_ppt)) ?_
  exact hComIdealNetPort.lowerWith_queryPure (by realize_ppt)
    (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
    (by realize_ppt)

private theorem oppt_netSendOpen :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encList encNat)) encNetOut
      fun p => low p.1.param.replyBound
        (p.1.state.netSendOpen p.1.capVal p.1.param.secParam p.1.param.corrupted p.2) := by
  have heq (p : SimCtx × List ℕ) :
      p.1.state.netSendOpen p.1.capVal p.1.param.secParam p.1.param.corrupted p.2 =
        if (0 : Fin 2) ∈ p.1.param.corrupted then pure (.openMsg none, p.1.state)
        else (p.1.state.sentOpen.lookup p.2).elim
          (if !p.1.state.committerSetup ||
              !p.2.all (fun id => (p.1.state.sentD.lookup id).isSome) then
            pure (.openMsg none, p.1.state)
          else qIdeal (.inr (.queryOpen p.2)) >>= fun r =>
            (openedVal? r).elim (pure (.openMsg none, p.1.state)) fun v =>
              ProbOracleComp.sample (openTagLoopWord p.1.capVal p.2
                  (linVecWord p.1.capVal p.2) v p.1.state.sentD p.1.state.delQ p.1.state.openEqs
                  (4 * p.1.param.secParam)) >>= fun b =>
                let tag := (List.range (4 * p.1.param.secParam)).map fun j =>
                  (b.1.lookup j).getD false
                pure (.openMsg (some (v, tag)),
                  { p.1.state with
                    sentOpen := (p.2, (v, tag)) :: p.1.state.sentOpen, openEqs := b.2 }))
          fun msg => pure (.openMsg (some msg), p.1.state) := by
    dsimp only [HComSimWordState.netSendOpen]
    refine if_congr Iff.rfl rfl ?_
    cases p.1.state.sentOpen.lookup p.2 with
    | some _ => rfl
    | none =>
      refine if_congr Iff.rfl rfl (congrArg _ (funext fun r => ?_))
      rcases r with _ | (_ | (_ | _ | _)) <;> rfl
  simp only [heq]
  refine oppt_committerCachedQuery (eb := encProd encBool encBits)
    (by realize_ppt) (by realize_ppt) (by realize_ppt [hcomBackPort]) (by realize_ppt) ?_
  refine idealIf.isOraclePPTOn_lowerWith_optionCases encBool (by realize_ppt) ?_
    (hComIdealNetPort.lowerWith_pure (by realize_ppt))
  exact hComIdealNetPort.lowerWith_sampleBind
    (isPPTOn_openTagLoopWord (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (hComIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_netRecvOpen :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool encBits))) encNetOut
      fun p => low p.1.param.replyBound
        (p.1.state.netRecvOpen p.1.capVal p.1.param.secParam p.1.param.corrupted
          p.2.1 p.2.2.1 p.2.2.2) := by
  dsimp only [HComSimWordState.netRecvOpen]
  refine hComIdealNetPort.lowerWith_cond (by realize_ppt)
    (hComIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine hComIdealNetPort.lowerWith_ite (by realize_ppt) ?_
    (hComIdealNetPort.lowerWith_cond (by realize_ppt)
      (hComIdealNetPort.lowerWith_queryPure (by realize_ppt)
        (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
        (by realize_ppt))
      (hComIdealNetPort.lowerWith_pure (by realize_ppt)))
  refine hComIdealNetPort.lowerWith_cond (by realize_ppt)
    (oppt_settleOpen.preprocess
      (prepare := fun p : SimCtx × (List ℕ × Bool × List Bool) =>
        (p.1, (p.2.1, p.2.2.1, p.2.2.2,
          (List.range (4 * p.1.param.secParam)).map fun j => p.1.state.deltaVals.getD j false)))
      (by realize_ppt)) ?_
  exact hComIdealNetPort.lowerWith_sampleBind (ComputableInPolyTime.uniformBits (by realize_ppt))
    (oppt_settleOpen.preprocess
      (prepare := fun q : (SimCtx × (List ℕ × Bool × List Bool)) × List Bool =>
        let delta := (List.range (4 * q.1.1.param.secParam)).map fun j =>
          if q.1.1.state.deltaKnown.getD j false then q.1.1.state.deltaVals.getD j false
          else q.2.getD j false
        ({ q.1.1 with state := { q.1.1.state with
            deltaKnown := List.replicate (4 * q.1.1.param.secParam) true
            deltaVals := delta } }, (q.1.2.1, q.1.2.2.1, q.1.2.2.2, delta)))
      (by realize_ppt))

private theorem oppt_netHandle :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx hComNetPort.query) encNetOut
      fun p => low p.1.param.replyBound
        (p.1.state.netHandle p.1.capVal p.1.param.secParam p.1.param.corrupted p.2) := by
  refine IsOraclePPTOn.transport_snd hComNetQEquiv (eb' := encHComNetQPayload)
    (ComputableInPolyTime.of_eq fun q => (encHComNetQ_apply q).symm) ?_
  have hfst : ComputableInPolyTime (fun p : SimCtx × Unit => p.1) (encProd encSimCtx encUnit)
      encSimCtx := by
    realize_ppt
  have h0 := oppt_netStartCommitterSetup.preprocess hfst
  have h1 := oppt_netStartVerifierSetup.preprocess hfst
  have h2 := oppt_netSendSetupChallenge.preprocess hfst
  have h8 := IsOraclePPTOn.sumElimSnd oppt_netSendOpen oppt_netRecvOpen
  have h7 := IsOraclePPTOn.sumElimSnd oppt_netRecvCommit h8
  have h6 := IsOraclePPTOn.sumElimSnd oppt_netSendCommit h7
  have h5 := IsOraclePPTOn.sumElimSnd oppt_netVerifySetup h6
  have h4 := IsOraclePPTOn.sumElimSnd oppt_netSendSetupResponse h5
  have h3 := IsOraclePPTOn.sumElimSnd h2 h4
  have h2' := IsOraclePPTOn.sumElimSnd h1 h3
  have h1' := IsOraclePPTOn.sumElimSnd h0 h2'
  exact h1'.of_eq fun ⟨_, q⟩ => by
    rcases q with ⟨⟩ | (⟨⟩ | (⟨⟩ | (_ | (_ | (_ | (_ | (_ | _))))))) <;> rfl

private theorem oppt_hComCompNetQ_sub :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd hComCompNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (if (0 : Fin 2) ∉ p.1.param.corrupted && (1 : Fin 2) ∈ p.1.param.corrupted then
          (fun r => ((.inr r.1 : HComCompNetR), r.2)) <$>
            ProbOracleComp.sample (p.1.state.subCorruptVerifier p.1.capVal p.1.param.secParam
              p.2.1 p.2.2)
        else
          let r := p.1.state.sub.stepRouted p.1.param.corrupted
            (p.1.capVal + p.1.param.secParam) p.2.1 p.2.2
          pure ((.inr r.1 : HComCompNetR), { p.1.state with sub := r.2 }))) := by
  have hinr : ComputableInPolyTime
      (fun r : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComSimWordState =>
        ((.inr r.1 : HComCompNetR), r.2))
      (encProd fotFixedLenIdealNetPort.reply encHComSimWordState)
      (encProd hComCompNetPort.reply encHComSimWordState) :=
    ((ComputableInPolyTime.sumInr hComNetPort.reply fotFixedLenIdealNetPort.reply).comp
      (.fst _ _)).prod (.snd _ _)
  have hSamp := ((isPPTOn_subCorruptVerifier.preprocess
    (input := encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
    (prepare := fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
      (((p.1.capVal, p.1.param.secParam), p.1.state), p.2)) (by realize_ppt)).map hinr)
  have hrouted : ComputableInPolyTime
      (fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
        let r := p.1.state.sub.stepRouted p.1.param.corrupted
          (p.1.capVal + p.1.param.secParam) p.2.1 p.2.2
        ((.inr r.1 : HComCompNetR), { p.1.state with sub := r.2 }))
      (encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd hComCompNetPort.reply encHComSimWordState) :=
    hinr.comp (by realize_ppt : ComputableInPolyTime
      (fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
        let r := p.1.state.sub.stepRouted p.1.param.corrupted
          (p.1.capVal + p.1.param.secParam) p.2.1 p.2.2
        (r.1, { p.1.state with sub := r.2 }))
      (encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd fotFixedLenIdealNetPort.reply encHComSimWordState))
  have hSampLow : IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd hComCompNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        ((fun r => ((.inr r.1 : HComCompNetR), r.2)) <$>
          ProbOracleComp.sample (p.1.state.subCorruptVerifier p.1.capVal p.1.param.secParam
            p.2.1 p.2.2))) :=
    (hComIdealNetPort.lowerWith_sample
      (lim := fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
        p.1.param.replyBound) hSamp).of_eq fun _ => by dsimp only; rw [← ProbOracleComp.sample_map]
  exact hComIdealNetPort.lowerWith_cond
    (c := fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
      (0 : Fin 2) ∉ p.1.param.corrupted && (1 : Fin 2) ∈ p.1.param.corrupted)
    (by realize_ppt) hSampLow (hComIdealNetPort.lowerWith_pure hrouted)

private theorem oppt_hComCompNetQ :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx hComCompNetPort.query)
      (encProd hComCompNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (match p.2 with
        | .outer nq => (fun r => ((.inl r.1 : HComCompNetR), r.2)) <$>
            p.1.state.netHandle p.1.capVal p.1.param.secParam p.1.param.corrupted nq
        | .sub sid rq =>
          if (0 : Fin 2) ∉ p.1.param.corrupted && (1 : Fin 2) ∈ p.1.param.corrupted then
            (fun r => ((.inr r.1 : HComCompNetR), r.2)) <$>
              ProbOracleComp.sample (p.1.state.subCorruptVerifier p.1.capVal p.1.param.secParam
                sid rq)
          else
            let r := p.1.state.sub.stepRouted p.1.param.corrupted
              (p.1.capVal + p.1.param.secParam) sid rq
            pure ((.inr r.1 : HComCompNetR), { p.1.state with sub := r.2 }))) := by
  let splitQ : HComCompNetQ ≃ HComNetQ ⊕ (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) :=
    { toFun := DynNetQ.split
      invFun | .inl q => .outer q | .inr (sid, q) => .sub sid q
      left_inv | .outer _ => rfl | .sub _ _ => rfl
      right_inv | .inl _ => rfl | .inr (_, _) => rfl }
  have hinl : ComputableInPolyTime
      (fun r : HComNetR × HComSimWordState => ((.inl r.1 : HComCompNetR), r.2))
      encNetOut (encProd hComCompNetPort.reply encHComSimWordState) := by
    realize_ppt
  have hOut : IsOraclePPTOn (encProd encSimCtx hComNetPort.query)
      (encProd hComCompNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        ((fun r => ((.inl r.1 : HComCompNetR), r.2)) <$>
          p.1.state.netHandle p.1.capVal p.1.param.secParam p.1.param.corrupted p.2)) :=
    (oppt_netHandle.map hinl).of_eq fun _ => by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]; rfl
  have hSplitQ : ComputableInPolyTime splitQ hComCompNetPort.query
      (encSum hComNetPort.query (encProd encNat fotFixedLenIdealNetPort.query)) := by
    unfold hComCompNetPort WordPort.dynNet WordPort.ofEquiv WordPort.ofDecoder
    exact ComputableInPolyTime.of_eq fun q => by cases q <;> rfl
  exact IsOraclePPTOn.transport_snd splitQ hSplitQ
    (IsOraclePPTOn.of_sum_snd hOut oppt_hComCompNetQ_sub)

/-- Lowered word-activation strict oracle-PPT certificate for `hComSim0Word cap` over
`hComIdealNetPort` and `hComRealNetPort`, for any capacity schedule `cap` computable in polynomial
time from unary `κ` to unary `cap κ`. -/
theorem isOraclePPTOn_hComSim0Word_wordHandle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net hComRealNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (hComSim0Word cap) (WordInterface.net hComIdealNetPort)
        (WordInterface.net hComRealNetPort) (fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder)
        x.1 x.2.1 x.2.2) := by
  have hprep : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (SimCtx.mk x.1 (cap x.1.secParam) (hComSimWordStateDecoder.decode x.2.2),
          hComRealNetPort.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net hComRealNetPort).Channel)
        encBits)
      (encProd encSimCtx hComRealNetPort.query) := by
    have _ := hComSimWordStateDecoder.computableInPolyTime
    have _ := hComRealNetPort.queryDecoder.computableInPolyTime
    realize_ppt
  have hinr : ComputableInPolyTime
      (fun r : HComCompNetR × HComSimWordState =>
        ((.inr r.1 : RoutedNetR HComOutput HComCompNetR), r.2))
      (encProd hComCompNetPort.reply encHComSimWordState)
      (encProd hComRealNetPort.reply encHComSimWordState) :=
    ((ComputableInPolyTime.sumInr _ _).comp (.fst _ _)).prod (.snd _ _)
  have hInl : IsOraclePPTOn (encProd encSimCtx hcomPartyPort.query)
      (encProd hComRealNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (pure ((.inl none : RoutedNetR HComOutput HComCompNetR), p.1.state))) :=
    hComIdealNetPort.lowerWith_pure
      (((ComputableInPolyTime.sumInl hcomPartyPort.reply hComCompNetPort.reply).comp
        (ComputableInPolyTime.const (none : Option HComOutput))).prod (by realize_ppt))
  have hFull := IsOraclePPTOn.sumElimSnd hInl (oppt_hComCompNetQ.map hinr)
  exact ((hFull.preprocess hprep).map
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)).of_eq fun x => by
    have hd : (WordInterface.net hComRealNetPort).decodeQuery x.2.1.1 x.2.1.2 =
        hComRealNetPort.queryDecoder.decode x.2.1.2 := rfl
    dsimp only [wordHandle, hComSim0Word, StateT.run, Function.comp_apply]
    rw [hd]
    cases hComRealNetPort.queryDecoder.decode x.2.1.2 with
    | inl _ => rfl
    | inr b =>
      have hsim {α β : Type} (f : α → β) (m : ProbOracleComp HComIdealNetSpec α) :
          f <$> low x.1.replyBound m = low x.1.replyBound (f <$> m) :=
        (ProbOracleComp.simulate_map _ _ _).symm
      change _ <$> Sum.elim _ _ (.inr b) = _ <$> low x.1.replyBound _
      simp only [Sum.elim_inr, hsim]
      cases b with
      | outer _ => simp only [Functor.map_map]; rfl
      | sub _ _ =>
        dsimp only
        split_ifs
        · simp only [Functor.map_map]; rfl
        · simp only [map_pure]; rfl

end HComWordInternal

private example :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net hComRealNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (hComSim0Word fun κ => κ) (WordInterface.net hComIdealNetPort)
        (WordInterface.net hComRealNetPort) (fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder)
        x.1 x.2.1 x.2.2) :=
  HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle ComputableInPolyTime.id'

end Cslib.Crypto.Protocols.UC

end
