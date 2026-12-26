/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionWrap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.PolyTimeHelpers
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.Growth
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificate for `hComHybrid0Word`

This module proves that the word-state `fotFixedLen`-hybrid XOR-homomorphic commitment protocol
`hComHybrid0Word cap` is uniform strict PPT (`DynHybridProtocol.IsPPT`, #1212) whenever the capacity
`cap` is computable in polynomial time from unary `κ` to unary. The capacity is unary because the
committer samples `4 * κ + 1` strings of `cap κ + κ` bits, so a capacity that is only computable in
binary could be exponential in `κ`.

The six handlers without subroutine calls and the party port are polynomial-time functions of the
state. The three setup handlers issue up to `4 * κ` calls each; every loop is rewritten as one
traversal of `0, …, 4 * κ - 1` that collects the replies, followed by a deterministic step on the
collected list. The certificate uses the state decoder `hComHybridWordStateDecoder` and the state
growth `length_hComHybrid0Word_handle_le`.

## Main results

* `Cslib.Crypto.Protocols.UC.hComHybrid0Word_isPPT`: strict PPT of `hComHybrid0Word cap` over
  `hcomPartyPort`, `hComNetPort`, and the string-OT party port `fotFixedLenPartyPort`, with binary
  session identifiers.

## Scope and guarantees

The certificate concerns this library's two-party, static-corruption, pull-based word-port UC model.
It covers the hybrid protocol only: strict PPT of the composed protocol `hComProtocol0Word cap` is
not proved here (#1212). `Machine.IsReplyBounded` fails for `hComHybrid0Word cap`, because a reply
can repeat a queried or stored list of any length; `length_hComHybrid0Word_reply_le` bounds each
reply by the updated state and the query instead. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Turing.MultiTapeTM Cslib.BitString Cslib.Probability

/-! ### Setup-check and opening-check arithmetic -/

variable {γ : Type} {encIn : γ ↪ List Bool}

@[local fun_prop]
private theorem computable_getD_words {v : γ → List (List Bool)} {i : γ → ℕ}
    (hv : ComputableInPolyTime v encIn (encList encBits))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (v x).getD (i x) []) encIn encBits := by
  realize_ppt

private theorem getD_eq_xorList (v : List Bool) (id : ℕ) : v.getD id false = xorList v [id] := by
  simp only [xorList, List.foldl_cons, List.foldl_nil, Bool.false_xor]

/-! ### Party-port and deterministic network transitions -/

/-- Activation parameters and state read by every handler of `hComHybrid0Word`. -/
private structure StepCtx : Type where
  /-- Security parameter `κ`. -/
  secParam : ℕ
  /-- Slot capacity `cap κ`. -/
  capVal : ℕ
  /-- Prefix length read from each `fotFixedLen` reply. -/
  replyBound : ℕ
  /-- Statically corrupted parties. -/
  corrupted : Finset (Fin 2)
  /-- Word state before the activation. -/
  state : HComHybridWordState

noncomputable section

private enc_structure encStepCtx : StepCtx where
  secParam : encUnary,
  capVal : encUnary,
  replyBound : encUnary,
  corrupted : (encFinite (Finset (Fin 2))),
  state : encHComHybridWordState

private abbrev encNetOut : (HComNetR × HComHybridWordState) ↪ List Bool :=
  encProd encHComNetR encHComHybridWordState

@[local fun_prop]
private theorem computable_mkSetupResp {c κ : γ → ℕ}
    {r : γ → List Bool} {m0s es : γ → List (List Bool)}
    (hc : ComputableInPolyTime c encIn encUnary) (hκ : ComputableInPolyTime κ encIn encUnary)
    (hr : ComputableInPolyTime r encIn encBits)
    (hm : ComputableInPolyTime m0s encIn (encList encBits))
    (he : ComputableInPolyTime es encIn (encList encBits)) :
    ComputableInPolyTime (fun x => mkSetupResp (c x) (κ x) (r x) (m0s x) (es x))
      encIn encSetupResp := by
  have hmap (x : γ) : mkSetupResp (c x) (κ x) (r x) (m0s x) (es x) =
      { ys := (List.range (κ x)).map fun t => checkVal (c x) t ((es x).getD t []) (r x)
        tags := (List.range (κ x)).map fun t => (List.range (4 * κ x)).map fun j =>
          checkVal (c x) t ((es x).getD t []) ((m0s x).getD j []) } := by
    simp only [List.map_range_eq_ofFn]
    rfl
  simp only [hmap]
  realize_ppt

@[local fun_prop]
private theorem computable_mkOpenTag {κ : γ → ℕ}
    {m0s : γ → List (List Bool)} {ids : γ → List ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hm : ComputableInPolyTime m0s encIn (encList encBits))
    (hi : ComputableInPolyTime ids encIn (encList encNat)) :
    ComputableInPolyTime (fun x => mkOpenTag (κ x) (m0s x) (ids x)) encIn encBits := by
  have hmap (x : γ) : mkOpenTag (κ x) (m0s x) (ids x) =
      (List.range (4 * κ x)).map fun j => xorList ((m0s x).getD j []) (ids x) := by
    rw [List.map_range_eq_ofFn]
    rfl
  simp only [hmap]
  realize_ppt

@[local fun_prop]
private theorem computable_stepInput {c : γ → ℕ} {x : γ → HComInput}
    {st : γ → HComSenderWordState}
    (hc : ComputableInPolyTime c encIn encUnary) (hx : ComputableInPolyTime x encIn encHComInput)
    (hst : ComputableInPolyTime st encIn encHComSenderWordState) :
    ComputableInPolyTime (fun a => (st a).stepInput (c a) (x a))
      encIn encHComSenderWordState := by
  have hbase : ComputableInPolyTime
      (fun p : (ℕ × HComSenderWordState) × HComInput => p.1.2.stepInput p.1.1 p.2)
      (encProd (encProd encUnary encHComSenderWordState) encHComInput)
      encHComSenderWordState := by
    refine (encHComInput_elim_polyTime
      (g0 := fun p : (ℕ × HComSenderWordState) × (ℕ × Bool) =>
        p.1.2.stepInput p.1.1 (.commit p.2.1 p.2.2))
      (g1 := fun p : (ℕ × HComSenderWordState) × List ℕ => p.1.2.stepInput p.1.1 (.openLin p.2))
      (g2 := fun p : (ℕ × HComSenderWordState) × ℕ => p.1.2.stepInput p.1.1 (.queryCommit p.2))
      (g3 := fun p : (ℕ × HComSenderWordState) × List ℕ => p.1.2.stepInput p.1.1 (.queryOpen p.2))
      ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
    all_goals realize_ppt [HComSenderWordState.stepInput]
  exact hbase.comp ((hc.prod hst).prod hx)

@[local fun_prop]
private theorem computable_poll {x : γ → HComInput} {st : γ → HComReceiverWordState}
    (hx : ComputableInPolyTime x encIn encHComInput)
    (hst : ComputableInPolyTime st encIn encHComReceiverWordState) :
    ComputableInPolyTime (fun a => (st a).poll (x a)) encIn (encSilentOption encHComOutput) := by
  have hbase : ComputableInPolyTime
      (fun p : HComReceiverWordState × HComInput => p.1.poll p.2)
      (encProd encHComReceiverWordState encHComInput) (encSilentOption encHComOutput) := by
    refine (encHComInput_elim_polyTime
      (g0 := fun p : HComReceiverWordState × (ℕ × Bool) => p.1.poll (.commit p.2.1 p.2.2))
      (g1 := fun p : HComReceiverWordState × List ℕ => p.1.poll (.openLin p.2))
      (g2 := fun p : HComReceiverWordState × ℕ => p.1.poll (.queryCommit p.2))
      (g3 := fun p : HComReceiverWordState × List ℕ => p.1.poll (.queryOpen p.2))
      ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
    all_goals realize_ppt [HComReceiverWordState.poll]
  exact hbase.comp (hst.prod hx)

private theorem computable_netSendSetupResponse : ComputableInPolyTime
    (fun p : StepCtx × List (List Bool) =>
      p.1.state.netSendSetupResponse p.1.capVal p.1.secParam p.1.corrupted p.2)
    (encProd encStepCtx (encList encBits)) encNetOut := by
  realize_ppt [HComHybridWordState.netSendSetupResponse]

private theorem computable_netVerifySetup : ComputableInPolyTime
    (fun p : StepCtx × SetupResp =>
      p.1.state.netVerifySetup p.1.capVal p.1.secParam p.1.corrupted p.2)
    (encProd encStepCtx encSetupResp) encNetOut := by
  realize_ppt [HComHybridWordState.netVerifySetup]

private theorem computable_netSendCommit : ComputableInPolyTime
    (fun p : StepCtx × ℕ => p.1.state.netSendCommit p.1.corrupted p.2)
    (encProd encStepCtx encNat) encNetOut := by
  simp only [HComHybridWordState.netSendCommit, getD_eq_xorList]
  realize_ppt

private theorem computable_netRecvCommit : ComputableInPolyTime
    (fun p : StepCtx × (ℕ × Bool) =>
      p.1.state.netRecvCommit p.1.capVal p.1.corrupted p.2.1 p.2.2)
    (encProd encStepCtx (encProd encNat encBool)) encNetOut := by
  realize_ppt [HComHybridWordState.netRecvCommit]

private theorem computable_netSendOpen : ComputableInPolyTime
    (fun p : StepCtx × List ℕ => p.1.state.netSendOpen p.1.secParam p.1.corrupted p.2)
    (encProd encStepCtx (encList encNat)) encNetOut := by
  realize_ppt [HComHybridWordState.netSendOpen]

private theorem computable_netRecvOpen : ComputableInPolyTime
    (fun p : StepCtx × (List ℕ × Bool × List Bool) =>
      p.1.state.netRecvOpen p.1.secParam p.1.corrupted p.2.1 p.2.2.1 p.2.2.2)
    (encProd encStepCtx (encProd (encList encNat) (encProd encBool encBits))) encNetOut := by
  realize_ppt [HComHybridWordState.netRecvOpen]

/-! ### Subroutine-call loops -/

private abbrev otDynPort :
    WordPort (DynSessionCall ℕ 2 (OTInput (List Bool))) (Option (OTOutput (List Bool))) :=
  WordPort.dynParty Decoder.nat fotFixedLenPartyPort

private abbrev otIface : WordInterface StringOTDynSpec := WordInterface.net otDynPort

private abbrev callOT (q : DynSessionCall ℕ 2 (OTInput (List Bool))) :
    ProbOracleComp StringOTDynSpec (Option (OTOutput (List Bool))) :=
  ProbOracleComp.query (spec := StringOTDynSpec) q

/-- Issue the calls `q 0, …, q (k - 1)` in order and collect the replies. -/
private def callAll (k : ℕ) (q : ℕ → DynSessionCall ℕ 2 (OTInput (List Bool))) :
    ProbOracleComp StringOTDynSpec (List (Option (OTOutput (List Bool)))) :=
  (List.range k).mapM fun j => callOT (q j)

private theorem callAll_succ (k : ℕ) (q : ℕ → DynSessionCall ℕ 2 (OTInput (List Bool))) :
    callAll (k + 1) q = callAll k q >>= fun os =>
      callOT (q k) >>= fun o => pure (os ++ [o]) := by
  simp only [callAll, List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil,
    bind_assoc, pure_bind]

private theorem sendStringOTLoop_eq (L : ℕ) (r : List Bool) (m0s : List (List Bool)) (k : ℕ) :
    sendStringOTLoop L r m0s k = callAll k (fun j =>
      ⟨j, 0, .send ⟨m0s.getD j [], listXor L [m0s.getD j [], r]⟩⟩) >>= fun _ => pure () := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sendStringOTLoop, ih, callAll_succ, bind_assoc, pure_bind]
    rfl

private theorem chooseStringOTLoop_eq (delta : List Bool) (k : ℕ) :
    chooseStringOTLoop delta k =
      callAll k (fun j => ⟨j, 1, .choose (delta.getD j false)⟩) >>= fun _ => pure () := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [chooseStringOTLoop, ih, callAll_succ, bind_assoc, pure_bind]
    rfl

private def replyAborted (o : Option (OTOutput (List Bool))) : Bool :=
  o.elim false fun a => (otOutputEquiv (List Bool) a).isNone

private def replyDelivered (o : Option (OTOutput (List Bool))) : Bool :=
  o.elim false fun a => (otOutputEquiv (List Bool) a).isSome

private def replyPayload (o : Option (OTOutput (List Bool))) : List Bool :=
  o.elim [] fun a => (otOutputEquiv (List Bool) a).getD []

/-- Poll result determined by the collected replies, with `.aborted` taking priority. -/
private def pollOutcome (os : List (Option (OTOutput (List Bool)))) : StringOTPollResult :=
  if os.any replyAborted then .aborted
  else if os.all replyDelivered then .ready (os.map replyPayload) else .pending

private theorem pollStringOTLoop_eq (k : ℕ) :
    pollStringOTLoop k =
      callAll k (fun j => ⟨j, 1, .query⟩) >>= fun os => pure (pollOutcome os) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pollStringOTLoop, ih, callAll_succ, bind_assoc, pure_bind]
    refine congrArg _ (funext fun os => congrArg _ (funext fun o => congrArg pure ?_))
    change Option (OTOutput (List Bool)) at o
    have hs : pollOutcome (os ++ [o]) = if os.any replyAborted || replyAborted o then .aborted
        else if os.all replyDelivered && replyDelivered o then
          .ready (os.map replyPayload ++ [replyPayload o]) else .pending := by
      simp only [pollOutcome, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
        List.all_append, List.all_cons, List.all_nil, Bool.and_true, List.map_append,
        List.map_cons, List.map_nil]
    rw [hs, pollOutcome]
    rcases o with _ | m | _ <;> cases os.any replyAborted <;> cases os.all replyDelivered <;> rfl

@[local fun_prop]
private theorem computable_otOutputEquiv :
    ComputableInPolyTime (otOutputEquiv (List Bool)) encOTBitsOutput (encSilentOption encBits) :=
  .of_eq fun _ => rfl

private theorem computable_replyAborted :
    ComputableInPolyTime replyAborted (encSilentOption encOTBitsOutput) encBool := by
  realize_ppt [replyAborted]

private theorem computable_replyDelivered :
    ComputableInPolyTime replyDelivered (encSilentOption encOTBitsOutput) encBool := by
  realize_ppt [replyDelivered]

private theorem computable_replyPayload :
    ComputableInPolyTime replyPayload (encSilentOption encOTBitsOutput) encBits := by
  realize_ppt [replyPayload]

private theorem oppt_callAll {k lim : γ → ℕ}
    {q : γ → ℕ → DynSessionCall ℕ 2 (OTInput (List Bool))}
    (hk : ComputableInPolyTime k encIn encUnary) (hlim : ComputableInPolyTime lim encIn encUnary)
    (hq : ComputableInPolyTime (fun p : γ × ℕ => q p.1 p.2) (encProd encIn encUnary)
      otDynPort.query) :
    IsOraclePPTOn encIn (encList (encSilentOption encOTBitsOutput)) fun a =>
      ProbOracleComp.lowerWith otIface (lim a) (callAll (k a) (q a)) := by
  simp only [callAll, ProbOracleComp.lowerWith, ProbOracleComp.simulate_mapM]
  exact IsOraclePPTOn.mapMWith (ComputableInPolyTime.range.comp hk)
    (otDynPort.isOraclePPTOn_netCall hq (hlim.comp (.fst _ _)))

private theorem computable_call {j : γ → ℕ} (i : Fin 2) {x : γ → OTInput (List Bool)}
    (hj : ComputableInPolyTime j encIn encUnary)
    (hx : ComputableInPolyTime x encIn encOTBitsInput) :
    ComputableInPolyTime
      (fun a => (⟨j a, i, x a⟩ : DynSessionCall ℕ 2 (OTInput (List Bool)))) encIn
      otDynPort.query :=
  ((ComputableInPolyTime.unary_to_binary.comp hj).prod
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) i).prod hx)).of_enc_eq fun _ => rfl

/-! ### Sampling and polling handlers -/

private theorem oppt_pure {f : StepCtx → HComNetR × HComHybridWordState}
    (hf : ComputableInPolyTime f encStepCtx encNetOut) :
    IsOraclePPTOn encStepCtx encNetOut fun x =>
      ProbOracleComp.lowerWith otIface x.replyBound (pure (f x)) :=
  otIface.isOraclePPTOn_lowerWith_pure hf

private theorem oppt_netStartCommitterSetup :
    IsOraclePPTOn encStepCtx encNetOut fun x => ProbOracleComp.lowerWith otIface x.replyBound
      (x.state.netStartCommitterSetup x.capVal x.secParam x.corrupted) := by
  simp only [HComHybridWordState.netStartCommitterSetup, sendStringOTLoop_eq, bind_assoc,
    pure_bind]
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) (oppt_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_sampleBind
    ((ComputableInPolyTime.uniformBits (by realize_ppt)).replicate
      (by realize_ppt [hComOTCount])) ?_
  refine otIface.isOraclePPTOn_lowerWith_bind
    (oppt_callAll (by realize_ppt [hComOTCount]) (by realize_ppt) ?_)
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine computable_call 0 (by realize_ppt) ?_
  have hmsgs : ComputableInPolyTime
      (fun p : ((StepCtx × List Bool) × List (List Bool)) × ℕ =>
        (⟨p.1.2.getD p.2 [], listXor (p.1.1.1.capVal + p.1.1.1.secParam)
          [p.1.2.getD p.2 [], p.1.1.2]⟩ : OTMessages (List Bool)))
      (encProd (encProd (encProd encStepCtx encBits) (encList encBits)) encUnary)
      encOTBitsMsgs := by
    realize_ppt
  exact ((ComputableInPolyTime.sumInl encOTBitsMsgs (encSilentOption encBool)).comp
    hmsgs).of_enc_eq fun _ => rfl

private theorem oppt_netStartVerifierSetup :
    IsOraclePPTOn encStepCtx encNetOut fun x => ProbOracleComp.lowerWith otIface x.replyBound
      (x.state.netStartVerifierSetup x.secParam x.corrupted) := by
  simp only [HComHybridWordState.netStartVerifierSetup, chooseStringOTLoop_eq, bind_assoc,
    pure_bind]
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) (oppt_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt [hComOTCount])) ?_
  refine otIface.isOraclePPTOn_lowerWith_bind
    (oppt_callAll (by realize_ppt [hComOTCount]) (by realize_ppt) ?_)
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine computable_call 1 (by realize_ppt) ?_
  have hbit : ComputableInPolyTime
      (fun p : (StepCtx × List Bool) × ℕ => some (p.1.2.getD p.2 false))
      (encProd (encProd encStepCtx encBits) encUnary) (encSilentOption encBool) := by
    realize_ppt
  exact ((ComputableInPolyTime.sumInr encOTBitsMsgs (encSilentOption encBool)).comp
    hbit).of_enc_eq fun _ => rfl

private theorem netSendSetupChallenge_eq (c κ : ℕ) (C : Finset (Fin 2)) (s : HComHybridWordState) :
    s.netSendSetupChallenge c κ C =
      if (1 : Fin 2) ∈ C then pure (.challenge none, s)
      else s.receiver.chal.elim
        (if s.receiver.aborted || s.receiver.delta.isNone then pure (.challenge none, s)
        else callAll (hComOTCount κ) (fun j => ⟨j, 1, .query⟩) >>= fun os =>
          if os.any replyAborted then
            pure (.challenge none, { s with receiver := { s.receiver with aborted := true } })
          else if os.all replyDelivered then
            ProbOracleComp.sample (OracleComp.replicate κ (uniformBits c)) >>= fun es =>
              pure (.challenge (some es),
                { s with receiver := { s.receiver with chal := some (os.map replyPayload, es) } })
          else pure (.challenge none, s))
        fun q => pure (.challenge (some q.2), s) := by
  simp only [HComHybridWordState.netSendSetupChallenge, pollStringOTLoop_eq, bind_assoc,
    pure_bind]
  refine if_congr Iff.rfl rfl ?_
  rcases s.receiver.chal with _ | ⟨_, _⟩
  · refine if_congr Iff.rfl rfl (congrArg _ (funext fun os => ?_))
    simp only [pollOutcome]
    split_ifs <;> rfl
  · rfl

private theorem oppt_netSendSetupChallenge :
    IsOraclePPTOn encStepCtx encNetOut fun x => ProbOracleComp.lowerWith otIface x.replyBound
      (x.state.netSendSetupChallenge x.capVal x.secParam x.corrupted) := by
  have ha := computable_replyAborted
  have hd := computable_replyDelivered
  have hp := computable_replyPayload
  simp only [netSendSetupChallenge_eq]
  refine otIface.isOraclePPTOn_lowerWith_ite (by realize_ppt) (oppt_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_optionCases (encProd (encList encBits) (encList encBits))
    (o := fun x : StepCtx => x.state.receiver.chal) (by realize_ppt)
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) (oppt_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_bind
    (oppt_callAll (by realize_ppt [hComOTCount]) (by realize_ppt)
      (computable_call 1 (by realize_ppt) (.const OTInput.query))) ?_
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  exact otIface.isOraclePPTOn_lowerWith_sampleBind
    ((ComputableInPolyTime.uniformBits (by realize_ppt)).replicate (by realize_ppt))
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))

/-! ### Dispatch over outer network queries -/

/-- Deterministic network transitions; the three queries with oracle calls are left inert. -/
private def pureStep (x : StepCtx) : HComNetQ → HComNetR × HComHybridWordState
  | .startCommitterSetup | .startVerifierSetup | .sendSetupChallenge => (.ack, x.state)
  | .sendSetupResponse es => x.state.netSendSetupResponse x.capVal x.secParam x.corrupted es
  | .verifySetup resp => x.state.netVerifySetup x.capVal x.secParam x.corrupted resp
  | .sendCommit id => x.state.netSendCommit x.corrupted id
  | .recvCommit id d => x.state.netRecvCommit x.capVal x.corrupted id d
  | .sendOpen ids => x.state.netSendOpen x.secParam x.corrupted ids
  | .recvOpen ids y tag => x.state.netRecvOpen x.secParam x.corrupted ids y tag

private theorem computable_pureStep : ComputableInPolyTime
    (fun p : StepCtx × HComNetQ => pureStep p.1 p.2) (encProd encStepCtx encHComNetQ) encNetOut :=
  have hstay : ComputableInPolyTime (fun p : StepCtx × Unit => (HComNetR.ack, p.1.state))
      (encProd encStepCtx encUnit) encNetOut := by realize_ppt
  (encHComNetQ_elim_polyTime hstay hstay hstay computable_netSendSetupResponse
    computable_netVerifySetup computable_netSendCommit computable_netRecvCommit
    computable_netSendOpen computable_netRecvOpen).of_enc_eq fun ⟨_, q⟩ => by cases q <;> rfl

/-- Handler selected by a network query; `3` stands for every deterministic transition. -/
private def netTag : HComNetQ → Fin 4
  | .startCommitterSetup => 0
  | .startVerifierSetup => 1
  | .sendSetupChallenge => 2
  | _ => 3

private theorem computable_netTag :
    ComputableInPolyTime netTag encHComNetQ (encFinEnum (Fin 4)) := by
  have h := encHComNetQ_elim_polyTime (encP := encUnit) (encE := encFinEnum (Fin 4))
    (g0 := fun _ => 0) (g1 := fun _ => 1) (g2 := fun _ => 2) (g3 := fun _ => 3) (g4 := fun _ => 3)
    (g5 := fun _ => 3) (g6 := fun _ => 3) (g7 := fun _ => 3) (g8 := fun _ => 3)
    (.const _) (.const _) (.const _) (.const _) (.const _) (.const _) (.const _) (.const _)
    (.const _)
  exact (h.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by
    cases q <;> rfl

private def netBranch (tag : Fin 4) (x : StepCtx × HComNetQ) :
    ProbOracleComp StringOTDynSpec (HComNetR × HComHybridWordState) :=
  match tag with
  | 0 => x.1.state.netStartCommitterSetup x.1.capVal x.1.secParam x.1.corrupted
  | 1 => x.1.state.netStartVerifierSetup x.1.secParam x.1.corrupted
  | 2 => x.1.state.netSendSetupChallenge x.1.capVal x.1.secParam x.1.corrupted
  | 3 => pure (pureStep x.1 x.2)

private theorem oppt_netHandle {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) encHComHybridWordState) hComNetPort.query)
      (encProd hComNetPort.reply encHComHybridWordState)
      fun x : (PPTParam 2 × HComHybridWordState) × HComNetQ =>
        ProbOracleComp.lowerWith otIface x.1.1.replyBound
          (x.1.2.netHandle (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2) := by
  have hbranch (tag : Fin 4) : IsOraclePPTOn (encProd encStepCtx encHComNetQ) encNetOut
      fun x => ProbOracleComp.lowerWith otIface x.1.replyBound (netBranch tag x) := by
    fin_cases tag
    · exact oppt_netStartCommitterSetup.preprocess (.fst _ _)
    · exact oppt_netStartVerifierSetup.preprocess (.fst _ _)
    · exact oppt_netSendSetupChallenge.preprocess (.fst _ _)
    · exact otIface.isOraclePPTOn_lowerWith_pure computable_pureStep
  have htag := computable_netTag
  have hdisp := IsOraclePPTOn.finite_cases (tag := fun x : StepCtx × HComNetQ => netTag x.2)
    (htag.comp (.snd _ _)) hbranch
  have hprep : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComHybridWordState) × HComNetQ =>
        ((⟨x.1.1.secParam, cap x.1.1.secParam, x.1.1.replyBound, x.1.1.corrupted, x.1.2⟩ :
          StepCtx), x.2))
      (encProd (encProd (encPPTParam 2) encHComHybridWordState) encHComNetQ)
      (encProd encStepCtx encHComNetQ) := by
    realize_ppt
  exact (hdisp.preprocess hprep).congr fun ⟨⟨_, _⟩, q⟩ _ _ _ => by cases q <;> rfl

end

end Cslib.Crypto.Protocols.UC.HCom

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability HCom

/-! ### Strict-PPT certificate for `hComHybrid0Word` -/

private theorem stepParty_eq_ite (c : ℕ) (C : Finset (Fin 2)) (q : Fin 2 × HComInput)
    (s : HComHybridWordState) :
    s.stepParty c C q.1 q.2 = if q.1 ∈ C then (none, s) else s.stepParty c ∅ q.1 q.2 := by
  rcases q with ⟨i, x⟩
  fin_cases i <;> simp only [HComHybridWordState.stepParty] <;> split_ifs <;> simp_all

private theorem computable_stepParty {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime
      (fun x : (PPTParam 2 × HComHybridWordState) × (Fin 2 × HComInput) =>
        if x.2.1 ∈ x.1.1.corrupted then (none, x.1.2)
        else x.1.2.stepParty (cap x.1.1.secParam) ∅ x.2.1 x.2.2)
      (encProd (encProd (encPPTParam 2) encHComHybridWordState) hcomPartyPort.query)
      (encProd hcomPartyPort.reply encHComHybridWordState) := by
  change ComputableInPolyTime _
    (encProd (encProd (encPPTParam 2) encHComHybridWordState)
      (encProd (encFinEnum (Fin 2)) encHComInput))
    (encProd (encSilentOption encHComOutput) encHComHybridWordState)
  simp only [HComHybridWordState.stepParty, Finset.notMem_empty, ↓reduceIte]
  let encIn := encProd (encProd (encPPTParam 2) encHComHybridWordState)
    (encProd (encFinEnum (Fin 2)) encHComInput)
  have hsend := computable_stepInput (encIn := encIn) (c := fun x => cap x.1.1.secParam)
    (x := fun x => x.2.2) (st := fun x => x.1.2.sender)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hpoll := computable_poll (encIn := encIn) (x := fun x => x.2.2)
    (st := fun x => x.1.2.receiver) (by realize_ppt) (by realize_ppt)
  realize_ppt

private theorem exists_delivered_length_bound :
    ∃ cR dR : ℕ, ∀ (q : DynSessionCall ℕ 2 (OTInput (List Bool))) (lim : ℕ) (u : List Bool),
      u.length ≤ lim → ∀ m, otIface.decodeReply q u = some (.delivered m) →
        m.length ≤ cR * (lim + 1) ^ dR := by
  obtain ⟨cR, dR, hR⟩ := otDynPort.exists_decodeReply_length_bound
  refine ⟨cR, dR, fun q lim u hu m hm => ?_⟩
  have h := hR lim u hu
  have hm' : otDynPort.replyDecoder.decode u = some (.delivered m) := hm
  have hlen : (otDynPort.reply (some (.delivered m))).length = m.length + 2 := rfl
  rw [hm', hlen] at h
  exact (Nat.le_add_right _ 2).trans h

/-- **Strict PPT of the word-state hybrid commitment protocol:** in the two-party word-port UC
model over `hcomPartyPort`, `hComNetPort`, and the string-OT party port `fotFixedLenPartyPort`,
`hComHybrid0Word cap` is uniform strict PPT whenever `cap` is computable in polynomial time from
unary `κ` to unary. -/
theorem hComHybrid0Word_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComHybrid0Word cap).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort := by
  obtain ⟨cR, dR, hR⟩ := exists_delivered_length_bound
  let b (p : PPTParam 2) : ℕ := 64 * ((p.secParam + 1) *
    (cap p.secParam + p.secParam + cR * (p.replyBound + 1) ^ dR + 1))
  have hb : PolyBounded (fun p => (encPPTParam 2 p).length) b := by
    have hc : ComputableInPolyTime b (encPPTParam 2) encUnary := by
      dsimp only [b]
      realize_ppt
    exact hc.polyBounded_length.mono fun p => by simp
  exact ⟨.ofDecoder hComHybridWordStateDecoder hcomPartyPort hComNetPort {}
    (fun κ C => (hComHybrid0Word cap κ C).handle)
    (fun κ q s => s.stepParty (cap κ) ∅ q.1 q.2) 16 b hb
    (fun κ C q s => (congrArg pure (stepParty_eq_ite (cap κ) C q s)).trans (apply_ite pure _ _ _))
    (computable_stepParty hcap) (oppt_netHandle hcap)
    (fun p q s => by
      rw [← Nat.add_assoc]
      exact length_hComHybrid0Word_handle_le cap p.secParam ∅ _
        (fun q u hu => hR q p.replyBound u hu) (.inl q) s
        ((OracleComp.supportWith_pure _ _).ge rfl))
    (fun p q s y hy => by
      rw [← Nat.add_assoc]
      exact length_hComHybrid0Word_handle_le cap p.secParam p.corrupted _
        (fun q u hu => hR q p.replyBound u hu) (.inr q) s hy)⟩

/-! ### Instantiation checks -/

/- The premise on `cap` holds for a constant and for the linear capacity `κ ↦ κ`. -/
private example :
    (hComHybrid0Word fun _ => 4).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort ∧
      (hComHybrid0Word id).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort :=
  ⟨hComHybrid0Word_isPPT (.const 4), hComHybrid0Word_isPPT .id'⟩

/- The certificate applies to the hybrid protocol called by `hComProtocol0Word`, whose composition
keeps the UC output distribution of `hComProtocol0`. -/
private example (A : ExecAdversary 2 HComInput HComOutput
      (DynNetQ ℕ HComNetQ (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (HComNetR ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) HComNetQ HComNetR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput HComNetQ HComNetR) (κ : ℕ)
    (z : List Bool) :
    (hComHybrid0Word id).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort ∧
      (exec (hComProtocol0Word id) A C Z κ z).eval = (exec (hComProtocol0 id) A C Z κ z).eval :=
  ⟨hComHybrid0Word_isPPT .id', eval_exec_hComProtocol0Word_eq id A C Z κ z⟩

end Cslib.Crypto.Protocols.UC

end
