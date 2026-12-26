/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.PurePolyTime
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Handler Certificates for `authGMWSimWord`

Certifies uniform strict oracle polynomial time (`IsOraclePPTOn`) over
`WordInterface.net (authGMWIdealNetPort n)` for the single-activation handler
`AuthGMWSimWordState.handleWord` and the decoded word-level handler `wordHandle` of the
straight-line `n`-party dummy-adversary simulator `authGMWSimWord n cap` (#1212).

All pure deterministic transitions, peer collectors, readiness predicates, and corrupt-party vote
helpers are reused directly from the companion pure polynomial-time module, while coin-tossing
(`unifBool`) and ideal-oracle-calling (`qIdealBack`, `qIdealParty`, `forCorrupt`) branches of
`simNetWord` and `simSubWord` are certified via `WordInterface.isOraclePPTOn_lowerWith_*`,
`WordPort.lowerWith_*`, `IsOraclePPTOn.finite_cases`, and `realize_ppt`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.isOraclePPTOn_authGMWSimWord_wordHandle`:
  word-level `wordHandle` uniform strict oracle-PPT certificate for `authGMWSimWord n cap` over
  `authGMWIdealNetPort n`, `authGMWRealNetPort n`, and `authGMWSimWordStateDecoder n`.

## Scope and guarantees

All certificates hold for every fixed constant party count `n ≥ 1` (`[NeZero n]`, including
`n = 1` where `pairCount 1 = 0`) and any `cap : ℕ → ℕ` satisfying
`ComputableInPolyTime cap encUnary encNat`, in this library's static-corruption, pull-based
word-port UC model (`WordInterface.lean`, `PPT.lean`, `HetMultiSession.lean`). State growth bounds
and full `PPTCertificate` assembly remain separate modules under #1212; no equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

open Turing.MultiTapeTM Cslib.Probability
open AuthGMWSim (IdealNetSpec pivot? isPivot isPad1MulId wireVote openVote qIdealParty qIdealBack
  forCorrupt)
open AuthGMWWordState (HybridState PartyState wireOpAsInput wireOpAsAnd syncSlotReady syncLocalBit
  allOpenStarted encHybridState encPartyState)
open scoped Cslib.Crypto.Protocols.UC AuthGMWWordState AuthGMWSimWordState

/-! ### Activation context, query encoders, and oracle-PPT combinators -/

private structure SimCtx (n : ℕ) : Type where
  param : PPTParam n
  capVal : ℕ
  state : AuthGMWSimWordState n

noncomputable section

private enc_structure encSimCtx (n : ℕ) : SimCtx n where
  param : (encPPTParam n),
  capVal : encNat,
  state : (encAuthGMWSimWordState n)

private abbrev idealIface (n : ℕ) [NeZero n] : WordInterface (IdealNetSpec n) :=
  WordInterface.net (authGMWIdealNetPort n)

private abbrev low (n : ℕ) [NeZero n] {α : Type} (b : ℕ) (p : ProbOracleComp (IdealNetSpec n) α) :
    FunctionOracleComp Unit α :=
  ProbOracleComp.lowerWith (idealIface n) b p

private abbrev encNetOut (n : ℕ) : (AuthGMWNetR × AuthGMWSimWordState n) ↪ List Bool :=
  encProd encAuthGMWNetR (encAuthGMWSimWordState n)

private abbrev encRealOut (n : ℕ) [NeZero n] :
    (AuthGMWRealR n × AuthGMWSimWordState n) ↪ List Bool :=
  encProd (authGMWRealNetPort n).reply (encAuthGMWSimWordState n)

private theorem computable_mhShareBits {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {κ w : γ → ℕ} {mh : γ → MultiHComWordState}
    (hκ : ComputableInPolyTime κ eg encUnary) (hw : ComputableInPolyTime w eg encNat)
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState) :
    ComputableInPolyTime (fun a k => mhBitWord (mh a) k (mpGMWMultiSlot n (κ a) (w a) .share))
      eg (encFinFn n encBool) :=
  ComputableInPolyTime.finFn fun k => by
    have hk : ComputableInPolyTime (fun _ : γ => k) eg (encFinEnum (Fin n)) := .const k
    realize_ppt

private theorem qIdealBack_bind {n : ℕ} {γ : Type} (bq : AuthGMWBackQ n)
    (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) γ) :
    qIdealBack bq >>= k =
      queryNet (NetQ := RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR n)) (.inr bq) >>=
        fun r => k (r.elim (fun _ => .ack) id) :=
  (bind_assoc _ _ _).trans <| congrArg _ <| funext fun r => by cases r <;> exact pure_bind _ _

private theorem qIdealParty_bind {n : ℕ} {γ : Type} (i : Fin n) (x : AuthGMWInput n)
    (k : Option AuthGMWOutput → ProbOracleComp (IdealNetSpec n) γ) :
    qIdealParty i x >>= k =
      queryNet (NetQ := RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR n)) (.inl (i, x)) >>=
        fun r => k (r.elim id fun _ => none) :=
  (bind_assoc _ _ _).trans <| congrArg _ <| funext fun r => by cases r <;> exact pure_bind _ _

private theorem oppt_qIdealBack {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ} {bq : α → AuthGMWBackQ n}
    {k : α → AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hbq : ComputableInPolyTime bq ea (authGMWBackPort n).query)
    (hk : ∀ br, IsOraclePPTOn ea ec fun a => low n (lim a) (k a br)) :
    IsOraclePPTOn ea ec fun a => low n (lim a) (qIdealBack (bq a) >>= k a) := by
  have := finite_authGMWBackR n
  have := finite_authGMWOutput
  have hq : ComputableInPolyTime
      (fun a => (.inr (bq a) : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))) ea
      (authGMWIdealNetPort n).query := by
    unfold authGMWIdealNetPort WordPort.sum
    realize_ppt
  exact ((authGMWIdealNetPort n).lowerWith_queryBind hlim hq
    fun r => hk (r.elim (fun _ => .ack) id)).of_eq fun a => by rw [qIdealBack_bind]

private theorem oppt_qIdealParty {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {pi : α → Fin n} {px : α → AuthGMWInput n}
    {k : α → Option AuthGMWOutput → ProbOracleComp (IdealNetSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hpi : ComputableInPolyTime pi ea (encFinEnum (Fin n)))
    (hpx : ComputableInPolyTime px ea (authGMWInputPort n).query)
    (hk : ∀ o, IsOraclePPTOn ea ec fun a => low n (lim a) (k a o)) :
    IsOraclePPTOn ea ec fun a => low n (lim a) (qIdealParty (pi a) (px a) >>= k a) := by
  have := finite_authGMWBackR n
  have := finite_authGMWOutput
  have hq : ComputableInPolyTime
      (fun a => (.inl (pi a, px a) : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))) ea
      (authGMWIdealNetPort n).query := by
    unfold authGMWIdealNetPort WordPort.sum authGMWPartyPort WordPort.party
    realize_ppt
  exact ((authGMWIdealNetPort n).lowerWith_queryBind hlim hq
    fun r => hk (r.elim id fun _ => none)).of_eq fun a => by rw [qIdealParty_bind]

private theorem oppt_forCorruptBack {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {C : α → Finset (Fin n)} {f : α → Fin n → AuthGMWInput n} {bq : α → AuthGMWBackQ n}
    {k : α → ProbOracleComp (IdealNetSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hC : ComputableInPolyTime C ea (encFinite (Finset (Fin n))))
    (hf : ∀ j : Fin n, ComputableInPolyTime (fun a => f a j) ea (authGMWInputPort n).query)
    (hbq : ComputableInPolyTime bq ea (authGMWBackPort n).query)
    (hk : IsOraclePPTOn ea ec fun a => low n (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      low n (lim a) (forCorrupt (C a) (f a) >>= fun _ => qIdealBack (bq a) >>= fun _ => k a) := by
  refine (idealIface n).isOraclePPTOn_lowerWith_bind (eb := encUnit) ?_
    ((oppt_qIdealBack hlim hbq fun _ => hk).preprocess (.fst ea encUnit))
  refine (idealIface n).isOraclePPTOn_lowerWith_foldlM_const (List.finRange n) (.const ())
    fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : α × Unit => j) (encProd ea encUnit)
      (encFinEnum (Fin n)) := .const j
  exact (authGMWIdealNetPort n).lowerWith_ite (by realize_ppt)
    (oppt_qIdealParty (by realize_ppt) hj ((hf j).comp (.fst ea encUnit)) fun _ =>
      (authGMWIdealNetPort n).lowerWith_pure (.const ()))
    ((authGMWIdealNetPort n).lowerWith_pure (.const ()))

private theorem oppt_sampleBoolPure {n : ℕ} [NeZero n] {α β : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {lim : α → ℕ} {f : α → Bool → β}
    (hf : ComputableInPolyTime (fun p : α × Bool => f p.1 p.2) (encProd ea encBool) eb) :
    IsOraclePPTOn ea eb fun a =>
      low n (lim a) (do let b ← ProbOracleComp.sample unifBool; pure (f a b)) :=
  (idealIface n).isOraclePPTOn_lowerWith_sampleBool eval_unifBool
    ((authGMWIdealNetPort n).lowerWith_pure hf)

private theorem oppt_mapAck {n : ℕ} [NeZero n] {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {p : α → ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    (hp : IsOraclePPTOn ea (encAuthGMWSimWordState n) fun a => low n (lim a) (p a)) :
    IsOraclePPTOn ea (encNetOut n) fun a =>
      low n (lim a) ((fun s' => (AuthGMWNetR.ack, s')) <$> p a) :=
  ((authGMWIdealNetPort n).lowerWith_bind (k := fun _ s' => pure (AuthGMWNetR.ack, s')) hp
    ((authGMWIdealNetPort n).lowerWith_pure (by realize_ppt))).of_eq fun a => by
      simp only [map_eq_bind_pure_comp, Function.comp_def]
      rfl

/-! ### Per-command oracle-PPT certificates for `simNetWord` -/

private abbrev SacArg (n : ℕ) : Type := Fin n × ℕ × ℕ
private abbrev encSacArg (n : ℕ) : SacArg n ↪ List Bool :=
  encProd (encFinEnum (Fin n)) (encProd encNat encNat)

private theorem oppt_simStartWireWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encProd (encFinEnum (Fin n))
        (encProd encNat (encAuthGMWWireOp n))))
      (encAuthGMWSimWordState n) fun x =>
        low n x.1.param.replyBound
          (simStartWireWord x.1.param.secParam x.1.capVal x.1.param.corrupted
            x.2.1 x.2.2.1 x.2.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simStartWireWord]
  exact port.lowerWith_ite (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
    (port.lowerWith_cond (by realize_ppt)
      (oppt_qIdealBack (by realize_ppt) (by realize_ppt) fun br => by
        have hbr : ComputableInPolyTime (fun _ : SimCtx n × (Fin n × ℕ × AuthGMWWireOp n) => br)
            (encProd (encSimCtx n) (encProd (encFinEnum (Fin n))
              (encProd encNat (encAuthGMWWireOp n))))
            (authGMWBackPort n).reply := .const br
        exact port.lowerWith_pure (by realize_ppt))
      (port.lowerWith_pure (by realize_ppt)))

private theorem oppt_simSacStartWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encSacArg n)) (encAuthGMWSimWordState n) fun x =>
      low n x.1.param.replyBound
        (simSacStartWord x.1.param.secParam x.1.capVal x.1.param.corrupted
          x.2.1 x.2.2.1 x.2.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simSacStartWord]
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  option_match_to_elim
  refine (idealIface n).isOraclePPTOn_lowerWith_optionCases (encProd encNat encNat)
    (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  exact port.lowerWith_cond (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
    (oppt_sampleBoolPure (by realize_ppt))

private theorem oppt_simSacCommitCoinWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encSacArg n)) (encAuthGMWSimWordState n) fun x =>
      low n x.1.param.replyBound
        (simSacCommitCoinWord x.1.param.secParam x.1.capVal x.1.param.corrupted
          x.2.1 x.2.2.1 x.2.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simSacCommitCoinWord]
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  option_match_to_elim
  refine (idealIface n).isOraclePPTOn_lowerWith_optionCases (encProd encNat encNat)
    (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  exact port.lowerWith_cond (by realize_ppt)
    (port.lowerWith_cond (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
      (oppt_sampleBoolPure (by realize_ppt)))
    (port.lowerWith_pure (by realize_ppt))

private theorem oppt_simSacOpenCoinWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encSacArg n)) (encAuthGMWSimWordState n) fun x =>
      low n x.1.param.replyBound
        (simSacOpenCoinWord x.1.param.secParam x.1.capVal x.1.param.corrupted
          x.2.1 x.2.2.1 x.2.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simSacOpenCoinWord]
  exact port.lowerWith_cond (by realize_ppt)
    (port.lowerWith_cond (by realize_ppt) (oppt_sampleBoolPure (by realize_ppt))
      (port.lowerWith_pure (by realize_ppt)))
    (port.lowerWith_pure (by realize_ppt))

private theorem oppt_simSacOpenDWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encSacArg n)) (encAuthGMWSimWordState n) fun x =>
      low n x.1.param.replyBound
        (simSacOpenDWord x.1.param.secParam x.1.capVal x.1.param.corrupted
          x.2.1 x.2.2.1 x.2.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simSacOpenDWord]
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  option_match_to_elim
  refine (idealIface n).isOraclePPTOn_lowerWith_optionCases (encProd encNat encNat)
    (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  refine (idealIface n).isOraclePPTOn_lowerWith_optionCases encBool
    (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  exact port.lowerWith_cond (by realize_ppt) (oppt_sampleBoolPure (by realize_ppt))
    (port.lowerWith_pure (by realize_ppt))

private theorem oppt_simSyncCommitMaskWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encAuthGMWSyncKey n)) (encNetOut n) fun x =>
      low n x.1.param.replyBound
        (simSyncCommitMaskWord x.1.param.secParam x.1.capVal x.1.param.corrupted x.2 x.1.state) :=
  let port := authGMWIdealNetPort n
  port.lowerWith_ite (by realize_ppt)
    (port.lowerWith_cond (by realize_ppt)
      (port.lowerWith_cond (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
        (oppt_sampleBoolPure (by realize_ppt)))
      (port.lowerWith_pure (by realize_ppt)))
    (port.lowerWith_pure (by realize_ppt))

private theorem oppt_simSyncChallengeWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encProd (encAuthGMWSyncKey n) encBool)) (encNetOut n)
      fun x => low n x.1.param.replyBound
        (simSyncChallengeWord x.1.param.secParam x.1.capVal x.1.param.corrupted
          x.2.1 x.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simSyncChallengeWord]
  exact port.lowerWith_ite (by realize_ppt)
    (port.lowerWith_cond (by realize_ppt)
      (port.lowerWith_ite (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
        (port.lowerWith_cond (by realize_ppt [syncChalReadyWord, mhReplyWord])
          (oppt_sampleBoolPure (by realize_ppt)) (port.lowerWith_pure (by realize_ppt))))
      (port.lowerWith_pure (by realize_ppt)))
    (port.lowerWith_pure (by realize_ppt))

private theorem oppt_simSyncRespondWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encProd (encAuthGMWSyncKey n) encBool)) (encNetOut n)
      fun x => low n x.1.param.replyBound
        (simSyncRespondWord x.1.param.secParam x.1.capVal x.1.param.corrupted
          x.2.1 x.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simSyncRespondWord]
  refine port.lowerWith_ite (by realize_ppt)
    (port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt)))
    (port.lowerWith_pure (by realize_ppt))
  option_match_to_elim
  refine (idealIface n).isOraclePPTOn_lowerWith_optionCases encBool
    (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  exact port.lowerWith_ite (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
    (port.lowerWith_cond (by realize_ppt)
      (port.lowerWith_cond (by realize_ppt) (oppt_sampleBoolPure (by realize_ppt))
        (port.lowerWith_pure (by realize_ppt)))
      (port.lowerWith_pure (by realize_ppt)))

private theorem oppt_simFinalizeWireWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encProd encNat (encAuthGMWWireOp n)))
      (encAuthGMWSimWordState n) fun x =>
        low n x.1.param.replyBound
          (simFinalizeWireWord x.1.param.secParam x.1.capVal x.1.param.corrupted
            x.2.1 x.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simFinalizeWireWord]
  option_match_to_elim
  refine (idealIface n).isOraclePPTOn_lowerWith_optionCases (encFinEnum (Fin n))
    (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  exact oppt_forCorruptBack (by realize_ppt) (by realize_ppt)
    (fun j => computable_corruptWireVoteWord (by realize_ppt) (by realize_ppt) (.const j)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (by realize_ppt) (port.lowerWith_pure (by realize_ppt))

private abbrev OpenArg (n : ℕ) : Type := Fin n × ℕ × Fin n
private abbrev encOpenArg (n : ℕ) : OpenArg n ↪ List Bool :=
  encProd (encFinEnum (Fin n)) (encProd encNat (encFinEnum (Fin n)))

private theorem oppt_simStartOpenWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encOpenArg n)) (encAuthGMWSimWordState n) fun x =>
      low n x.1.param.replyBound
        (simStartOpenWord x.1.param.secParam x.1.capVal x.1.param.corrupted
          x.2.1 x.2.2.1 x.2.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simStartOpenWord]
  refine port.lowerWith_ite (by realize_ppt)
    (port.lowerWith_cond (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
      (port.lowerWith_pure (by realize_ppt)))
    (port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt)))
  refine oppt_qIdealBack (by realize_ppt) (by realize_ppt) fun br => ?_
  have hbr : ComputableInPolyTime (fun _ : SimCtx n × OpenArg n => br)
      (encProd (encSimCtx n) (encOpenArg n)) (authGMWBackPort n).reply := .const br
  exact port.lowerWith_cond (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
    (port.lowerWith_pure (by realize_ppt))

private theorem oppt_simSendOpenWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encOpenArg n)) (encAuthGMWSimWordState n) fun x =>
      low n x.1.param.replyBound
        (simSendOpenWord x.1.param.secParam x.1.capVal x.1.param.corrupted
          x.2.1 x.2.2.1 x.2.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simSendOpenWord]
  refine port.lowerWith_ite (by realize_ppt)
    (port.lowerWith_ite (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
      (port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))))
    (port.lowerWith_pure (by realize_ppt))
  option_match_to_elim
  refine (idealIface n).isOraclePPTOn_lowerWith_optionCases encBool (by realize_ppt)
    (port.lowerWith_cond (by realize_ppt) (port.lowerWith_ite (by realize_ppt) ?_
      (oppt_sampleBoolPure (by realize_ppt))) (port.lowerWith_pure (by realize_ppt)))
    (port.lowerWith_pure (by realize_ppt))
  have _ := computable_mhShareBits (n := n)
    (eg := encProd (encProd (encSimCtx n) (encOpenArg n)) encBool)
    (κ := fun z => z.1.1.param.secParam) (w := fun z => z.1.2.2.1) (mh := fun z => z.1.1.state.mh)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact oppt_forCorruptBack (by realize_ppt) (by realize_ppt) (fun _ => by realize_ppt)
    (by realize_ppt) (oppt_qIdealParty (by realize_ppt) (by realize_ppt) (by realize_ppt)
      fun _ => port.lowerWith_pure (by realize_ppt))

private theorem oppt_simFinalizeOpenWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encProd encNat (encFinEnum (Fin n))))
      (encAuthGMWSimWordState n) fun x =>
        low n x.1.param.replyBound
          (simFinalizeOpenWord x.1.param.secParam x.1.capVal x.1.param.corrupted
            x.2.1 x.2.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  dsimp only [simFinalizeOpenWord]
  refine port.lowerWith_ite (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
    (port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt)))
  option_match_to_elim
  exact (idealIface n).isOraclePPTOn_lowerWith_optionCases encBool (by realize_ppt)
    (oppt_forCorruptBack (by realize_ppt) (by realize_ppt) (fun _ => by realize_ppt)
      (by realize_ppt) (port.lowerWith_pure (by realize_ppt)))
    (port.lowerWith_pure (by realize_ppt))

private theorem oppt_simAbortWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) encUnit) (encAuthGMWSimWordState n) fun x =>
      low n x.1.param.replyBound (simAbortWord x.1.param.corrupted x.1.state) := by
  let port := authGMWIdealNetPort n
  have hne : ComputableInPolyTime
      (fun x : SimCtx n × Unit => decide x.1.param.corrupted.Nonempty)
      (encProd (encSimCtx n) encUnit) encBool :=
    (ComputableInPolyTime.of_finite (fun S : Finset (Fin n) => decide S.Nonempty)).comp
      (by realize_ppt)
  dsimp only [simAbortWord]
  exact port.lowerWith_ite hne
    (port.lowerWith_cond (by realize_ppt) (port.lowerWith_pure (by realize_ppt))
      (oppt_qIdealBack (by realize_ppt) (.const (AuthGMWBackQ.abort : AuthGMWBackQ n)) fun _ =>
        port.lowerWith_pure (by realize_ppt)))
    (port.lowerWith_pure (by realize_ppt))

/-! ### Grouped dispatch for `simNetWord` -/

private theorem oppt_sacAck {n : ℕ} [NeZero n]
    {b : SimCtx n × SacArg n → ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    (hb : IsOraclePPTOn (encProd (encSimCtx n) (encSacArg n)) (encAuthGMWSimWordState n)
      fun x => low n x.1.param.replyBound (b x)) :
    IsOraclePPTOn (encProd (encSimCtx n) (encAuthGMWNetQSacPayload n)) (encNetOut n) fun x =>
      low n x.1.param.replyBound
        (if x.2.2.1 ∈ x.1.param.corrupted then pure (.ack, x.1.state)
          else (AuthGMWNetR.ack, ·) <$> b (x.1, x.2.2)) :=
  (authGMWIdealNetPort n).lowerWith_ite (by realize_ppt)
    ((authGMWIdealNetPort n).lowerWith_pure (by realize_ppt))
    (oppt_mapAck (hb.preprocess (prepare := fun x : SimCtx n × AuthGMWNetQSacPayload n =>
      (x.1, x.2.2)) (by realize_ppt)))

private theorem oppt_simNetSac (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (encAuthGMWNetQSacPayload n)) (encNetOut n) fun x =>
      low n x.1.param.replyBound
        (simNetWord x.1.param.secParam x.1.capVal x.1.param.corrupted
          ((authGMWNetQEquiv n).symm (.inr (.inl x.2))) x.1.state) := by
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin 7))
    (tag := fun x : SimCtx n × AuthGMWNetQSacPayload n => x.2.1)
    (branch := fun tag x => low n x.1.param.replyBound
      (simNetWord x.1.param.secParam x.1.capVal x.1.param.corrupted
        ((authGMWNetQEquiv n).symm (.inr (.inl (tag, x.2.2)))) x.1.state))
    (by realize_ppt) fun tag => ?_
  fin_cases tag
  · exact oppt_sacAck (oppt_simSacStartWord n)
  · exact (authGMWIdealNetPort n).lowerWith_pure (by realize_ppt)
  · exact oppt_sacAck (oppt_simSacCommitCoinWord n)
  · exact oppt_sacAck (oppt_simSacOpenCoinWord n)
  · exact oppt_sacAck (oppt_simSacOpenDWord n)
  · exact (authGMWIdealNetPort n).lowerWith_pure (by realize_ppt)
  · exact (authGMWIdealNetPort n).lowerWith_pure (by realize_ppt)

private theorem oppt_simNetWord (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encProd (encSimCtx n) (authGMWNetPort n).query) (encNetOut n) fun x =>
      low n x.1.param.replyBound
        (simNetWord x.1.param.secParam x.1.capVal x.1.param.corrupted x.2 x.1.state) :=
  let p := authGMWIdealNetPort n
  IsOraclePPTOn.transport_snd (authGMWNetQEquiv n) (eb' := encAuthGMWNetQPayload n)
    (ComputableInPolyTime.of_eq fun _ => rfl) <| .of_sum_snd
    (.of_sum_snd (p.lowerWith_pure (by realize_ppt))
      (.of_sum_snd (oppt_mapAck (oppt_simStartWireWord n))
        (.of_sum_snd (p.lowerWith_pure (by realize_ppt)) (p.lowerWith_pure (by realize_ppt)))))
    (.of_sum_snd (oppt_simNetSac n) (.of_sum_snd
      (.of_sum_snd (oppt_simSyncCommitMaskWord n) (.of_sum_snd (oppt_simSyncChallengeWord n)
        (.of_sum_snd (oppt_simSyncRespondWord n) (p.lowerWith_pure (by realize_ppt)))))
      (.of_sum_snd (oppt_mapAck (oppt_simFinalizeWireWord n))
        (.of_sum_snd (oppt_mapAck (oppt_simStartOpenWord n))
          (.of_sum_snd (oppt_mapAck (oppt_simSendOpenWord n))
            (.of_sum_snd (oppt_mapAck (oppt_simFinalizeOpenWord n))
              (oppt_mapAck (oppt_simAbortWord n))))))))

/-! ### Simulated subroutine handler `simSubWord` -/

private theorem isPPTOn_simPairBackdoorWord (n : ℕ) (e : Fin (pairCount n)) :
    IsPPTOn (encProd (encProd (encPPTParam n) encHComMulWordState) encHComMulBackdoor)
      (encProd encHComMulBackR encHComMulWordState) fun z =>
        simPairBackdoorWord z.1.1.secParam z.1.1.corrupted e z.2 z.1.2 := by
  let encIn := encProd (encProd (encPPTParam n) encHComMulWordState) encHComMulBackdoor
  let encOut := encProd encHComMulBackR encHComMulWordState
  let step (z : (PPTParam n × HComMulWordState) × HComMulBackdoor) (v : Bool) :=
    let args := (hcomMulBackdoorComputeMulArgs z.2).getD (0, false)
    ((.ack : HComMulBackR),
      simPairComputeMulWith z.1.1.secParam z.1.1.corrupted e v args.1 args.2 z.1.2)
  have hcm : ComputableInPolyTime (fun p => step p.1 p.2) (encProd encIn encBool) encOut := by
    have _ : ComputableInPolyTime (fun _ => e) (encProd encIn encBool)
        (encFinEnum (Fin (pairCount n))) := .const e
    realize_ppt [step]
  have hcond : ComputableInPolyTime
      (fun z : (PPTParam n × HComMulWordState) × HComMulBackdoor =>
        !z.1.2.corrupt0 && !z.1.2.corrupt1 && !(isPivot z.1.1.corrupted (pair0 e) &&
          isPad1MulId z.1.1.secParam ((hcomMulBackdoorComputeMulArgs z.2).getD (0, false)).1))
      encIn encBool := by
    have _ : ComputableInPolyTime (fun _ => pair0 e) encIn (encFinEnum (Fin n)) := .const _
    realize_ppt
  refine (IsPPTOn.cond (condition := fun z => (hcomMulBackdoorComputeMulArgs z.2).isSome)
    (by realize_ppt)
    (IsPPTOn.cond hcond
      (((isPPTOn_uniform_bool encIn).congr (program' := fun _ => unifBool)
        fun _ => by rw [ProbComp.eval_uniform, eval_unifBool]).bind_with
        (second := fun z v => pure (step z v)) hcm.isPPTOn)
      (hcm.comp (ComputableInPolyTime.id'.prod (.const false))).isPPTOn)
    (computable_hcomMulWord_stepBackdoorWith.comp
      (by realize_ppt : ComputableInPolyTime
        (fun z : (PPTParam n × HComMulWordState) × HComMulBackdoor => ((z.2, z.1.2), false))
        encIn (encProd (encProd encHComMulBackdoor encHComMulWordState) encBool))).isPPTOn).congr
    fun ⟨⟨_, _⟩, q⟩ => by cases q <;> rfl

private theorem isPPTOn_simPairRoutedWord (n : ℕ) [NeZero n] (e : Fin (pairCount n)) :
    IsPPTOn
      (encProd (encProd (encPPTParam n) encHComMulWordState) (authGMWSubNetPort n e.succ).query)
      (encProd (authGMWSubNetPort n e.succ).reply encHComMulWordState) fun x =>
        simPairRoutedWord x.1.1.secParam x.1.1.corrupted e x.2 x.1.2 :=
  (IsPPTOn.sumElimSnd
    ((computable_routedPairInWord
      (eg := encProd (encProd (encPPTParam n) encHComMulWordState)
        (authGMWSubPartyPort n e.succ).query)
      (C := fun x : (PPTParam n × HComMulWordState) × (Fin n × HComMulInput) => x.1.1.corrupted)
      (q := Prod.snd) (s := fun x => x.1.2)
      (by realize_ppt) (.const e) (by realize_ppt) (by realize_ppt)).isPPTOn.congr
      (program' := fun x => simPairRoutedWord x.1.1.secParam x.1.1.corrupted e (.inl x.2) x.1.2)
      fun ⟨⟨_, _⟩, i, _⟩ => by
        dsimp only [simPairRoutedWord]
        split_ifs
        · cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i <;> rfl
        · rfl)
    (((isPPTOn_simPairBackdoorWord n e).map (by realize_ppt : ComputableInPolyTime
      (fun r : HComMulBackR × HComMulWordState =>
        ((.inr r.1 : RoutedNetR HComMulOutput HComMulBackR), r.2)) _
      (encProd (encSum (encSilentOption encHComMulOutput) encHComMulBackR)
        encHComMulWordState))).congr
      (program' := fun x => simPairRoutedWord x.1.1.secParam x.1.1.corrupted e (.inr x.2) x.1.2)
      fun _ => by simp only [simPairRoutedWord, map_eq_bind_pure_comp, Function.comp_def])).congr
    fun ⟨_, sq⟩ => by cases sq <;> rfl

@[local fun_prop] private theorem computable_realR_net {n : ℕ} [NeZero n] {γ : Type}
    {eg : γ ↪ List Bool} {f : γ → AuthGMWNetR}
    (hf : ComputableInPolyTime f eg (authGMWNetPort n).reply) :
    ComputableInPolyTime (fun a => (.inr (.inl (f a)) : AuthGMWRealR n))
      eg (authGMWRealNetPort n).reply :=
  ((by realize_ppt : ComputableInPolyTime
      (fun r : AuthGMWNetR => true :: false :: encAuthGMWNetR r)
      encAuthGMWNetR encBits).of_enc_eq
    (g := fun r : AuthGMWNetR => (.inr (.inl r) : AuthGMWRealR n)) fun _ => rfl).comp hf

@[local fun_prop] private theorem computable_realR_sub {n : ℕ} [NeZero n] {γ : Type}
    {eg : γ ↪ List Bool} (j : Fin (pairCount n + 1))
    {f : γ → RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j)}
    (hf : ComputableInPolyTime f eg (authGMWSubNetPort n j).reply) :
    ComputableInPolyTime (fun a => (.inr (.inr ⟨j, f a⟩) : AuthGMWRealR n))
      eg (authGMWRealNetPort n).reply := by
  have hj : ComputableInPolyTime
      (fun _ : RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j) => j)
      (authGMWSubNetPort n j).reply (encFinite (Fin (pairCount n + 1))) := .const j
  have hbits : ComputableInPolyTime (fun r => (authGMWSubNetPort n j).reply r)
      (authGMWSubNetPort n j).reply encBits :=
    ComputableInPolyTime.id'.encoding_comp
  exact ((by realize_ppt : ComputableInPolyTime
      (fun r => true :: true :: encProd (encFinite (Fin (pairCount n + 1))) encBits
        (j, (authGMWSubNetPort n j).reply r))
      (authGMWSubNetPort n j).reply encBits).of_enc_eq
    (g := fun r => (.inr (.inr ⟨j, r⟩) : AuthGMWRealR n)) fun _ => rfl).comp hf

@[local fun_prop] private theorem computable_state_hm_at {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    (e : Fin (pairCount n)) {s : γ → AuthGMWSimWordState n}
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => (s a).hm e) eg encHComMulWordState :=
  (ComputableInPolyTime.finFn_apply encHComMulWordState e).comp (by realize_ppt)

@[local fun_prop] private theorem computable_update_hm_at {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    (e : Fin (pairCount n)) {hm : γ → Fin (pairCount n) → HComMulWordState}
    {v : γ → HComMulWordState}
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hv : ComputableInPolyTime v eg encHComMulWordState) :
    ComputableInPolyTime (fun a => Function.update (hm a) e (v a)) eg
      (encFinFn (pairCount n) encHComMulWordState) := by
  have _ : ComputableInPolyTime (fun _ : γ => e) eg (encFinEnum (Fin (pairCount n))) := .const e
  realize_ppt

private theorem oppt_simSubWord_at (n : ℕ) [NeZero n] (j : Fin (pairCount n + 1)) :
    IsOraclePPTOn (encProd (encSimCtx n) (authGMWSubNetPort n j).query) (encRealOut n) fun x =>
      low n x.1.param.replyBound
        (simSubWord x.1.param.secParam x.1.param.corrupted j x.2 x.1.state) := by
  let port := authGMWIdealNetPort n
  refine Fin.cases ?_ (fun e => ?_) j
  · simp only [simSubWord, Fin.cases_zero]
    have _ := computable_routedMultiHComWord (eg := encProd (encSimCtx n)
      (encSum (encProd (encFinEnum (Fin n)) (encMultiHComInput n)) (encMultiHComBackdoor n)))
      (C := fun x => x.1.param.corrupted) (q := Prod.snd) (mh := fun x => x.1.state.mh)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
    exact port.lowerWith_pure (by realize_ppt)
  · simp only [simSubWord, Fin.cases_succ]
    exact port.lowerWith_sampleBind
      ((isPPTOn_simPairRoutedWord n e).preprocess
        (prepare := fun x : SimCtx n × RoutedNetQ n HComMulInput HComMulBackdoor =>
          ((x.1.param, x.1.state.hm e), x.2)) (by realize_ppt))
      (port.lowerWith_pure (by realize_ppt))

/-! ### Top-level handler certificates -/

private def compNetQToSum (n : ℕ) [NeZero n] :
    AuthGMWCompNetQ n → AuthGMWNetQ n ⊕ (Fin (pairCount n + 1) × List Bool)
  | .outer nq => .inl nq
  | .sub j subQ => .inr (j, (authGMWSubNetPort n j).query subQ)

private theorem computable_compNetQToSum (n : ℕ) [NeZero n] :
    ComputableInPolyTime (compNetQToSum n) (authGMWCompNetPort n).query
      (encSum (authGMWNetPort n).query (encProd (encFinite (Fin (pairCount n + 1))) encBits)) :=
  ComputableInPolyTime.of_eq fun cq => by cases cq <;> rfl

/- One activation of `AuthGMWSimWordState.handleWord`, lowered over `authGMWIdealNetPort n`, is
uniform strict oracle PPT for every fixed `n ≥ 1` whenever `cap` is computable in polynomial time
from unary `κ` to binary `encNat`. -/
private theorem isOraclePPTOn_handleWord (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam n) (encAuthGMWSimWordState n)) (authGMWRealNetPort n).query)
      (encProd (authGMWRealNetPort n).reply (encAuthGMWSimWordState n))
      fun x : (PPTParam n × AuthGMWSimWordState n) × AuthGMWRealQ n =>
        ProbOracleComp.lowerWith (WordInterface.net (authGMWIdealNetPort n)) x.1.1.replyBound
          (handleWord x.1.1.secParam (cap x.1.1.secParam) x.1.1.corrupted x.2 x.1.2) := by
  let port := authGMWIdealNetPort n
  have hOuter : IsOraclePPTOn (encProd (encSimCtx n) (authGMWNetPort n).query) (encRealOut n)
      fun x => low n x.1.param.replyBound
        ((fun res => (.inr (.inl res.1), res.2)) <$>
          simNetWord x.1.param.secParam x.1.capVal x.1.param.corrupted x.2 x.1.state) :=
    (port.lowerWith_bind
      (k := fun _ res => pure ((Sum.inr (Sum.inl res.1) : AuthGMWRealR n), res.2))
      (oppt_simNetWord n) (port.lowerWith_pure (by realize_ppt))).of_eq fun _ => by
        simp only [map_eq_bind_pure_comp, Function.comp_def]
        rfl
  have hSub := IsOraclePPTOn.finite_cases
    (input := encProd (encSimCtx n) (encProd (encFinite (Fin (pairCount n + 1))) encBits))
    (tagEncoding := encFinite (Fin (pairCount n + 1)))
    (tag := fun x : SimCtx n × (Fin (pairCount n + 1) × List Bool) => x.2.1)
    (branch := fun j (x : SimCtx n × (Fin (pairCount n + 1) × List Bool)) =>
      low n x.1.param.replyBound
        (simSubWord x.1.param.secParam x.1.param.corrupted j
          ((authGMWSubNetPort n j).queryDecoder.decode x.2.2) x.1.state))
    (by realize_ppt) fun j => by
      have _ := (authGMWSubNetPort n j).queryDecoder.computableInPolyTime
      exact (oppt_simSubWord_at n j).preprocess
        (prepare := fun x : SimCtx n × (Fin (pairCount n + 1) × List Bool) =>
          (x.1, (authGMWSubNetPort n j).queryDecoder.decode x.2.2)) (by realize_ppt)
  have hComp : IsOraclePPTOn (encProd (encSimCtx n) (authGMWCompNetPort n).query) (encRealOut n)
      fun x => low n x.1.param.replyBound
        (handleWord x.1.param.secParam x.1.capVal x.1.param.corrupted (.inr x.2) x.1.state) :=
    ((IsOraclePPTOn.sumElimSnd hOuter hSub).preprocess
      ((ComputableInPolyTime.fst _ _).prod ((computable_compNetQToSum n).comp (.snd _ _)))).of_eq
      fun ⟨c, cq⟩ => by
        cases cq with
        | outer _ => rfl
        | sub j subQ =>
          simp only [Function.comp_def, compNetQToSum, Sum.elim_inr, handleWord,
            (authGMWSubNetPort n j).queryDecoder.decode_enc]
  have hInl : IsOraclePPTOn (encProd (encSimCtx n) (authGMWPartyPort n).query) (encRealOut n)
      fun x => low n x.1.param.replyBound (pure ((.inl none : AuthGMWRealR n), x.1.state)) :=
    port.lowerWith_pure ((ComputableInPolyTime.const (Sum.inl none : AuthGMWRealR n)).prod
      (by realize_ppt))
  have hctx : IsOraclePPTOn (encProd (encSimCtx n) (authGMWRealNetPort n).query) (encRealOut n)
      fun x => low n x.1.param.replyBound
        (handleWord x.1.param.secParam x.1.capVal x.1.param.corrupted x.2 x.1.state) :=
    IsOraclePPTOn.of_sum_snd hInl hComp
  exact hctx.preprocess
    (input := encProd (encProd (encPPTParam n) (encAuthGMWSimWordState n))
      (authGMWRealNetPort n).query)
    (prepare := fun x => (SimCtx.mk x.1.1 (cap x.1.1.secParam) x.1.2, x.2)) (by realize_ppt)

/-- One word-level activation `wordHandle` of `authGMWSimWord n cap`, lowered over
`authGMWIdealNetPort n` and decoding its query and state through `authGMWRealNetPort n` and
`authGMWSimWordStateDecoder n`, is uniform strict oracle PPT for every fixed `n ≥ 1` whenever
`cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem isOraclePPTOn_authGMWSimWord_wordHandle (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n)
        (encFinite (WordInterface.net (authGMWRealNetPort n)).Channel) encBits)
      (encProd encBits encBits) fun x =>
        wordHandle (authGMWSimWord n cap)
          (WordInterface.net (authGMWIdealNetPort n))
          (WordInterface.net (authGMWRealNetPort n))
          (fun _ _ => WordCodec.ofDecoder (authGMWSimWordStateDecoder n)) x.1 x.2.1 x.2.2 := by
  have _hdS := (authGMWSimWordStateDecoder n).computableInPolyTime
  have _hdQ := (authGMWRealNetPort n).queryDecoder.computableInPolyTime
  have hprep : ComputableInPolyTime
      (fun x : PPTParam n × ((WordInterface.net (authGMWRealNetPort n)).Channel × List Bool) ×
          List Bool =>
        ((x.1, (authGMWSimWordStateDecoder n).decode x.2.2),
          (authGMWRealNetPort n).queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam n)
        (encFinite (WordInterface.net (authGMWRealNetPort n)).Channel) encBits)
      (encProd (encProd (encPPTParam n) (encAuthGMWSimWordState n))
        (authGMWRealNetPort n).query) := by
    realize_ppt [encHandlerCall]
  exact (((isOraclePPTOn_handleWord n hcap).preprocess hprep).map
    (((ComputableInPolyTime.fst (authGMWRealNetPort n).reply _).encoding_comp).prod
      ((ComputableInPolyTime.snd _ (encAuthGMWSimWordState n)).encoding_comp))).of_eq
    fun _ => rfl

/-! ### Non-vacuity checks -/

/- Boundary `n = 1` (`pairCount 1 = 0`, no pairwise sessions) and `n = 2, 3` non-vacuity
instantiations of `isOraclePPTOn_authGMWSimWord_wordHandle` with non-constant `cap`. -/
private example :
    pairCount 1 = 0 ∧
      IsOraclePPTOn
        (encHandlerCall (encPPTParam 1)
          (encFinite (WordInterface.net (authGMWRealNetPort 1)).Channel) encBits)
        (encProd encBits encBits) fun x =>
          wordHandle (authGMWSimWord 1 fun κ => κ + 1)
            (WordInterface.net (authGMWIdealNetPort 1))
            (WordInterface.net (authGMWRealNetPort 1))
            (fun _ _ => WordCodec.ofDecoder (authGMWSimWordStateDecoder 1)) x.1 x.2.1 x.2.2 :=
  ⟨rfl, isOraclePPTOn_authGMWSimWord_wordHandle 1
    (ComputableInPolyTime.unary_succ_binary ComputableInPolyTime.id')⟩

private example :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net (authGMWRealNetPort 2)).Channel) encBits)
      (encProd encBits encBits) fun x =>
        wordHandle (authGMWSimWord 2 fun κ => κ + 1)
          (WordInterface.net (authGMWIdealNetPort 2))
          (WordInterface.net (authGMWRealNetPort 2))
          (fun _ _ => WordCodec.ofDecoder (authGMWSimWordStateDecoder 2)) x.1 x.2.1 x.2.2 :=
  isOraclePPTOn_authGMWSimWord_wordHandle 2
    (ComputableInPolyTime.unary_succ_binary ComputableInPolyTime.id')

private example :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 3)
        (encFinite (WordInterface.net (authGMWRealNetPort 3)).Channel) encBits)
      (encProd encBits encBits) fun x =>
        wordHandle (authGMWSimWord 3 fun κ => κ + 1)
          (WordInterface.net (authGMWIdealNetPort 3))
          (WordInterface.net (authGMWRealNetPort 3))
          (fun _ _ => WordCodec.ofDecoder (authGMWSimWordStateDecoder 3)) x.1 x.2.1 x.2.2 :=
  isOraclePPTOn_authGMWSimWord_wordHandle 3
    (ComputableInPolyTime.unary_succ_binary ComputableInPolyTime.id')

end

end Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

end
