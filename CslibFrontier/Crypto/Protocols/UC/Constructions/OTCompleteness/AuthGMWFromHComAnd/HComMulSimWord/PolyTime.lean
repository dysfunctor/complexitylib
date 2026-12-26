/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.PurePolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Handler Certificate for `hComMulSimWord`

Proves that one activation of the word-state straight-line simulator `hComMulSimWord` (defined in
the sibling `Core.lean`, #1212), lowered over `hcomMulIdealNetPort` and decoding its query and state
through `hcomMulRealNetPort` and `hcomMulSimWordStateDecoder`, is uniform strict oracle PPT
(`isOraclePPTOn_hComMulSimWord_wordHandle`).

Pure helper and range-fold certificates are reused from the sibling `PurePolyTime.lean`, layout and
OT-table certificates from `MulOTWord.lean`, and uniform bit-string sampling from
`ComputableInPolyTime.uniformBits`. The top-level strict-PPT certificate and composition theorems
are assembled in `HComMulSimWord.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.isOraclePPTOn_hComMulSimWord_wordHandle`:
  the lowered `wordHandle` of `hComMulSimWord` is uniform strict oracle PPT for every capacity
  schedule computable in polynomial time from unary `encUnary` to binary `encNat`.

## Scope and guarantees

Operates inside this library's two-party, static-corruption, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). The capacity schedule is only required to be
computable in polynomial time in binary, so superpolynomial binary capacities are admitted. No
equivalence with [Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString

attribute [local instance] finite_openPoll finite_otBackdoor

attribute [local fun_prop]
  cpt_hcomAnd_stepInput cpt_hcomAnd_stepBackdoor
  cpt_toAnd? cpt_classifyOpen cpt_classifyOT cpt_extractMulReq cpt_extractHComBack
  cpt_checkLoopToPoll cpt_finish1Poll cpt_deriveV cpt_deriveA?
  cpt_extractShare1 cpt_extractShare0 cpt_allLookupTrue cpt_allContainsPair
  computable_hcomAndWord_setBankOpened cpt_andSlotIsIdle cpt_andSlotIsVerified
  cpt_commitZerosRangeWord cpt_pollRangeWord cpt_setOpenedPairWord cpt_verifyB2SimWord
  cpt_check1Outcome cpt_check2Outcome cpt_populateP1ChoicesWord cpt_sub1LazyGuard
  cpt_simStartOT0Pure WordPort.lowerWith_pure

/-! ### Context encodings and shared oracle-PPT combinators -/

private abbrev idealIf := WordInterface.net hcomMulIdealNetPort

private abbrev OPPT {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → FunctionOracleComp Unit β) := IsOraclePPTOn ea eb f

private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp HComMulIdealNetSpec α) :
    FunctionOracleComp Unit α := ProbOracleComp.lowerWith idealIf b p

private structure SimCtx where
  param : PPTParam 2
  capVal : ℕ
  state : HComMulSimWordState

noncomputable section

private enc_structure encSimCtx : SimCtx where
  param : (encPPTParam 2),
  capVal : encNat,
  state : encHComMulSimWordState

private abbrev encCtxN : SimCtx × ℕ ↪ List Bool := encProd encSimCtx encNat
private abbrev encCtxNN : SimCtx × (ℕ × ℕ) ↪ List Bool := encProd encSimCtx (encProd encNat encNat)
private abbrev encCtxNNB : SimCtx × (ℕ × ℕ × List Bool) ↪ List Bool :=
  encProd encSimCtx (encProd encNat (encProd encNat encBits))
private abbrev encCtxF : SimCtx × Fin 2 ↪ List Bool := encProd encSimCtx (encFinEnum (Fin 2))
private abbrev encRealOut :
    RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimWordState ↪ List Bool :=
  encProd hcomMulRealNetPort.reply encHComMulSimWordState

end

attribute [local fun_prop]
  encSimCtx_param_polyTime encSimCtx_capVal_polyTime encSimCtx_state_polyTime encSimCtx_mk_polyTime

private abbrev encSub0R : RoutedNetR HComAndOutput (Option HComAndOutput) ↪ List Bool :=
  encSum (encSilentOption encHComAndOutput) (encSilentOption encHComAndOutput)

private abbrev encSub1R : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply ↪ List Bool :=
  encSum (encSilentOption encOTBitsOutput) fotBoolBackPort.reply

private abbrev encSub0Out := encProd encSub0R encHComMulSimWordState
private abbrev encSub1Out := encProd encSub1R encHComMulSimWordState
private abbrev encNetOut := encProd encMulNetR encHComMulSimWordState

@[local fun_prop]
private theorem cpt_opt_bind_toAnd? {γ : Type} {eg : γ ↪ List Bool}
    {o : γ → Option HComMulOutput}
    (ho : ComputableInPolyTime o eg (encSilentOption encHComMulOutput)) :
    ComputableInPolyTime (fun x => (o x).bind HComMulOutput.toAnd?) eg
      (encSilentOption encHComAndOutput) :=
  ComputableInPolyTime.optionBind ho cpt_toAnd?

@[local fun_prop]
private theorem cpt_opt_map_deriveV {γ : Type} {eg : γ ↪ List Bool}
    {K : γ → ℕ} {v0 c' : γ → Bool} {o : γ → Option ChalTriple}
    (hK : ComputableInPolyTime K eg encUnary) (hv0 : ComputableInPolyTime v0 eg encBool)
    (hc' : ComputableInPolyTime c' eg encBool)
    (ho : ComputableInPolyTime o eg (encSilentOption encChalTriple)) :
    ComputableInPolyTime (fun x => (o x).map (deriveV (K x) (v0 x) (c' x))) eg
      (encSilentOption encBits) :=
  (ComputableInPolyTime.optionElimWithInput
    (body := fun x tr => some (deriveV (K x) (v0 x) (c' x) tr))
    ho (.const none)
    (by realize_ppt : ComputableInPolyTime
      (fun p : γ × ChalTriple => some (deriveV (K p.1) (v0 p.1) (c' p.1) p.2))
      (encProd eg encChalTriple) (encSilentOption encBits))).of_enc_eq fun x => by
    cases o x <;> rfl

private theorem oppt_then {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ec : γ ↪ List Bool} {lim : α → ℕ}
    {p : α → ProbOracleComp HComMulIdealNetSpec β}
    {k : α → ProbOracleComp HComMulIdealNetSpec γ}
    (hp : OPPT ea eb fun a => low (lim a) (p a))
    (hk : OPPT ea ec fun a => low (lim a) (k a)) :
    OPPT ea ec fun a => low (lim a) (p a >>= fun _ => k a) :=
  hcomMulIdealNetPort.lowerWith_bind hp (hk.preprocess (.fst _ _))

private theorem oppt_map {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ec : γ ↪ List Bool} {lim : α → ℕ} {f : β → γ}
    {p : α → ProbOracleComp HComMulIdealNetSpec β}
    (hp : OPPT ea eb fun a => low (lim a) (p a))
    (hf : ComputableInPolyTime f eb ec) :
    OPPT ea ec fun a => low (lim a) (f <$> p a) :=
  (hcomMulIdealNetPort.lowerWith_bind hp
    (hcomMulIdealNetPort.lowerWith_pure (hf.comp (.snd _ _)))).of_eq fun _ => by
    rw [map_eq_pure_bind]

private theorem oppt_cond_pure {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {g : α → Bool} {yes : α → ProbOracleComp HComMulIdealNetSpec γ} {no : α → γ}
    (hg : ComputableInPolyTime g ea encBool) (hno : ComputableInPolyTime no ea ec)
    (hyes : OPPT ea ec fun a => low (lim a) (yes a)) :
    OPPT ea ec fun a => low (lim a) (if g a then yes a else pure (no a)) :=
  hcomMulIdealNetPort.lowerWith_cond hg hyes (hcomMulIdealNetPort.lowerWith_pure hno)

private theorem oppt_opt_pure {α β γ : Type} {ea : α ↪ List Bool} (eb : β ↪ List Bool)
    {ec : γ ↪ List Bool} {lim : α → ℕ} (o : α → Option β) (onNone : α → γ)
    {onSome : α → β → ProbOracleComp HComMulIdealNetSpec γ}
    {f : α → ProbOracleComp HComMulIdealNetSpec γ}
    (heq : ∀ a, (o a).elim (pure (onNone a)) (onSome a) = f a)
    (ho : ComputableInPolyTime o ea (encSilentOption eb))
    (hno : ComputableInPolyTime onNone ea ec)
    (hs : OPPT (encProd ea eb) ec fun p => low (lim p.1) (onSome p.1 p.2)) :
    OPPT ea ec fun a => low (lim a) (f a) :=
  (idealIf.isOraclePPTOn_lowerWith_optionCases eb ho hs
    (hcomMulIdealNetPort.lowerWith_pure hno)).of_eq fun a => congrArg (low (lim a)) (heq a)

private theorem oppt_req_pure {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim c mId : α → ℕ} {reqs : α → List (ℕ × MulSpec)} {g : α → Bool}
    {onSome : α → MulSpec → ProbOracleComp HComMulIdealNetSpec γ} {onNone : α → γ}
    (hg : ComputableInPolyTime g ea encBool)
    (hc : ComputableInPolyTime c ea encNat)
    (hreqs : ComputableInPolyTime reqs ea (encList (encProd encNat encMulSpec)))
    (hm : ComputableInPolyTime mId ea encNat)
    (hno : ComputableInPolyTime onNone ea ec)
    (hs : OPPT (encProd ea encMulSpec) ec fun p => low (lim p.1) (onSome p.1 p.2)) :
    OPPT ea ec fun a => low (lim a)
      (if g a then
        match lookupMulReq (c a) (reqs a) (mId a) with
        | some sp => onSome a sp
        | none => pure (onNone a)
      else pure (onNone a)) :=
  oppt_cond_pure hg hno
    (oppt_opt_pure encMulSpec (fun a => lookupMulReq (c a) (reqs a) (mId a)) onNone
      (fun a => by cases lookupMulReq (c a) (reqs a) (mId a) <;> rfl)
      (computable_lookupMulReq hc hreqs hm) hno hs)

private theorem oppt_opt2_pure {α β₁ β₂ γ : Type} {ea : α ↪ List Bool}
    (eb₁ : β₁ ↪ List Bool) (eb₂ : β₂ ↪ List Bool) {ec : γ ↪ List Bool} {lim : α → ℕ}
    (o₁ : α → Option β₁) (o₂ : α → Option β₂) (onNone : α → γ)
    {onSome : α → β₁ → β₂ → ProbOracleComp HComMulIdealNetSpec γ}
    {f : α → ProbOracleComp HComMulIdealNetSpec γ}
    (heq : ∀ a,
      ((o₁ a).elim (pure (onNone a)) fun v₁ => (o₂ a).elim (pure (onNone a)) (onSome a v₁)) = f a)
    (ho₁ : ComputableInPolyTime o₁ ea (encSilentOption eb₁))
    (ho₂ : ComputableInPolyTime o₂ ea (encSilentOption eb₂))
    (hno : ComputableInPolyTime onNone ea ec)
    (hs : OPPT (encProd ea (encProd eb₁ eb₂)) ec fun p =>
      low (lim p.1) (onSome p.1 p.2.1 p.2.2)) :
    OPPT ea ec fun a => low (lim a) (f a) :=
  (idealIf.isOraclePPTOn_lowerWith_optionCases2 eb₁ eb₂ ho₁ ho₂ hs
    (hcomMulIdealNetPort.lowerWith_pure hno)).of_eq fun a => congrArg (low (lim a)) (heq a)

private theorem oppt_opt3_pure {α β₁ β₂ β₃ γ : Type} {ea : α ↪ List Bool}
    (eb₁ : β₁ ↪ List Bool) (eb₂ : β₂ ↪ List Bool) (eb₃ : β₃ ↪ List Bool)
    {ec : γ ↪ List Bool} {lim : α → ℕ}
    (o₁ : α → Option β₁) (o₂ : α → Option β₂) (o₃ : α → Option β₃) (onNone : α → γ)
    {onSome : α → β₁ → β₂ → β₃ → ProbOracleComp HComMulIdealNetSpec γ}
    {f : α → ProbOracleComp HComMulIdealNetSpec γ}
    (heq : ∀ a,
      ((o₁ a).elim (pure (onNone a)) fun v₁ =>
        (o₂ a).elim (pure (onNone a)) fun v₂ =>
          (o₃ a).elim (pure (onNone a)) (onSome a v₁ v₂)) = f a)
    (ho₁ : ComputableInPolyTime o₁ ea (encSilentOption eb₁))
    (ho₂ : ComputableInPolyTime o₂ ea (encSilentOption eb₂))
    (ho₃ : ComputableInPolyTime o₃ ea (encSilentOption eb₃))
    (hno : ComputableInPolyTime onNone ea ec)
    (hs : OPPT (encProd ea (encProd eb₁ (encProd eb₂ eb₃))) ec fun p =>
      let rest := p.2.2
      low (lim p.1) (onSome p.1 p.2.1 rest.1 rest.2)) :
    OPPT ea ec fun a => low (lim a) (f a) := by
  have hreas : ComputableInPolyTime
      (fun q : (α × (β₁ × β₂)) × β₃ =>
        let pair := q.1.2
        (q.1.1, (pair.1, (pair.2, q.2))))
      (encProd (encProd ea (encProd eb₁ eb₂)) eb₃)
      (encProd ea (encProd eb₁ (encProd eb₂ eb₃))) := by realize_ppt
  have hNone := hcomMulIdealNetPort.lowerWith_pure (lim := lim) hno
  have hInner : OPPT (encProd ea (encProd eb₁ eb₂)) ec fun p =>
      low (lim p.1) ((o₃ p.1).elim (pure (onNone p.1)) (onSome p.1 p.2.1 p.2.2)) :=
    idealIf.isOraclePPTOn_lowerWith_optionCases eb₃ (ho₃.comp (.fst _ _))
      (hs.preprocess hreas) (hNone.preprocess (.fst _ _))
  exact (idealIf.isOraclePPTOn_lowerWith_optionCases2 eb₁ eb₂
    (hs := fun a v₁ v₂ => (o₃ a).elim (pure (onNone a)) (onSome a v₁ v₂))
    ho₁ ho₂ hInner hNone).of_eq fun a => congrArg (low (lim a)) (heq a)

private theorem oppt_poll_eq {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {tag : α → OpenPoll}
    {f w ab : α → ProbOracleComp HComMulIdealNetSpec γ}
    {op : Bool → α → ProbOracleComp HComMulIdealNetSpec γ}
    (heq : ∀ a t, tag a = t →
      (match t with | .waiting => w a | .opened b => op b a | .aborted => ab a) = f a)
    (htag : ComputableInPolyTime tag ea encOpenPoll)
    (hw : OPPT ea ec fun a => low (lim a) (w a))
    (hop : ∀ b, OPPT ea ec fun a => low (lim a) (op b a))
    (hab : OPPT ea ec fun a => low (lim a) (ab a)) :
    OPPT ea ec fun a => low (lim a) (f a) :=
  (IsOraclePPTOn.finite_cases (tagEncoding := encOpenPoll) (tag := tag)
    (branch := fun t a => low (lim a)
      (match t with | .waiting => w a | .opened b => op b a | .aborted => ab a))
    htag fun t => by
      cases t with
      | waiting => exact hw
      | opened b => exact hop b
      | aborted => exact hab).of_eq fun a => congrArg (low (lim a)) (heq a (tag a) rfl)

private theorem oppt_sampleOrPure {α : Type} {ea : α ↪ List Bool}
    {lim K : α → ℕ} {o : α → Option (List Bool)}
    (hK : ComputableInPolyTime K ea encUnary)
    (ho : ComputableInPolyTime o ea (encSilentOption encBits)) :
    OPPT ea encBits fun a => low (lim a) (sampleOrPure (K a) (o a)) :=
  (idealIf.isOraclePPTOn_lowerWith_optionCases encBits ho
    (hcomMulIdealNetPort.lowerWith_pure (.snd _ _))
    (hcomMulIdealNetPort.lowerWith_sample hK.uniformBits)).of_eq fun a => by
    cases o a <;> rfl

private theorem oppt_qIdealParty {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {i : α → Fin 2} {x : α → HComMulInput}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin 2)))
    (hx : ComputableInPolyTime x ea encHComMulInput) :
    OPPT ea (encSilentOption encHComMulOutput) fun a =>
      low (lim a) (qIdealParty (i a) (x a)) := by
  have hq : ComputableInPolyTime
      (fun a => (Sum.inl (i a, x a) : RoutedNetQ 2 HComMulInput HComMulBackdoor))
      ea hcomMulIdealNetPort.query := by realize_ppt
  have hpost : ComputableInPolyTime
      (Sum.elim id (fun _ => (none : Option HComMulOutput)))
      hcomMulIdealNetPort.reply (encSilentOption encHComMulOutput) :=
    ComputableInPolyTime.sumElim .id' (.const none)
  refine (oppt_map (hcomMulIdealNetPort.isOraclePPTOn_netCall hq hlim) hpost).of_eq fun a => ?_
  dsimp only [qIdealParty]
  rw [map_eq_pure_bind]
  exact congrArg (low (lim a)) (congrArg _ (funext fun r => by cases r <;> rfl))

private theorem oppt_qIdealBack {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {bq : α → HComMulBackdoor}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hbq : ComputableInPolyTime bq ea encHComMulBackdoor) :
    OPPT ea encHComMulBackR fun a => low (lim a) (qIdealBack (bq a)) := by
  have hq : ComputableInPolyTime
      (fun a => (Sum.inr (bq a) : RoutedNetQ 2 HComMulInput HComMulBackdoor))
      ea hcomMulIdealNetPort.query := by realize_ppt
  have hpost : ComputableInPolyTime
      (Sum.elim (fun _ => HComMulBackR.ack) id)
      hcomMulIdealNetPort.reply encHComMulBackR :=
    ComputableInPolyTime.sumElim (.const HComMulBackR.ack) .id'
  refine (oppt_map (hcomMulIdealNetPort.isOraclePPTOn_netCall hq hlim) hpost).of_eq fun a => ?_
  dsimp only [qIdealBack]
  rw [map_eq_pure_bind]
  exact congrArg (low (lim a)) (congrArg _ (funext fun r => by cases r <;> rfl))

private theorem oppt_qIdealHComBack {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {bq : α → HComAndBackdoor}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hbq : ComputableInPolyTime bq ea encHComAndBackdoor) :
    OPPT ea (encSilentOption encHComAndOutput) fun a =>
      low (lim a) (qIdealHComBack (bq a)) := by
  have hbq' : ComputableInPolyTime (fun a => HComMulBackdoor.hcomAnd (bq a))
      ea encHComMulBackdoor := by realize_ppt
  refine (oppt_map (oppt_qIdealBack hlim hbq') cpt_extractHComBack).of_eq fun a => ?_
  dsimp only [qIdealHComBack, extractHComBack]
  rw [map_eq_pure_bind]
  exact congrArg (low (lim a)) (congrArg _ (funext fun r => by cases r <;> rfl))

private theorem oppt_poll_ack {α : Type} {ea : α ↪ List Bool}
    {lim mId : α → ℕ} {tag : α → OpenPoll} (i : Fin 2)
    {f : α → ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState)}
    {sWait sTrue sFalse sAbort : α → HComMulSimWordState}
    (heq : ∀ a t, tag a = t →
      (match t with
        | .waiting => pure (.ack, sWait a)
        | .opened true => pure (.ack, sTrue a)
        | .opened false => pure (.ack, sFalse a)
        | .aborted => qIdealBack (.abortMul (mId a) i) >>= fun _ => pure (.ack, sAbort a)) = f a)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat)
    (htag : ComputableInPolyTime tag ea encOpenPoll)
    (hw : ComputableInPolyTime sWait ea encHComMulSimWordState)
    (ht : ComputableInPolyTime sTrue ea encHComMulSimWordState)
    (hf : ComputableInPolyTime sFalse ea encHComMulSimWordState)
    (hab : ComputableInPolyTime sAbort ea encHComMulSimWordState) :
    OPPT ea encNetOut fun a => low (lim a) (f a) :=
  oppt_poll_eq (op := fun b a => pure (.ack, if b then sTrue a else sFalse a))
    (fun a t htag_eq => by
      have h := heq a t htag_eq
      rcases t with _ | (_ | _) | _ <;> exact h)
    htag
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
    (fun b => by
      cases b
      · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
      · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
    (oppt_then (oppt_qIdealBack hlim (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))

private theorem oppt_tagged {T β γ : Type} [Finite T]
    {eT : T ↪ List Bool} {eb : β ↪ List Bool} {eg : γ ↪ List Bool}
    {f : T → SimCtx × β → FunctionOracleComp Unit γ}
    (hf : ∀ t, OPPT (encProd encSimCtx eb) eg (f t)) :
    OPPT (encProd encSimCtx (encProd eT eb)) eg fun z => f z.2.1 (z.1, z.2.2) :=
  IsOraclePPTOn.finite_cases (tagEncoding := eT)
    (tag := fun z : SimCtx × T × β => z.2.1)
    (branch := fun t z => f t (z.1, z.2.2)) (by realize_ppt) fun t =>
    (hf t).preprocess (by realize_ppt)

/-! ### Subroutine oracle-PPT certificates (`Sub0` and `Sub1`) -/

private theorem oppt_sub0Party_mut {α : Type} {ea : α ↪ List Bool}
    {P : α → Prop} [∀ a, Decidable (P a)] {lim : α → ℕ}
    {i : α → Fin 2} {x : α → HComMulInput} {s' : α → HComMulSimWordState}
    (hP : ComputableInPolyTime (fun a => decide (P a)) ea encBool)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin 2)))
    (hx : ComputableInPolyTime x ea encHComMulInput)
    (hs' : ComputableInPolyTime s' ea encHComMulSimWordState) :
    OPPT ea encSub0Out fun a => low (lim a) (if P a then do
        let _ ← qIdealParty (i a) (x a)
        return (.inl none, s' a)
      else pure (.inl none, s' a)) :=
  let hret : OPPT ea encSub0Out fun a => low (lim a) (pure (.inl none, s' a)) :=
    hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  hcomMulIdealNetPort.lowerWith_ite hP (oppt_then (oppt_qIdealParty hlim hi hx) hret) hret

private theorem oppt_sub0Party_qry {α : Type} {ea : α ↪ List Bool}
    {g : α → Bool} {lim : α → ℕ} {i : α → Fin 2} {x : α → HComMulInput}
    {loc : α → Option HComAndOutput} {s : α → HComMulSimWordState}
    (hg : ComputableInPolyTime g ea encBool)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin 2)))
    (hx : ComputableInPolyTime x ea encHComMulInput)
    (hloc : ComputableInPolyTime loc ea (encSilentOption encHComAndOutput))
    (hs : ComputableInPolyTime s ea encHComMulSimWordState) :
    OPPT ea encSub0Out fun a => low (lim a) (if g a then do
        let o ← qIdealParty (i a) (x a)
        return (.inl (o.bind HComMulOutput.toAnd?), s a)
      else pure (.inl (loc a), s a)) :=
  oppt_cond_pure hg (by realize_ppt)
    (hcomMulIdealNetPort.lowerWith_bind (oppt_qIdealParty hlim hi hx)
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))

private theorem oppt_sub0Party (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx hcomAndPartyPort.query) encSub0Out fun x =>
      low x.1.param.replyBound (simSub0PartyWord x.1.capVal C x.2.1 x.2.2 x.1.state) := by
  have hOpp : ComputableInPolyTime (fun i : Fin 2 => 1 - i)
      (encFinEnum (Fin 2)) (encFinEnum (Fin 2)) := .of_finite _
  have hNotMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∉ C))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  let e3 := encProd encNat (encProd encNat encNat)
  let eWire := encSum (encProd encNat encBool) (encSum (encList encNat)
    (encSum encNat (encSum (encList encNat) (encSum e3 e3))))
  have hBody : OPPT (encProd encCtxF encHComAndInput) encSub0Out fun z =>
      low z.1.1.param.replyBound
        (simSub0PartyWord z.1.1.capVal C z.1.2 z.2 z.1.1.state) := by
    refine IsOraclePPTOn.transport_snd (eb' := eWire) hcomAndInputEquiv
      (.of_eq fun q => by cases q <;> rfl) ?_
    refine IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_
      (IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_ ?_))))
    all_goals
      dsimp only [simSub0PartyWord, hcomAndInputEquiv, Equiv.coe_fn_symm_mk]
      refine hcomMulIdealNetPort.lowerWith_ite (by realize_ppt)
        (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
    · exact oppt_sub0Party_mut (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt)
    · exact oppt_sub0Party_mut (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt)
    · exact oppt_sub0Party_qry (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt)
    · exact oppt_sub0Party_qry (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt)
    · exact oppt_sub0Party_mut (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt)
    · refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
      refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt)
        (hcomMulIdealNetPort.lowerWith_bind
          (oppt_qIdealParty (by realize_ppt) (by realize_ppt) (by realize_ppt))
          (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))) ?_
      refine hcomMulIdealNetPort.lowerWith_bind
        (oppt_qIdealHComBack (by realize_ppt) (by realize_ppt)) ?_
      exact oppt_cond_pure (by realize_ppt) (by realize_ppt)
        (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  exact hBody.preprocess (prepare := fun x : SimCtx × Fin 2 × HComAndInput => ((x.1, x.2.1), x.2.2))
    (by realize_ppt)

private theorem oppt_sub0Back_qry {α : Type} {ea : α ↪ List Bool}
    {g : α → Bool} {ctx : α → SimCtx} {bq : α → HComAndBackdoor}
    (hg : ComputableInPolyTime g ea encBool)
    (hctx : ComputableInPolyTime ctx ea encSimCtx)
    (hbq : ComputableInPolyTime bq ea encHComAndBackdoor) :
    OPPT ea encSub0Out fun a => low (ctx a).param.replyBound
      (if g a then do
          let o ← qIdealHComBack (bq a)
          return (.inr o, (ctx a).state)
        else pure (.inr ((ctx a).state.hcom.stepBackdoor (bq a)).1, (ctx a).state)) :=
  oppt_cond_pure hg (by realize_ppt)
    (hcomMulIdealNetPort.lowerWith_bind (oppt_qIdealHComBack (by realize_ppt) hbq)
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))

private theorem oppt_sub0Back_mut {α : Type} {ea : α ↪ List Bool}
    {P : α → Prop} [∀ a, Decidable (P a)] {ctx : α → SimCtx} {bq : α → HComAndBackdoor}
    (hP : ComputableInPolyTime (fun a => decide (P a)) ea encBool)
    (hctx : ComputableInPolyTime ctx ea encSimCtx)
    (hbq : ComputableInPolyTime bq ea encHComAndBackdoor) :
    OPPT ea encSub0Out fun a => low (ctx a).param.replyBound
      (if P a then do
          let _ ← qIdealBack (.hcomAnd (bq a))
          return (.inr none, { (ctx a).state with
            hcom := ((ctx a).state.hcom.stepBackdoor (bq a)).2 })
        else pure (.inr none, { (ctx a).state with
          hcom := ((ctx a).state.hcom.stepBackdoor (bq a)).2 })) :=
  let hret : OPPT ea encSub0Out fun a => low (ctx a).param.replyBound
      (pure (.inr none, { (ctx a).state with
        hcom := ((ctx a).state.hcom.stepBackdoor (bq a)).2 })) :=
    hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  hcomMulIdealNetPort.lowerWith_ite hP
    (oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt)) hret) hret

private theorem oppt_sub0Back_hcom (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx encHCom2Backdoor) encSub0Out fun x =>
      low x.1.param.replyBound (simSub0BackWord x.1.capVal C (.hcom x.2) x.1.state) := by
  have hNotMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∉ C))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  let eWire := encSum encNat (encSum (encList encNat)
    (encSum encNat (encSum (encList encNat) encUnit)))
  have hCmd : OPPT (encProd encCtxF encHComBackdoor) encSub0Out fun z =>
      low z.1.1.param.replyBound
        (simSub0BackWord z.1.1.capVal C (.hcom ⟨z.1.2, z.2⟩) z.1.1.state) := by
    refine IsOraclePPTOn.transport_snd (eb' := eWire) hcomBackdoorEquiv
      (.of_eq fun c => by cases c <;> rfl) ?_
    refine IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_
      (IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_ ?_)))
    all_goals dsimp only [simSub0BackWord, hcomBackdoorEquiv, Equiv.coe_fn_symm_mk]
    · exact oppt_sub0Back_qry (by realize_ppt) (by realize_ppt) (by realize_ppt)
    · exact oppt_sub0Back_qry (by realize_ppt) (by realize_ppt) (by realize_ppt)
    · exact oppt_sub0Back_mut (by realize_ppt) (by realize_ppt) (by realize_ppt)
    · exact oppt_sub0Back_mut (by realize_ppt) (by realize_ppt) (by realize_ppt)
    · exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
        (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  exact hCmd.preprocess
    (prepare := fun x : SimCtx × HCom2Backdoor => ((x.1, x.2.sender), x.2.cmd)) (by realize_ppt)

private theorem oppt_sub0Back (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx hcomAndBackPort.query) encSub0Out fun x =>
      low x.1.param.replyBound (simSub0BackWord x.1.capVal C x.2 x.1.state) := by
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  have hNotMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∉ C))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  let eFN := encProd (encFinEnum (Fin 2)) encNat
  refine IsOraclePPTOn.transport_snd
    (eb' := encSum encHCom2Backdoor (encSum eFN (encSum eFN eFN))) hcomAndBackdoorEquiv
    (.of_eq fun q => by cases q <;> rfl) ?_
  refine IsOraclePPTOn.of_sum_snd (oppt_sub0Back_hcom C)
    (IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_ ?_))
  all_goals dsimp only [simSub0BackWord, hcomAndBackdoorEquiv, Equiv.coe_fn_symm_mk]
  · exact oppt_sub0Back_qry (by realize_ppt) (.fst _ _) (by realize_ppt)
  · exact oppt_sub0Back_mut (by realize_ppt) (.fst _ _) (by realize_ppt)
  · exact oppt_sub0Back_mut (by realize_ppt) (.fst _ _) (by realize_ppt)

private theorem oppt_sub0 (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (hcomMulSubRoutedNetPort 0).query) encSub0Out fun x =>
      low x.1.param.replyBound (simSub0Word x.1.capVal C x.2 x.1.state) :=
  IsOraclePPTOn.of_sum_snd (oppt_sub0Party C) (oppt_sub0Back C)

private theorem oppt_sub1Back (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx mulOTBackPort.query) encSub1Out fun x =>
      low x.1.param.replyBound
        (simSub1BackWord x.1.capVal x.1.param.secParam C x.2 x.1.state) := by
  have hDel : ComputableInPolyTime (fun q : OTBackdoor => q == OTBackdoor.deliver)
      fotBoolBackPort.query encBool := .of_finite _
  change OPPT (encProd encSimCtx
    (encSubSessionBackdoor MulOTSID OTBackdoor encMulOTSID fotBoolBackPort.query)) encSub1Out _
  dsimp only [simSub1BackWord]
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  refine oppt_opt_pure encBool (fun x => x.1.state.ot.choice.lookup x.2.ssid)
    (fun x => (.inr .ack, x.1.state))
    (fun x => by cases x.1.state.ot.choice.lookup x.2.ssid <;> rfl)
    (by realize_ppt) (by realize_ppt) ?_
  refine idealIf.isOraclePPTOn_lowerWith_sampleBool eval_unifBool ?_
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_sampleOrPure (by realize_ppt) (by realize_ppt)) ?_
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_sampleOrPure (by realize_ppt) (by realize_ppt)) ?_
  exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)

private theorem oppt_sub1 (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (hcomMulSubRoutedNetPort 1).query) encSub1Out fun x =>
      low x.1.param.replyBound (simSub1Word x.1.capVal x.1.param.secParam C x.2 x.1.state) := by
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  refine IsOraclePPTOn.of_sum_snd ?_ (oppt_sub1Back C)
  dsimp only [simSub1Word]
  exact hcomMulIdealNetPort.lowerWith_ite (by realize_ppt)
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

/-! ### Shared outer-handler oracle-PPT schemas -/

private theorem oppt_queryMulInit {β : Type} {eb : β ↪ List Bool} (i : Fin 2)
    {g : SimCtx × β → Bool} {mId : SimCtx × β → ℕ}
    {upd : SimCtx × β → MulSpec → HComMulSimWordState}
    (hg : ComputableInPolyTime g (encProd encSimCtx eb) encBool)
    (hm : ComputableInPolyTime mId (encProd encSimCtx eb) encNat)
    (hupd : ComputableInPolyTime (fun p : (SimCtx × β) × MulSpec => upd p.1 p.2)
      (encProd (encProd encSimCtx eb) encMulSpec) encHComMulSimWordState) :
    OPPT (encProd encSimCtx eb) encNetOut fun x => low x.1.param.replyBound
      (if g x then do
          let r ← qIdealBack (.queryMul (mId x))
          match extractMulReq r i with
          | some sp =>
            if sp.inBounds x.1.capVal then return (.ack, upd x sp) else return (.ack, x.1.state)
          | none => return (.ack, x.1.state)
        else pure (.ack, x.1.state)) := by
  refine oppt_cond_pure hg (by realize_ppt) ?_
  refine hcomMulIdealNetPort.lowerWith_bind (oppt_qIdealBack (by realize_ppt) (by realize_ppt)) ?_
  refine oppt_opt_pure encMulSpec (fun p => extractMulReq p.2 i)
    (fun p => (.ack, p.1.1.state))
    (fun p => by cases extractMulReq p.2 i <;> rfl)
    (by realize_ppt) (by realize_ppt) ?_
  have hupd' : ComputableInPolyTime
      (fun q : ((SimCtx × β) × HComMulBackR) × MulSpec => upd q.1.1 q.2)
      (encProd (encProd (encProd encSimCtx eb) encHComMulBackR) encMulSpec)
      encHComMulSimWordState :=
    hupd.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))
  exact oppt_cond_pure (by realize_ppt) (by realize_ppt)
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_sendChal {g : SimCtx × ℕ × ℕ → Bool}
    {cached : SimCtx × ℕ × ℕ → Option (List Bool)}
    {onNone : SimCtx × ℕ × ℕ → ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState)}
    (hg : ComputableInPolyTime g encCtxNN encBool)
    (hc : ComputableInPolyTime cached encCtxNN (encSilentOption encBits))
    (hn : OPPT encCtxNN encNetOut fun x => low x.1.param.replyBound (onNone x)) :
    OPPT encCtxNN encNetOut fun x => low x.1.param.replyBound
      (if g x then
        match cached x with
        | some es => pure (.challenge (some es), x.1.state)
        | none => onNone x
      else pure (.challenge none, x.1.state)) := by
  refine oppt_cond_pure hg (by realize_ppt) ?_
  have hSome : OPPT (encProd encCtxNN encBits) encNetOut fun p =>
      low p.1.1.param.replyBound (pure (.challenge (some p.2), p.1.1.state)) :=
    hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  exact (idealIf.isOraclePPTOn_lowerWith_optionCases encBits hc hSome hn).of_eq fun x => by
    cases cached x <;> rfl

private theorem oppt_samplePair {α : Type} {ea : α ↪ List Bool}
    {lim K : α → ℕ} {optA : α → List Bool → Option (List Bool)}
    {ret : α → List Bool → List Bool → MulNetR × HComMulSimWordState}
    (hK : ComputableInPolyTime K ea encUnary)
    (ho : ComputableInPolyTime (fun p : α × List Bool => optA p.1 p.2)
      (encProd ea encBits) (encSilentOption encBits))
    (hret : ComputableInPolyTime (fun q : (α × List Bool) × List Bool => ret q.1.1 q.1.2 q.2)
      (encProd (encProd ea encBits) encBits) encNetOut) :
    OPPT ea encNetOut fun a => low (lim a) (do
      let ys ← ProbOracleComp.sample (uniformBits (K a))
      let as ← sampleOrPure (K a) (optA a ys)
      return ret a ys as) :=
  hcomMulIdealNetPort.lowerWith_sampleBind hK.uniformBits
    (hcomMulIdealNetPort.lowerWith_bind
      (oppt_sampleOrPure (hK.comp (.fst _ _)) ho)
      (hcomMulIdealNetPort.lowerWith_pure hret))

private theorem oppt_openDE (i : Fin 2)
    {g : SimCtx × ℕ → Bool} {reqs : SimCtx × ℕ → List (ℕ × MulSpec)}
    {idIn : MulSpec → ℕ} {upd : SimCtx × ℕ → MulSpec → Bool → HComMulSimWordState}
    (hg : ComputableInPolyTime g encCtxN encBool)
    (hreqs : ComputableInPolyTime reqs encCtxN (encList (encProd encNat encMulSpec)))
    (hid : ComputableInPolyTime idIn encMulSpec encNat)
    (hupd : ComputableInPolyTime (fun q : ((SimCtx × ℕ) × MulSpec) × Bool => upd q.1.1 q.1.2 q.2)
      (encProd (encProd encCtxN encMulSpec) encBool) encHComMulSimWordState) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (if g x then
        match lookupMulReq x.1.capVal (reqs x) x.2 with
        | some sp => do
          let oc ← qIdealHComBack (.hcom ⟨i, .queryCommit (idIn sp)⟩)
          if oc == some (.committed (idIn sp)) then
            let b ← ProbOracleComp.sample unifBool
            return (.ack, upd x sp b)
          else return (.ack, x.1.state)
        | none => pure (.ack, x.1.state)
      else pure (.ack, x.1.state)) := by
  refine oppt_req_pure hg (by realize_ppt) hreqs (by realize_ppt) (by realize_ppt) ?_
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_qIdealHComBack (by realize_ppt) (by realize_ppt)) ?_
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  refine idealIf.isOraclePPTOn_lowerWith_sampleBool eval_unifBool ?_
  have hupd' : ComputableInPolyTime
      (fun q : (((SimCtx × ℕ) × MulSpec) × Option HComAndOutput) × Bool =>
        let p := q.1.1
        upd p.1 p.2 q.2)
      (encProd (encProd (encProd encCtxN encMulSpec) (encSilentOption encHComAndOutput)) encBool)
      encHComMulSimWordState :=
    hupd.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))
  dsimp only at hupd'
  exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)

private noncomputable abbrev encCtxNB := encProd encCtxN (encProd encMulSpec encBool)
private noncomputable abbrev encCtxNBH := encProd encCtxNB (encSilentOption encHComAndOutput)
private noncomputable abbrev encCtxNBB :=
  encProd encCtxN (encProd encMulSpec (encProd encBool encBool))

private theorem oppt_commitUV (me peer : Fin 2) (C : Finset (Fin 2))
    {g : SimCtx × ℕ → Bool} {reqs : SimCtx × ℕ → List (ℕ × MulSpec)}
    {bv : SimCtx × ℕ → Option Bool} {idOut : MulSpec → ℕ}
    {linIn : SimCtx × ℕ → MulSpec → List ℕ}
    {share : SimCtx × ℕ → Bool → Bool → Bool}
    {sOpen : SimCtx × ℕ → MulSpec → Bool → Bool → HComMulSimWordState}
    {sAbort : SimCtx × ℕ → HComMulSimWordState}
    (hg : ComputableInPolyTime g encCtxN encBool)
    (hreqs : ComputableInPolyTime reqs encCtxN (encList (encProd encNat encMulSpec)))
    (hbv : ComputableInPolyTime bv encCtxN (encSilentOption encBool))
    (hid : ComputableInPolyTime idOut encMulSpec encNat)
    (hlin : ComputableInPolyTime (fun p : (SimCtx × ℕ) × MulSpec => linIn p.1 p.2)
      (encProd encCtxN encMulSpec) (encList encNat))
    (hsh : ∀ b, ComputableInPolyTime
      (fun p : (SimCtx × ℕ) × MulSpec × Bool => share p.1 p.2.2 b) encCtxNB encBool)
    (hopen : ∀ b, ComputableInPolyTime
      (fun p : (SimCtx × ℕ) × MulSpec × Bool => sOpen p.1 p.2.1 p.2.2 b)
      encCtxNB encHComMulSimWordState)
    (hab : ComputableInPolyTime sAbort encCtxN encHComMulSimWordState) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (if g x then
        match lookupMulReq x.1.capVal (reqs x) x.2, bv x with
        | some sp, some v => do
          let oc ← qIdealHComBack (.hcom ⟨me, .queryCommit (idOut sp)⟩)
          if oc != some (.committed (idOut sp)) then
            match classifyOpen (x.1.state.hcom.stepInput me (.queryOpen (linIn x sp))).1 with
            | .opened b =>
              if peer ∈ C then do
                let _ ← qIdealParty peer (.reqMul x.2 sp)
                let _ ← qIdealBack (.computeMul x.2 (share x v b))
                let _ ← qIdealBack (.commitMulOut x.2 me)
                return (.ack, sOpen x sp v b)
              else do
                let _ ← qIdealBack (.computeMul x.2 false)
                let _ ← qIdealBack (.commitMulOut x.2 me)
                return (.ack, sOpen x sp v b)
            | .aborted => do
              let _ ← qIdealBack (.abortMul x.2 me)
              return (.ack, sAbort x)
            | .waiting => return (.ack, x.1.state)
          else return (.ack, x.1.state)
        | _, _ => pure (.ack, x.1.state)
      else pure (.ack, x.1.state)) := by
  refine oppt_cond_pure hg (by realize_ppt) ?_
  refine oppt_opt2_pure encMulSpec encBool
    (fun x => lookupMulReq x.1.capVal (reqs x) x.2) bv (fun x => (.ack, x.1.state))
    (fun x => by cases lookupMulReq x.1.capVal (reqs x) x.2 <;> cases bv x <;> rfl)
    (by realize_ppt) hbv (by realize_ppt) ?_
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_qIdealHComBack (by realize_ppt) (by realize_ppt)) ?_
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  have hlin' : ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        let spv := q.1.2
        linIn q.1.1 spv.1) encCtxNBH (encList encNat) :=
    hlin.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))))
  dsimp only at hlin'
  apply oppt_poll_eq
    (tag := fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
      let x := q.1.1
      let spv := q.1.2
      classifyOpen (x.1.state.hcom.stepInput me (.queryOpen (linIn x spv.1))).1)
  · intro _ t ht
    dsimp only at ht
    rw [ht]
    cases t <;> rfl
  · realize_ppt
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · intro b
    have hsh' := (hsh b).comp (ComputableInPolyTime.fst encCtxNB (encSilentOption encHComAndOutput))
    have hop' :=
      (hopen b).comp (ComputableInPolyTime.fst encCtxNB (encSilentOption encHComAndOutput))
    dsimp only [Function.comp_def] at hsh' hop'
    have htail : OPPT encCtxNBH encNetOut fun q =>
        let x := q.1.1
        let spv := q.1.2
        low x.1.param.replyBound (do
          let _ ← qIdealBack (.commitMulOut x.2 me)
          return (.ack, sOpen x spv.1 spv.2 b)) := by
      dsimp only
      exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
        (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
    by_cases hp : peer ∈ C
    · simp only [ite_eq_left hp]
      exact oppt_then (oppt_qIdealParty (by realize_ppt) (by realize_ppt) (by realize_ppt))
        (oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt)) htail)
    · simp only [ite_eq_right hp]
      exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt)) htail
  · have hab' : ComputableInPolyTime
        (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput => sAbort q.1.1)
        encCtxNBH encHComMulSimWordState := hab.comp (by realize_ppt)
    exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_finish (me : Fin 2)
    {g : SimCtx × ℕ → Bool} {reqs : SimCtx × ℕ → List (ℕ × MulSpec)}
    {bv1 bv2 : SimCtx × ℕ → Option Bool}
    {tag : (SimCtx × ℕ) × MulSpec × Bool × Bool → OpenPoll}
    {sOk : SimCtx × ℕ → Bool → HComMulSimWordState}
    {sAbort : SimCtx × ℕ → HComMulSimWordState}
    {okOn : Bool → Bool}
    {inner : SimCtx × ℕ → MulSpec → Bool → Bool →
      ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState)}
    (hinner : ∀ (p : (SimCtx × ℕ) × MulSpec × Bool × Bool) t, tag p = t →
      let x := p.1
      let sh := p.2.2.2
      (match t with
        | .waiting => pure (.ack, x.1.state)
        | .opened b =>
          if okOn b then qIdealBack (.deliverMul x.2 me) >>= fun _ => pure (.ack, sOk x sh)
          else qIdealBack (.abortMul x.2 me) >>= fun _ => pure (.ack, sAbort x)
        | .aborted => qIdealBack (.abortMul x.2 me) >>= fun _ => pure (.ack, sAbort x)) =
        inner x p.2.1 p.2.2.1 sh)
    (hg : ComputableInPolyTime g encCtxN encBool)
    (hreqs : ComputableInPolyTime reqs encCtxN (encList (encProd encNat encMulSpec)))
    (hb1 : ComputableInPolyTime bv1 encCtxN (encSilentOption encBool))
    (hb2 : ComputableInPolyTime bv2 encCtxN (encSilentOption encBool))
    (htag : ComputableInPolyTime tag encCtxNBB encOpenPoll)
    (hok : ComputableInPolyTime (fun p : (SimCtx × ℕ) × Bool => sOk p.1 p.2)
      (encProd encCtxN encBool) encHComMulSimWordState)
    (hab : ComputableInPolyTime sAbort encCtxN encHComMulSimWordState) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (if g x then
        match lookupMulReq x.1.capVal (reqs x) x.2, bv1 x, bv2 x with
        | some sp, some b1, some b2 => inner x sp b1 b2
        | _, _, _ => pure (.ack, x.1.state)
      else pure (.ack, x.1.state)) := by
  refine oppt_cond_pure hg (by realize_ppt) ?_
  refine oppt_opt3_pure encMulSpec encBool encBool
    (fun x => lookupMulReq x.1.capVal (reqs x) x.2) bv1 bv2 (fun x => (.ack, x.1.state))
    (fun x => by
      cases lookupMulReq x.1.capVal (reqs x) x.2 <;> cases bv1 x <;> cases bv2 x <;> rfl)
    (by realize_ppt) hb1 hb2 (by realize_ppt) ?_
  dsimp only
  have hok' : ComputableInPolyTime
      (fun p : (SimCtx × ℕ) × MulSpec × Bool × Bool =>
        let bs := p.2.2
        sOk p.1 bs.2) encCtxNBB encHComMulSimWordState :=
    hok.comp ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))))
  dsimp only at hok'
  have hab' : ComputableInPolyTime
      (fun p : (SimCtx × ℕ) × MulSpec × Bool × Bool => sAbort p.1)
      encCtxNBB encHComMulSimWordState := hab.comp (.fst _ _)
  have hAb : OPPT encCtxNBB encNetOut fun p =>
      low p.1.1.param.replyBound (qIdealBack (.abortMul p.1.2 me) >>= fun _ =>
        pure (.ack, sAbort p.1)) :=
    oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine oppt_poll_eq hinner htag (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
    (fun b => ?_) hAb
  cases okOn b
  · exact hAb
  · exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_abortOne (i : Fin 2)
    {g : SimCtx × ℕ × Fin 2 → Bool} {sAbort : SimCtx × ℕ × Fin 2 → HComMulSimWordState}
    (hg : ComputableInPolyTime g (encProd encSimCtx (encProd encNat (encFinEnum (Fin 2)))) encBool)
    (hab : ComputableInPolyTime sAbort
      (encProd encSimCtx (encProd encNat (encFinEnum (Fin 2)))) encHComMulSimWordState) :
    OPPT (encProd encSimCtx (encProd encNat (encFinEnum (Fin 2)))) encNetOut fun x =>
      low x.1.param.replyBound
        (if g x then do
          match ← qIdealBack (.queryMul x.2.1) with
          | .mulStatus req _ _ _ =>
            if (req i).isSome then
              let _ ← qIdealBack (.abortMul x.2.1 i)
              return (.ack, sAbort x)
            else return (.ack, x.1.state)
          | _ => return (.ack, x.1.state)
        else pure (.ack, x.1.state)) := by
  refine oppt_cond_pure hg (by realize_ppt) ?_
  refine hcomMulIdealNetPort.lowerWith_bind (oppt_qIdealBack (by realize_ppt) (by realize_ppt)) ?_
  have hStep : OPPT (encProd (encProd encSimCtx (encProd encNat (encFinEnum (Fin 2))))
      encHComMulBackR) encNetOut fun p =>
      let ctx := p.1.1
      let args := p.1.2
      low ctx.param.replyBound
        (if (extractMulReq p.2 i).isSome then do
          let _ ← qIdealBack (.abortMul args.1 i)
          return (.ack, sAbort p.1)
        else pure (.ack, ctx.state)) := by
    dsimp only
    exact oppt_cond_pure (by realize_ppt) (by realize_ppt)
      (oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
        (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))
  exact hStep.of_eq fun ⟨_, r⟩ => by cases r <;> rfl

/-! ### Outer party-`0` and party-`1` oracle-PPT certificates -/

private theorem oppt_initR (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x =>
      low x.1.param.replyBound (simInitRWord x.1.capVal x.1.param.secParam C x.2 x.1.state) :=
  oppt_queryMulInit 0 (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem oppt_respondChal1 (C : Finset (Fin 2)) :
    OPPT encCtxNNB encNetOut fun x =>
      let rest := x.2.2
      low x.1.param.replyBound
        (simRespondChal1Word x.1.capVal x.1.param.secParam C x.2.1 rest.1 rest.2 x.1.state) := by
  dsimp only [simRespondChal1Word]
  exact oppt_req_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (oppt_samplePair (by realize_ppt) (by realize_ppt) (by realize_ppt))

private theorem oppt_sendChal2 (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x =>
      low x.1.param.replyBound
        (simSendChal2Word x.1.capVal x.1.param.secParam C x.2.1 x.2.2 x.1.state) := by
  dsimp only [simSendChal2Word]
  refine oppt_sendChal (by realize_ppt) (by realize_ppt) ?_
  refine oppt_req_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) ?_
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  refine hcomMulIdealNetPort.lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt)) ?_
  exact oppt_samplePair (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem oppt_verifyChal2 (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x =>
      low x.1.param.replyBound
        (simVerifyChal2Word x.1.capVal x.1.param.secParam C x.2.1 x.2.2 x.1.state) := by
  dsimp only [simVerifyChal2Word]
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  refine oppt_opt_pure encChalTriple (fun x => x.1.state.chal2Data.lookup (x.2.1, x.2.2))
    (fun x => (.ack, x.1.state))
    (fun x => by cases x.1.state.chal2Data.lookup (x.2.1, x.2.2) <;> rfl)
    (by realize_ppt) (by realize_ppt) ?_
  apply oppt_poll_ack 0 (sFalse := fun p => p.1.1.state)
    (tag := fun p : (SimCtx × ℕ × ℕ) × ChalTriple =>
      let ctx := p.1.1
      let idx := p.1.2
      checkLoopToPoll (verifyB2SimWord ctx.capVal ctx.param.secParam
        idx.1 idx.2 p.2 (mulCheckReps ctx.param.secParam) ctx.state.hcom))
  · intro _ _ ht
    subst ht
    dsimp only [checkLoopToPoll]
    cases verifyB2SimWord _ _ _ _ _ _ _ <;> rfl
  all_goals realize_ppt

private theorem oppt_openD (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x =>
      low x.1.param.replyBound (simOpenDWord x.1.capVal x.1.param.secParam C x.2 x.1.state) :=
  oppt_openDE 0 (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem oppt_commitU (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x =>
      low x.1.param.replyBound (simCommitUWord x.1.capVal x.1.param.secParam C x.2 x.1.state) :=
  oppt_commitUV 0 1 C (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (fun _ => by realize_ppt) (fun _ => by realize_ppt) (by realize_ppt)

private theorem oppt_finish0 (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x =>
      low x.1.param.replyBound (simFinish0Word x.1.capVal x.1.param.secParam C x.2 x.1.state) := by
  dsimp only [simFinish0Word]
  apply oppt_finish 0 (okOn := fun b => !b)
    (tag := fun p =>
      let ctx := p.1.1
      let bs := p.2.2
      classifyOpen (ctx.state.hcom.stepInput 0
        (.queryOpen (linCheckV ctx.capVal ctx.param.secParam p.1.2 p.2.1.idV bs.1))).1)
  · rintro ⟨x, sp, d, uSim⟩ t ht
    dsimp only at ht ⊢
    rw [ht]
    rcases t with _ | (_ | _) | _ <;> rfl
  all_goals realize_ppt

private theorem oppt_startOT1 (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x =>
      low x.1.param.replyBound
        (simStartOT1Word x.1.capVal x.1.param.secParam C x.2.1 x.2.2 x.1.state) :=
  oppt_queryMulInit 1 (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem oppt_commitOT1 (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x =>
      low x.1.param.replyBound
        (simCommitOT1Word x.1.capVal x.1.param.secParam C x.2.1 x.2.2 x.1.state) := by
  dsimp only [simCommitOT1Word]
  refine oppt_req_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) ?_
  have hRecv : ComputableInPolyTime
      (fun p : (SimCtx × ℕ × ℕ) × MulSpec =>
        let ctx := p.1.1
        let idx := p.1.2
        ctx.state.ot.recvOut (mulOTLen ctx.param.secParam) ⟨p.2, idx.1, idx.2⟩)
      (encProd encCtxNN encMulSpec) (encSilentOption encOTBitsOutput) :=
    (ComputableInPolyTime.fst _ _).comp
      (computable_mulOTWord_stepIn (by realize_ppt) (.const true) (.const (1 : Fin 2))
        (req := fun p : (SimCtx × ℕ × ℕ) × MulSpec =>
          let idx := p.1.2
          ⟨⟨p.2, idx.1, idx.2⟩, .query⟩) (by realize_ppt) (by realize_ppt))
  dsimp only at hRecv
  apply oppt_poll_ack 1
    (tag := fun p : (SimCtx × ℕ × ℕ) × MulSpec =>
      let ctx := p.1.1
      let idx := p.1.2
      classifyOT (mulOTLen ctx.param.secParam)
        (ctx.state.ot.recvOut (mulOTLen ctx.param.secParam) ⟨p.2, idx.1, idx.2⟩))
  · intro _ t ht
    dsimp only at ht
    rw [ht]
    rcases t with _ | (_ | _) | _ <;> rfl
  all_goals realize_ppt

private theorem oppt_check0Com (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x =>
      low x.1.param.replyBound
        (simCheck0ComWord x.1.capVal x.1.param.secParam C x.2.1 x.2.2 x.1.state) := by
  dsimp only [simCheck0ComWord]
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  exact oppt_req_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (hcomMulIdealNetPort.lowerWith_sampleBind
      (ComputableInPolyTime.uniformBits (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))

private theorem oppt_sendChal1 (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x =>
      low x.1.param.replyBound
        (simSendChal1Word x.1.capVal x.1.param.secParam C x.2.1 x.2.2 x.1.state) := by
  dsimp only [simSendChal1Word]
  refine oppt_sendChal (by realize_ppt) (by realize_ppt) ?_
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  exact hcomMulIdealNetPort.lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt))
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_verifyChal1 (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x =>
      low x.1.param.replyBound
        (simVerifyChal1Word x.1.capVal x.1.param.secParam C x.2.1 x.2.2 x.1.state) := by
  dsimp only [simVerifyChal1Word]
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  refine oppt_opt3_pure encBool encBits encBits
    (fun x => x.1.state.p1.choice.lookup (x.2.1, x.2.2))
    (fun x => x.1.state.p1.recvV.lookup (x.2.1, x.2.2))
    (fun x => x.1.state.p1.chal1.lookup (x.2.1, x.2.2))
    (fun x => (.ack, x.1.state))
    (fun x => by
      cases x.1.state.p1.choice.lookup (x.2.1, x.2.2) <;>
        cases x.1.state.p1.recvV.lookup (x.2.1, x.2.2) <;>
        cases x.1.state.p1.chal1.lookup (x.2.1, x.2.2) <;> rfl)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) ?_
  dsimp only
  apply oppt_poll_ack 1
    (tag := fun p : (SimCtx × ℕ × ℕ) × Bool × List Bool × List Bool =>
      let ctx := p.1.1
      let idx := p.1.2
      let vs := p.2.2
      check1Outcome ctx.capVal ctx.param.secParam C idx.1 idx.2 p.2.1 vs.1 vs.2 ctx.state.hcom)
  · intro _ t ht
    dsimp only at ht
    rw [ht]
    rcases t with _ | (_ | _) | _ <;> rfl
  all_goals realize_ppt

private theorem oppt_respondChal2 (C : Finset (Fin 2)) :
    OPPT encCtxNNB encNetOut fun x =>
      let rest := x.2.2
      low x.1.param.replyBound
        (simRespondChal2Word x.1.capVal x.1.param.secParam C x.2.1 rest.1 rest.2 x.1.state) := by
  dsimp only [simRespondChal2Word]
  refine oppt_cond_pure (by realize_ppt) (by realize_ppt) ?_
  refine oppt_opt2_pure encBool encBits
    (fun x => x.1.state.p1.choice.lookup (x.2.1, x.2.2.1))
    (fun x => x.1.state.p1.recvV.lookup (x.2.1, x.2.2.1))
    (fun x => (.ack, x.1.state))
    (fun x => by
      cases x.1.state.p1.choice.lookup (x.2.1, x.2.2.1) <;>
        cases x.1.state.p1.recvV.lookup (x.2.1, x.2.2.1) <;> rfl)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) ?_
  apply oppt_poll_ack 1
    (tag := fun p : (SimCtx × ℕ × ℕ × List Bool) × Bool × List Bool =>
      let ctx := p.1.1
      let args := p.1.2
      let tail := args.2
      (check2Outcome ctx.capVal ctx.param.secParam C
        args.1 tail.1 p.2.1 p.2.2 tail.2 ctx.state.hcom).1)
  · intro _ t ht
    dsimp only at ht
    rw [ht]
    rcases t with _ | (_ | _) | _ <;> rfl
  all_goals realize_ppt

private theorem oppt_openE (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x =>
      low x.1.param.replyBound (simOpenEWord x.1.capVal x.1.param.secParam C x.2 x.1.state) :=
  oppt_openDE 1 (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem oppt_commitV (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x =>
      low x.1.param.replyBound (simCommitVWord x.1.capVal x.1.param.secParam C x.2 x.1.state) :=
  oppt_commitUV 1 0 C (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (fun _ => by realize_ppt) (fun _ => by realize_ppt) (by realize_ppt)

private theorem oppt_finish1 (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x =>
      low x.1.param.replyBound (simFinish1Word x.1.capVal x.1.param.secParam C x.2 x.1.state) := by
  dsimp only [simFinish1Word]
  apply oppt_finish 1 (okOn := fun _ => true)
    (tag := fun p =>
      let ctx := p.1.1
      let bs := p.2.2
      finish1Poll
        (classifyOpen (ctx.state.hcom.stepInput 1
          (.queryOpen (linD ctx.capVal ctx.param.secParam p.1.2 p.2.1.idA))).1)
        (classifyOpen (ctx.state.hcom.stepInput 1
          (.queryOpen (linCheckU ctx.capVal ctx.param.secParam p.1.2 p.2.1.idU bs.1))).1)
        bs.1)
  · rintro ⟨x, sp, e, vSim⟩ t ht
    dsimp only at ht ⊢
    rw [ht]
    cases t <;> rfl
  all_goals realize_ppt

private theorem oppt_abortParty (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd encNat (encFinEnum (Fin 2)))) encNetOut fun x =>
      low x.1.param.replyBound
        (simAbortPartyWord x.1.capVal C x.2.1 x.2.2 x.1.state) := by
  dsimp only [simAbortPartyWord]
  exact hcomMulIdealNetPort.lowerWith_ite (by realize_ppt)
    (oppt_abortOne 0 (by realize_ppt) (by realize_ppt))
    (oppt_abortOne 1 (by realize_ppt) (by realize_ppt))

/-! ### Top-level `MulNetQ`, `HetMultiNetQ`, and `wordHandle` dispatch -/

private theorem oppt_simNetWord_unary (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 7)) encNat)) encNetOut fun z =>
      low z.1.param.replyBound (simNetWord z.1.capVal z.1.param.secParam C
        (mulNetQEquiv.symm (.inl (.inl z.2))) z.1.state) := by
  refine oppt_tagged (f := fun (t : Fin 7) (x : SimCtx × ℕ) =>
    low x.1.param.replyBound (simNetWord x.1.capVal x.1.param.secParam C
      (mulNetQEquiv.symm (.inl (.inl (t, x.2)))) x.1.state)) fun t => ?_
  fin_cases t
  · exact oppt_initR C
  · exact oppt_openD C
  · exact oppt_openE C
  · exact oppt_commitU C
  · exact oppt_commitV C
  · exact oppt_finish0 C
  · exact oppt_finish1 C

private theorem oppt_simNetWord_pair (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 8)) (encProd encNat encNat)))
      encNetOut fun z =>
      low z.1.param.replyBound (simNetWord z.1.capVal z.1.param.secParam C
        (mulNetQEquiv.symm (.inl (.inr z.2))) z.1.state) := by
  refine oppt_tagged (f := fun (t : Fin 8) (x : SimCtx × ℕ × ℕ) =>
    low x.1.param.replyBound (simNetWord x.1.capVal x.1.param.secParam C
      (mulNetQEquiv.symm (.inl (.inr (t, x.2)))) x.1.state)) fun t => ?_
  fin_cases t
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · exact oppt_startOT1 C
  · exact oppt_commitOT1 C
  · exact oppt_check0Com C
  · exact oppt_sendChal1 C
  · exact oppt_verifyChal1 C
  · exact oppt_sendChal2 C
  · exact oppt_verifyChal2 C

private theorem oppt_simNetWord (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx encMulNetQ) encNetOut fun x =>
      low x.1.param.replyBound (simNetWord x.1.capVal x.1.param.secParam C x.2 x.1.state) := by
  refine IsOraclePPTOn.transport_snd (eb' := encMulNetQWire) mulNetQEquiv (.of_eq fun _ => rfl) ?_
  refine IsOraclePPTOn.of_sum_snd
    (IsOraclePPTOn.of_sum_snd (oppt_simNetWord_unary C) (oppt_simNetWord_pair C))
    (IsOraclePPTOn.of_sum_snd ?_ (oppt_abortParty C))
  refine oppt_tagged (f := fun (b : Bool) (x : SimCtx × ℕ × ℕ × List Bool) =>
    low x.1.param.replyBound (simNetWord x.1.capVal x.1.param.secParam C
      (mulNetQEquiv.symm (.inr (.inl (b, x.2)))) x.1.state)) fun b => ?_
  cases b
  · exact oppt_respondChal1 C
  · exact oppt_respondChal2 C

private def compNetQToSum : HComMulCompNetQ → MulNetQ ⊕ (Fin 2 × List Bool)
  | .outer nq => .inl nq
  | .sub j subQ => .inr (j, (hcomMulSubRoutedNetPort j).query subQ)

private theorem oppt_liftSub (j : Fin 2)
    {f : SimCtx × RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j) →
      ProbOracleComp HComMulIdealNetSpec
        (RoutedNetR (HComMulSubOut j) (HComMulIdealNR j) × HComMulSimWordState)}
    (hf : OPPT (encProd encSimCtx (hcomMulSubRoutedNetPort j).query)
      (encProd (hcomMulSubRoutedNetPort j).reply encHComMulSimWordState)
      fun z => low z.1.param.replyBound (f z)) :
    OPPT (encProd encSimCtx encBits) encRealOut fun x =>
      low x.1.param.replyBound
        ((fun p => (Sum.inr (Sum.inr ⟨j, p.1⟩), p.2)) <$>
          f (x.1, (hcomMulSubRoutedNetPort j).queryDecoder.decode x.2)) := by
  have _ := (hcomMulSubRoutedNetPort j).queryDecoder.computableInPolyTime
  have _ := (ComputableInPolyTime.id' (encIn := (hcomMulSubRoutedNetPort j).reply)).encoding_comp
  have hr : ComputableInPolyTime
      (fun r : RoutedNetR (HComMulSubOut j) (HComMulIdealNR j) =>
        (Sum.inr (Sum.inr ⟨j, r⟩) : RoutedNetR HComMulOutput HComMulCompNetR))
      (hcomMulSubRoutedNetPort j).reply hcomMulRealNetPort.reply :=
    (by realize_ppt : ComputableInPolyTime
      (fun r => true :: true :: encProd (encFinite (Fin 2)) encBits
        (j, (hcomMulSubRoutedNetPort j).reply r))
      (hcomMulSubRoutedNetPort j).reply encBits).of_enc_eq fun _ => rfl
  exact oppt_map (hf.preprocess (prepare := fun x : SimCtx × List Bool =>
    (x.1, (hcomMulSubRoutedNetPort j).queryDecoder.decode x.2)) (by realize_ppt))
    ((hr.comp (.fst _ _)).prod (.snd _ _))

private theorem oppt_compNet (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx hcomMulCompNetPort.query) encRealOut fun x =>
      low x.1.param.replyBound
        (simHandleWord (fun _ => x.1.capVal) x.1.param.secParam C (.inr x.2) x.1.state) := by
  have hLiftOuter : ComputableInPolyTime
      (fun r : MulNetR => (Sum.inr (Sum.inl r) : RoutedNetR HComMulOutput HComMulCompNetR))
      encMulNetR hcomMulRealNetPort.reply := by
    have _ := (ComputableInPolyTime.id' (encIn := encMulNetR)).encoding_comp
    exact (by realize_ppt : ComputableInPolyTime
      (fun r : MulNetR => true :: false :: encMulNetR r) encMulNetR encBits).of_enc_eq fun _ => rfl
  have hOuter : OPPT (encProd encSimCtx encMulNetQ) encRealOut fun x =>
      low x.1.param.replyBound
        ((fun p => (Sum.inr (Sum.inl p.1), p.2)) <$>
          simNetWord x.1.capVal x.1.param.secParam C x.2 x.1.state) :=
    oppt_map (oppt_simNetWord C) ((hLiftOuter.comp (.fst _ _)).prod (.snd _ _))
  have hSub : OPPT (encProd encSimCtx (encProd (encFinite (Fin 2)) encBits)) encRealOut fun z =>
      low z.1.param.replyBound
        (simHandleWord (fun _ => z.1.capVal) z.1.param.secParam C
          (.inr (.sub z.2.1 ((hcomMulSubRoutedNetPort z.2.1).queryDecoder.decode z.2.2)))
          z.1.state) := by
    refine oppt_tagged (f := fun (j : Fin 2) (x : SimCtx × List Bool) =>
      low x.1.param.replyBound
        (simHandleWord (fun _ => x.1.capVal) x.1.param.secParam C
          (.inr (.sub j ((hcomMulSubRoutedNetPort j).queryDecoder.decode x.2)))
          x.1.state)) fun j => ?_
    match j with
    | 0 => exact oppt_liftSub 0 (oppt_sub0 C)
    | 1 => exact oppt_liftSub 1 (oppt_sub1 C)
  have hToSum : ComputableInPolyTime compNetQToSum hcomMulCompNetPort.query
      (encSum encMulNetQ (encProd (encFinite (Fin 2)) encBits)) :=
    .of_eq fun q => by cases q <;> rfl
  refine ((IsOraclePPTOn.sumElimSnd hOuter hSub).preprocess
    ((ComputableInPolyTime.fst _ _).prod (hToSum.comp (.snd _ _)))).of_eq fun ⟨_, q⟩ => ?_
  cases q with
  | outer _ => rfl
  | sub j subQ =>
    simp only [Function.comp_apply, compNetQToSum, Sum.elim_inr,
      (hcomMulSubRoutedNetPort j).queryDecoder.decode_enc]

/-- One activation of `hComMulSimWord cap`, lowered over `hcomMulIdealNetPort` and decoding its
query and state through `hcomMulRealNetPort` and `hcomMulSimWordStateDecoder`, is uniform strict
oracle PPT whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem isOraclePPTOn_hComMulSimWord_wordHandle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits) fun x =>
      wordHandle (hComMulSimWord cap) (WordInterface.net hcomMulIdealNetPort)
        (WordInterface.net hcomMulRealNetPort)
        (fun _ _ => WordCodec.ofDecoder hcomMulSimWordStateDecoder) x.1 x.2.1 x.2.2 := by
  have harg : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      (SimCtx.mk x.1 (cap x.1.secParam) (hcomMulSimWordStateDecoder.decode x.2.2),
        hcomMulRealNetPort.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encSimCtx hcomMulRealNetPort.query) := by
    realize_ppt [encHandlerCall]
  have hHandle : ∀ C : Finset (Fin 2),
      OPPT (encProd encSimCtx hcomMulRealNetPort.query) encRealOut fun z =>
        low z.1.param.replyBound
          (simHandleWord (fun _ => z.1.capVal) z.1.param.secParam C z.2 z.1.state) := fun C =>
    IsOraclePPTOn.of_sum_snd (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)) (oppt_compNet C)
  have hAll := IsOraclePPTOn.finite_cases
    (tagEncoding := encFinite (Finset (Fin 2)))
    (tag := fun z : SimCtx × RoutedNetQ 2 HComMulInput HComMulCompNetQ => z.1.param.corrupted)
    (by realize_ppt) hHandle
  exact ((hAll.preprocess harg).map
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)).of_eq fun _ => rfl

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

end
