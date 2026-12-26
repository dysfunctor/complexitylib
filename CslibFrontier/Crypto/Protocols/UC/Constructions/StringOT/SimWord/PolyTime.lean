/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.LinAlgPolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.WordState
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Handler Certificate for `stringOTSimWord`

Proves the uniform strict oracle-PPT handler certificate `isOraclePPTOn_stringOTSimWord_wordHandle`
for the lowered `wordHandle` of `stringOTSimWord len` (`Constructions.StringOT.SimWord.Core`) over
`fotFixedLenIdealNetPort` and `stringOTRoutedNetPort`, assuming
`ComputableInPolyTime len encUnary encUnary`.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.isOraclePPTOn_stringOTSimWord_wordHandle`:
  the lowered `wordHandle` of `stringOTSimWord len` is uniform strict oracle PPT whenever
  `ComputableInPolyTime len encUnary encUnary`.

## Scope and guarantees

Operates inside this library's two-party, static-corruption, pull-based word-port UC model
(`UC.WordInterface`, `UC.PPT`); no equivalence with interactive Turing machine UC [Canetti2020] is
claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.StringOT

private abbrev idealIf := WordInterface.net fotFixedLenIdealNetPort
private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp IdealNetSpec α) :
    FunctionOracleComp Unit α :=
  ProbOracleComp.lowerWith idealIf b p

private abbrev SimOut : Type :=
  RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState

private noncomputable abbrev encSimOut : SimOut ↪ List Bool :=
  encProd stringOTRoutedNetPort.reply encStringOTSimWordState

private abbrev SimCtx : Type := PPTParam 2 × StringOTSimWordState
private noncomputable abbrev encSimCtx : SimCtx ↪ List Bool :=
  encProd (encPPTParam 2) encStringOTSimWordState

private abbrev SimIn : Type :=
  SimCtx × RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ

private noncomputable abbrev encSimIn : SimIn ↪ List Bool :=
  encProd encSimCtx stringOTRoutedNetPort.query

/-! ### Polynomial-time helpers for `StringOTSimWordState` and wire payloads -/

private theorem finite_subNetQ : Finite (RoutedNetQ 2 (OTInput Bool) OTBackdoor) := by
  have := finite_otInputBool
  have : Finite OTBackdoor := Finite.of_equiv _ otBackdoorEquiv.symm
  infer_instance

@[local fun_prop] private theorem computable_subAt {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTSimWordState} {sid : α → ℕ}
    (hs : ComputableInPolyTime s ea encStringOTSimWordState)
    (hsid : ComputableInPolyTime sid ea encNat) :
    ComputableInPolyTime (fun a => (s a).subAt (sid a)) ea encOTBoolState := by
  realize_ppt [StringOTSimWordState.subAt]

@[local fun_prop] private theorem computable_effectiveRecvCipher {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTSimWordState} (hs : ComputableInPolyTime s ea encStringOTSimWordState) :
    ComputableInPolyTime (fun a => (s a).effectiveRecvCipher) ea
      (encSilentOption encStringOTCipher) := by
  realize_ppt [StringOTSimWordState.effectiveRecvCipher]

@[local fun_prop] private theorem computable_revList {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTSimWordState} {b : α → Bool}
    (hs : ComputableInPolyTime s ea encStringOTSimWordState)
    (hb : ComputableInPolyTime b ea encBool) :
    ComputableInPolyTime (fun a => (s a).revList (b a)) ea encRevList := by
  realize_ppt [StringOTSimWordState.revList]

@[local fun_prop] private theorem computable_recordRev {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTSimWordState} {b bit : α → Bool} {sid : α → ℕ}
    (hs : ComputableInPolyTime s ea encStringOTSimWordState)
    (hb : ComputableInPolyTime b ea encBool)
    (hsid : ComputableInPolyTime sid ea encNat)
    (hbit : ComputableInPolyTime bit ea encBool) :
    ComputableInPolyTime (fun a => (s a).recordRev (b a) (sid a) (bit a)) ea
      encStringOTSimWordState := by
  realize_ppt [StringOTSimWordState.recordRev]

@[local fun_prop] private theorem computable_setSentCipher {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTSimWordState} {c : α → StringOTCipher}
    (hs : ComputableInPolyTime s ea encStringOTSimWordState)
    (hc : ComputableInPolyTime c ea encStringOTCipher) :
    ComputableInPolyTime (fun a => (s a).setSentCipher (c a)) ea encStringOTSimWordState := by
  realize_ppt [StringOTSimWordState.setSentCipher]

@[local fun_prop] private theorem computable_allDelivered {α : Type} {ea : α ↪ List Bool}
    {N : α → ℕ} {s : α → StringOTSimWordState}
    (hN : ComputableInPolyTime N ea encUnary)
    (hs : ComputableInPolyTime s ea encStringOTSimWordState) :
    ComputableInPolyTime (fun a => (s a).allDelivered (N a)) ea encBool := by
  have hi : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd ea encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.snd _ _)
  exact ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hN) (by realize_ppt)

@[local fun_prop] private theorem computable_extractMsgs {α : Type} {ea : α ↪ List Bool}
    {N l M : α → ℕ} {s : α → StringOTSimWordState} {c : α → StringOTCipher}
    (hN : ComputableInPolyTime N ea encUnary) (hl : ComputableInPolyTime l ea encUnary)
    (hM : ComputableInPolyTime M ea encUnary)
    (hs : ComputableInPolyTime s ea encStringOTSimWordState)
    (hc : ComputableInPolyTime c ea encStringOTCipher) :
    ComputableInPolyTime (fun a => (s a).extractMsgs (N a) (l a) (M a) (c a)) ea
      encOTBitsMsgs := by
  have := finite_otBoolState
  have hm0 : ComputableInPolyTime (fun st : OTState Bool => (st.senderMsgs.map (·.m₀)).getD false)
      encOTBoolState encBool := .of_finite _
  have hm1 : ComputableInPolyTime (fun st : OTState Bool => (st.senderMsgs.map (·.m₁)).getD false)
      encOTBoolState encBool := .of_finite _
  have hi : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd ea encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.snd _ _)
  have hr0 : ComputableInPolyTime (fun a => (List.range (N a)).map fun i =>
      (((s a).subAt i).senderMsgs.map (·.m₀)).getD false) ea encBits :=
    ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hN) (by realize_ppt)
  have hr1 : ComputableInPolyTime (fun a => (List.range (N a)).map fun i =>
      (((s a).subAt i).senderMsgs.map (·.m₁)).getD false) ea encBits :=
    ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hN) (by realize_ppt)
  realize_ppt [StringOTSimWordState.extractMsgs]

@[local fun_prop] private theorem computable_routedReply_cipher {α : Type} {ea : α ↪ List Bool}
    {c : α → Option StringOTCipher}
    (hc : ComputableInPolyTime c ea (encSilentOption encStringOTCipher)) :
    ComputableInPolyTime
      (fun a => (.inr (.inl (.cipher (c a))) : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
      ea stringOTRoutedNetPort.reply := by
  unfold stringOTRoutedNetPort stringOTRealNetPort WordPort.dynNet WordPort.ofEquiv
    WordPort.ofDecoder WordPort.sum
  realize_ppt

@[local fun_prop] private theorem computable_routedReply_subParty {α : Type} {ea : α ↪ List Bool}
    {o : α → Option (OTOutput Bool)} (ho : ComputableInPolyTime o ea fotBoolPartyPort.reply) :
    ComputableInPolyTime
      (fun a => (.inr (.inr (.inl (o a))) : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
      ea stringOTRoutedNetPort.reply := by
  unfold stringOTRoutedNetPort stringOTRealNetPort WordPort.dynNet WordPort.ofEquiv
    WordPort.ofDecoder WordPort.sum
  realize_ppt

@[local fun_prop] private theorem computable_routedReply_subBack {α : Type} {ea : α ↪ List Bool}
    {r : α → OTBackdoorReply} (hr : ComputableInPolyTime r ea fotBoolBackPort.reply) :
    ComputableInPolyTime
      (fun a => (.inr (.inr (.inr (r a))) : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
      ea stringOTRoutedNetPort.reply := by
  unfold stringOTRoutedNetPort stringOTRealNetPort WordPort.dynNet WordPort.ofEquiv
    WordPort.ofDecoder WordPort.sum
  realize_ppt

@[local fun_prop] private theorem computable_idealSend {α : Type} {ea : α ↪ List Bool}
    {msgs : α → OTMessages (List Bool)} (hm : ComputableInPolyTime msgs ea encOTBitsMsgs) :
    ComputableInPolyTime
      (fun a => (.inl ((0 : Fin 2), OTInput.send (msgs a)) :
        RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      ea fotFixedLenIdealNetPort.query := by
  have h1 : ComputableInPolyTime
      (fun a => (.inl ((0 : Fin 2), (Sum.inl (msgs a) : OTMessages (List Bool) ⊕ Option Bool)) :
        (Fin 2 × (OTMessages (List Bool) ⊕ Option Bool)) ⊕ OTBackdoor))
      ea (encSum (encProd (encFinEnum (Fin 2)) (encSum encOTBitsMsgs (encSilentOption encBool)))
        fotBoolBackPort.query) := by realize_ppt
  exact h1.of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computable_otState_status :
    ComputableInPolyTime OTState.status encOTBoolState encOTStatus := by
  have := finite_otBoolState
  exact .of_finite _

@[local fun_prop] private theorem computable_otBackdoorReply_status :
    ComputableInPolyTime OTBackdoorReply.status encOTStatus fotBoolBackPort.reply := by
  have := finite_otStatus
  exact .of_finite _

@[local fun_prop] private theorem computable_fotBoolInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × OTInput Bool) × OTState Bool => fotBoolInput p.1.1 p.1.2 p.2)
      (encProd fotBoolPartyPort.query encOTBoolState)
      (encProd fotBoolPartyPort.reply encOTBoolState) := by
  have := finite_otInputBool
  have := finite_otBoolState
  exact .of_finite _

/-! ### Lowered sampling and ideal-oracle helpers -/

private theorem oppt_sampleBits {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim n : α → ℕ} {k : α → List Bool → ProbOracleComp IdealNetSpec β}
    (hn : ComputableInPolyTime n ea encUnary)
    (hk : IsOraclePPTOn (Operation := Unit) (encProd ea encBits) eb fun p =>
      low (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn (Operation := Unit) ea eb fun a =>
      low (lim a) (ProbOracleComp.sample (uniformBits (n a)) >>= k a) :=
  idealIf.isOraclePPTOn_lowerWith_sampleBind (ComputableInPolyTime.uniformBits hn) hk

private theorem oppt_sampleAffBind {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim N : α → ℕ} {rev : α → List (ℕ × Bool)}
    {k : α → List Bool → ProbOracleComp IdealNetSpec β}
    (hN : ComputableInPolyTime N ea encUnary) (hrev : ComputableInPolyTime rev ea encRevList)
    (hk : IsOraclePPTOn (Operation := Unit) (encProd ea encBits) eb fun p =>
      low (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn (Operation := Unit) ea eb fun a =>
      low (lim a) (ProbOracleComp.sample (sampleAffWord (N a) (rev a)) >>= k a) :=
  idealIf.isOraclePPTOn_lowerWith_sampleBind
    ((ComputableInPolyTime.uniformBits hN).map_with (f := fun a u => completeAff (N a) (rev a) u)
      (by realize_ppt))
    hk

private theorem oppt_idealBackdoor_bind {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} (bq : OTBackdoor)
    {k : α → RoutedNetR (OTOutput (List Bool)) OTBackdoorReply → ProbOracleComp IdealNetSpec β}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hk : IsOraclePPTOn (Operation := Unit) (encProd ea fotFixedLenIdealNetPort.reply) eb fun p =>
      low (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn (Operation := Unit) ea eb fun a =>
      low (lim a) (ProbOracleComp.query (spec := IdealNetSpec) (.inr bq) >>= k a) :=
  idealIf.isOraclePPTOn_lowerWith_bind
    (fotFixedLenIdealNetPort.isOraclePPTOn_netCall
      (ComputableInPolyTime.const (encIn := ea) (encOut := fotFixedLenIdealNetPort.query) (.inr bq))
      hlim)
    hk

private theorem oppt_idealDeliver_cond {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ}
    {c : α → Bool} {r : α → RoutedNetR (OTOutput (List Bool)) StringOTCompNetR}
    {s1 : α → StringOTSimWordState}
    (hc : ComputableInPolyTime c ea encBool) (hlim : ComputableInPolyTime lim ea encUnary)
    (hr : ComputableInPolyTime r ea stringOTRoutedNetPort.reply)
    (hs1 : ComputableInPolyTime s1 ea encStringOTSimWordState) :
    IsOraclePPTOn (Operation := Unit) ea encSimOut fun a =>
      low (lim a) (if c a then do
        let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
        return (r a, { s1 a with idealDelivered := true })
      else pure (r a, s1 a)) :=
  idealIf.isOraclePPTOn_lowerWith_cond hc
    (oppt_idealBackdoor_bind .deliver hlim (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_cond_pure {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ}
    {c : α → Bool} {t e : α → SimOut}
    (hc : ComputableInPolyTime c ea encBool)
    (ht : ComputableInPolyTime t ea encSimOut) (he : ComputableInPolyTime e ea encSimOut) :
    IsOraclePPTOn (Operation := Unit) ea encSimOut fun a =>
      low (lim a) (if c a then pure (t a) else pure (e a)) :=
  idealIf.isOraclePPTOn_lowerWith_cond hc
    (idealIf.isOraclePPTOn_lowerWith_pure ht) (idealIf.isOraclePPTOn_lowerWith_pure he)

private theorem oppt_idealAbort_cond {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ}
    {c : α → Bool} {r : α → RoutedNetR (OTOutput (List Bool)) StringOTCompNetR}
    {s1 : α → StringOTSimWordState}
    (hc : ComputableInPolyTime c ea encBool) (hlim : ComputableInPolyTime lim ea encUnary)
    (hr : ComputableInPolyTime r ea stringOTRoutedNetPort.reply)
    (hs1 : ComputableInPolyTime s1 ea encStringOTSimWordState) :
    IsOraclePPTOn (Operation := Unit) ea encSimOut fun a =>
      low (lim a) (if c a then do
        let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort)
        return (r a, { s1 a with idealAborted := true })
      else pure (r a, s1 a)) :=
  idealIf.isOraclePPTOn_lowerWith_cond hc
    (oppt_idealBackdoor_bind .abort hlim (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_queryIdealStatus {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary) :
    IsOraclePPTOn (Operation := Unit) ea encOTStatus fun a =>
      low (lim a) queryIdealStatus := by
  have := finite_otBackdoorReply
  have hq := fotFixedLenIdealNetPort.isOraclePPTOn_netCall
    (ComputableInPolyTime.const (encIn := ea) (encOut := fotFixedLenIdealNetPort.query)
      (.inr .query)) hlim
  have hex : ComputableInPolyTime
      (fun r : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply =>
        match r with | .inr (.status st) => st | _ => ⟨false, false, false, false⟩)
      fotFixedLenIdealNetPort.reply encOTStatus := by
    have hr : ComputableInPolyTime
        (fun br : OTBackdoorReply =>
          match br with | .status st => st | .ack => ⟨false, false, false, false⟩)
        fotBoolBackPort.reply encOTStatus := .of_finite _
    exact (show ComputableInPolyTime
      (Sum.elim (fun _ : Option (OTOutput (List Bool)) => ⟨false, false, false, false⟩)
        (fun br : OTBackdoorReply =>
          match br with | .status st => st | .ack => ⟨false, false, false, false⟩))
      fotFixedLenIdealNetPort.reply encOTStatus by
      unfold fotFixedLenIdealNetPort WordPort.sum
      realize_ppt).of_enc_eq
      fun r => by rcases r with _ | (_ | _) <;> rfl
  have h : IsOraclePPTOn (Operation := Unit) ea encOTStatus fun a =>
      low (lim a) (do
        let r ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .query)
        pure (match r with | .inr (.status st) => st | _ => ⟨false, false, false, false⟩)) :=
    idealIf.isOraclePPTOn_lowerWith_bind hq
      (idealIf.isOraclePPTOn_lowerWith_pure
        (hex.comp (ComputableInPolyTime.snd ea fotFixedLenIdealNetPort.reply)))
  exact h.of_eq fun _ => by
    dsimp only [queryIdealStatus]
    refine congrArg (low _) (congrArg (Bind.bind _) (funext fun r => ?_))
    rcases r with _ | (_ | _) <;> rfl

private theorem oppt_extractIdealMsg {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {b : α → Bool}
    (hlim : ComputableInPolyTime lim ea encUnary) (hb : ComputableInPolyTime b ea encBool) :
    IsOraclePPTOn (Operation := Unit) ea encBits fun a =>
      low (lim a) (extractIdealMsg (b a)) := by
  have h1 := fotFixedLenIdealNetPort.isOraclePPTOn_netCall
    ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := fotFixedLenIdealNetPort.query)
      fun bit => .inl ((1 : Fin 2), OTInput.choose bit)).comp hb) hlim
  have h2 := fotFixedLenIdealNetPort.isOraclePPTOn_netCall
    (ComputableInPolyTime.const (encIn := encProd ea fotFixedLenIdealNetPort.reply)
      (encOut := fotFixedLenIdealNetPort.query) (.inr .deliver))
    (limit := fun p : α × _ => lim p.1)
    (hlim.comp (ComputableInPolyTime.fst ea fotFixedLenIdealNetPort.reply))
  have h3 := fotFixedLenIdealNetPort.isOraclePPTOn_netCall
    (ComputableInPolyTime.const
      (encIn := encProd (encProd ea fotFixedLenIdealNetPort.reply) fotFixedLenIdealNetPort.reply)
      (encOut := fotFixedLenIdealNetPort.query) (.inl ((1 : Fin 2), OTInput.query)))
    (limit := fun p : (α × _) × _ => lim p.1.1)
    (hlim.comp ((ComputableInPolyTime.fst ea fotFixedLenIdealNetPort.reply).comp
      (ComputableInPolyTime.fst (encProd ea fotFixedLenIdealNetPort.reply)
        fotFixedLenIdealNetPort.reply)))
  have hout : ComputableInPolyTime (fun o : Option (OTOutput (List Bool)) =>
      ((o.map (otOutputEquiv (List Bool))).getD none).getD [])
      fotFixedLenPartyPort.reply encBits :=
    (show ComputableInPolyTime (fun x : Option (Option (List Bool)) => (x.getD none).getD [])
      (encSilentOption (encSilentOption encBits)) encBits by realize_ppt).comp
      (ComputableInPolyTime.of_eq fun o => by rcases o with _ | (_ | _) <;> rfl)
  have hex : ComputableInPolyTime
      (fun r : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply =>
        match r with | .inl (some (.delivered m)) => m | _ => [])
      fotFixedLenIdealNetPort.reply encBits :=
    (show ComputableInPolyTime
      (Sum.elim (fun o : Option (OTOutput (List Bool)) =>
        ((o.map (otOutputEquiv (List Bool))).getD none).getD [])
        (fun _ : OTBackdoorReply => []))
      fotFixedLenIdealNetPort.reply encBits by
      unfold fotFixedLenIdealNetPort WordPort.sum
      realize_ppt).of_enc_eq
      fun r => by rcases r with (_ | (_ | _)) | _ <;> rfl
  have h : IsOraclePPTOn (Operation := Unit) ea encBits fun a =>
      low (lim a) (do
        let _ ← ProbOracleComp.query (spec := IdealNetSpec)
          (.inl ((1 : Fin 2), OTInput.choose (b a)))
        let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
        let r ← ProbOracleComp.query (spec := IdealNetSpec) (.inl ((1 : Fin 2), OTInput.query))
        pure (match r with | .inl (some (.delivered m)) => m | _ => [])) :=
    idealIf.isOraclePPTOn_lowerWith_bind h1 <|
      idealIf.isOraclePPTOn_lowerWith_bind h2 <|
        idealIf.isOraclePPTOn_lowerWith_bind h3 <|
          idealIf.isOraclePPTOn_lowerWith_pure
            (hex.comp (ComputableInPolyTime.snd _ fotFixedLenIdealNetPort.reply))
  exact h.of_eq fun _ => by
    dsimp only [extractIdealMsg]
    refine congrArg (low _) (congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun r => ?_))))
    rcases r with (_ | (_ | _)) | _ <;> rfl

/-! ### Per-handler strict oracle-PPT proofs -/

private theorem oppt_simReadCipherCorruptRecvWord {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) (encProd (encProd encSimCtx encBits) encBits) encSimOut
      fun z => low z.1.1.1.replyBound
        (simReadCipherCorruptRecvWord len z.1.1.1.secParam z.1.2 z.2 z.1.1.2) := by
  refine idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ <|
    idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ <|
      idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ?_
  · exact oppt_sampleBits (by realize_ppt) <| oppt_sampleBits (by realize_ppt) <|
      idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)
  · exact idealIf.isOraclePPTOn_lowerWith_bind
      (oppt_extractIdealMsg (by realize_ppt) (ComputableInPolyTime.const false)) <|
      oppt_sampleAffBind (by realize_ppt) (by realize_ppt) <| oppt_sampleBits (by realize_ppt) <|
        idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)
  · exact idealIf.isOraclePPTOn_lowerWith_bind
      (oppt_extractIdealMsg (by realize_ppt) (ComputableInPolyTime.const true)) <|
      oppt_sampleAffBind (by realize_ppt) (by realize_ppt) <| oppt_sampleBits (by realize_ppt) <|
        idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)
  · exact oppt_sampleBits (by realize_ppt) <| oppt_sampleBits (by realize_ppt) <|
      idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)

private theorem oppt_simReadCipherWord {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimCtx encSimOut fun x =>
      low x.1.replyBound (simReadCipherWord len x.1.secParam x.1.corrupted x.2) := by
  refine idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)) <|
    idealIf.isOraclePPTOn_lowerWith_bind (oppt_queryIdealStatus (by realize_ppt)) <|
      idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
        (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)) <|
        oppt_sampleBits (by realize_ppt) <| oppt_sampleBits (by realize_ppt) <|
          idealIf.isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_ ?_
  · exact oppt_sampleBits (by realize_ppt) <| oppt_sampleBits (by realize_ppt) <|
      idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)
  · exact (oppt_simReadCipherCorruptRecvWord hlen).preprocess
      (prepare := fun z : (((SimCtx × OTStatus) × List Bool) × List Bool) =>
        ((z.1.1.1, z.1.2), z.2)) (by realize_ppt)

private theorem oppt_simDeliverCipherWord {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimCtx encSimOut fun x =>
      low x.1.replyBound (simDeliverCipherWord len x.1.secParam x.1.corrupted x.2) :=
  idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
      (oppt_idealDeliver_cond (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
      (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_simDeliverSubCorruptRecv_noneExt {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd (encProd encSimCtx encNat) encBool) encOTStatus) encStringOTCipher)
      encSimOut fun q =>
        low q.1.1.1.1.1.replyBound
          (simDeliverSubCorruptRecvNoneExtWord len q.1.1.1.1.1.secParam q.1.1.1.2 q.1.1.2
            q.2 q.1.1.1.1.2) := by
  dsimp only [simDeliverSubCorruptRecvNoneExtWord, simDeliverSubCorruptRecvSetBit]
  refine idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ ?_
  · exact idealIf.isOraclePPTOn_lowerWith_sampleBool eval_unifBool
      (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  · refine idealIf.isOraclePPTOn_lowerWith_bind
      (oppt_extractIdealMsg (by realize_ppt) (by realize_ppt)) ?_
    refine idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
      (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))
    refine idealIf.isOraclePPTOn_lowerWith_sampleBind
      ((ComputableInPolyTime.uniformBits
        (n := fun z : (((((SimCtx × ℕ) × Bool) × OTStatus) × StringOTCipher) × List Bool) =>
          stringOTCount len z.1.1.1.1.1.1.secParam)
        (by realize_ppt)).map_with (right := encBits) (by realize_ppt)) ?_
    have hget : ComputableInPolyTime
        (fun z :
          (((((SimCtx × ℕ) × Bool) × OTStatus) × StringOTCipher) × List Bool) × List Bool =>
          z.2.getD z.1.1.1.1.1.2 false)
        (encProd (encProd (encProd (encProd (encProd (encProd encSimCtx encNat) encBool)
          encOTStatus) encStringOTCipher) encBits) encBits) encBool :=
      ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encBits) false
        (by realize_ppt) (by realize_ppt)
    exact idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)

private theorem oppt_simDeliverSubCorruptRecvWord {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encNat) encSimOut fun x =>
      low x.1.1.replyBound (simDeliverSubCorruptRecvWord len x.1.1.secParam x.2 x.1.2) := by
  have hsome : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encSimCtx encNat) encBool) encSimOut fun q =>
      low q.1.1.1.replyBound
        (simDeliverSubCorruptRecvSomeWord len q.1.1.1.secParam q.1.2 q.2 q.1.1.2) := by
    dsimp only [simDeliverSubCorruptRecvSomeWord, simDeliverSubCorruptRecvSetBit]
    have hget : ComputableInPolyTime
        (fun z : ((((SimCtx × ℕ) × Bool) × OTStatus) × StringOTCipher) × (Bool × List Bool) =>
          z.2.2.getD z.1.1.1.1.2 false)
        (encProd (encProd (encProd (encProd (encProd encSimCtx encNat) encBool) encOTStatus)
          encStringOTCipher) (encProd encBool encBits)) encBool :=
      ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encBits) false
        (by realize_ppt) (by realize_ppt)
    exact idealIf.isOraclePPTOn_lowerWith_bind (oppt_queryIdealStatus (by realize_ppt)) <|
      idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
        (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)) <|
        idealIf.isOraclePPTOn_lowerWith_optionCases encStringOTCipher
          (o := fun q : ((SimCtx × ℕ) × Bool) × OTStatus => q.1.1.1.2.sentCipher) (by realize_ppt)
          (idealIf.isOraclePPTOn_lowerWith_optionCases (encProd encBool encBits)
            (o := fun q => q.1.1.1.1.2.extracted) (by realize_ppt)
            (idealIf.isOraclePPTOn_lowerWith_ite (by realize_ppt)
              (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))
              (idealIf.isOraclePPTOn_lowerWith_sampleBool eval_unifBool
                (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))))
            (oppt_simDeliverSubCorruptRecv_noneExt hlen))
          (idealIf.isOraclePPTOn_lowerWith_sampleBool eval_unifBool
            (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
  exact idealIf.isOraclePPTOn_lowerWith_optionCases encBool
    (lim := fun x : SimCtx × ℕ => x.1.1.replyBound)
    (o := fun x : SimCtx × ℕ => (x.1.2.subAt x.2).receiverChoice) (by realize_ppt) hsome
    (idealIf.isOraclePPTOn_lowerWith_pure
      (f := fun x : SimCtx × ℕ => ((.inr (.inr (.inr .ack)), x.1.2) : SimOut)) (by realize_ppt))

private theorem oppt_simDeliverSubWord {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encNat) encSimOut fun x =>
      low x.1.1.replyBound (simDeliverSubWord len x.1.1.secParam x.1.1.corrupted x.2 x.1.2) := by
  have _ : ComputableInPolyTime
      (fun x : SimCtx × ℕ => decide (x.2 < stringOTCount len x.1.1.secParam))
      (encProd encSimCtx encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt)
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  refine idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)) <|
    idealIf.isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_
      (oppt_cond_pure (by realize_ppt) (by realize_ppt) (by realize_ppt))
  refine idealIf.isOraclePPTOn_lowerWith_ite (by realize_ppt)
    (idealIf.isOraclePPTOn_lowerWith_ite (by realize_ppt)
      (oppt_cond_pure (by realize_ppt) (by realize_ppt) (by realize_ppt)) ?_)
    (idealIf.isOraclePPTOn_lowerWith_ite (by realize_ppt)
      (oppt_simDeliverSubCorruptRecvWord hlen)
      (idealIf.isOraclePPTOn_lowerWith_bind (oppt_queryIdealStatus (by realize_ppt)) <|
        idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
          (oppt_idealDeliver_cond (by realize_ppt) (by realize_ppt) (by realize_ppt)
            (by realize_ppt))
          (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))))
  refine idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)) <|
    idealIf.isOraclePPTOn_lowerWith_bind (oppt_queryIdealStatus (by realize_ppt)) <|
      idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
        (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)) <|
        idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
          (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  let s1 (z : (SimCtx × ℕ) × OTStatus) : StringOTSimWordState :=
    { z.1.1.2 with sub := (z.1.2, { z.1.1.2.subAt z.1.2 with delivered := true }) :: z.1.1.2.sub }
  refine (idealIf.isOraclePPTOn_lowerWith_optionCases encStringOTCipher
    (lim := fun z : (SimCtx × ℕ) × OTStatus => z.1.1.1.replyBound)
    (o := fun z : (SimCtx × ℕ) × OTStatus => (s1 z).effectiveRecvCipher) (by realize_ppt [s1]) ?_
    (idealIf.isOraclePPTOn_lowerWith_pure (f := fun z => ((.inr (.inr (.inr .ack)), s1 z) : SimOut))
      (by realize_ppt [s1]))).of_eq fun z => by cases (s1 z).effectiveRecvCipher <;> rfl
  exact idealIf.isOraclePPTOn_lowerWith_bind
    (fotFixedLenIdealNetPort.isOraclePPTOn_netCall (by realize_ppt) (by realize_ppt)) <|
    oppt_idealBackdoor_bind .deliver (by realize_ppt)
      (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))

/-! ### Query dispatcher and top-level `wordHandle` certificate -/

private def simQueryTag : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ → Fin 9
  | .inl _ => 0
  | .inr (.outer .readCipher) => 1
  | .inr (.outer .deliverCipher) => 2
  | .inr (.outer (.corruptCipher _)) => 3
  | .inr (.outer .abort) => 4
  | .inr (.sub _ (.inl _)) => 5
  | .inr (.sub _ (.inr .query)) => 6
  | .inr (.sub _ (.inr .deliver)) => 7
  | .inr (.sub _ (.inr .abort)) => 8

private def simQueryCipher : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ → StringOTCipher
  | .inr (.outer (.corruptCipher c)) => c
  | _ => ⟨[], [], [], []⟩

private def simQuerySid : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ → ℕ
  | .inr (.sub sid _) => sid
  | _ => 0

private def simQuerySubParty :
    RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ → Fin 2 × OTInput Bool
  | .inr (.sub _ (.inl p)) => p
  | _ => (0, .query)

@[local fun_prop] private theorem computable_simQueryTag :
    ComputableInPolyTime simQueryTag stringOTRoutedNetPort.query (encFinEnum (Fin 9)) := by
  have := finite_subNetQ
  let outOpt : Option Bool → Fin 9 | none => 1 | some false => 2 | some true => 4
  let subTag : RoutedNetQ 2 (OTInput Bool) OTBackdoor → Fin 9
    | .inl _ => 5 | .inr .query => 6 | .inr .deliver => 7 | .inr .abort => 8
  have h1 : ComputableInPolyTime outOpt (encSilentOption encBool) (encFinEnum (Fin 9)) :=
    .of_finite _
  have h2 : ComputableInPolyTime subTag fotBoolIdealNetPort.query (encFinEnum (Fin 9)) :=
    .of_finite _
  have hOut : ComputableInPolyTime
      (fun q : StringOTNetQ => Sum.elim (fun _ => (3 : Fin 9)) outOpt (stringOTNetQEquiv q))
      stringOTNetPort.query (encFinEnum (Fin 9)) :=
    (show ComputableInPolyTime (Sum.elim (fun _ : StringOTCipher => (3 : Fin 9)) outOpt)
      (encSum encStringOTCipher (encSilentOption encBool)) (encFinEnum (Fin 9)) by
      realize_ppt).comp (ComputableInPolyTime.of_eq fun _ => rfl)
  have hReal : ComputableInPolyTime
      (fun cq : StringOTCompNetQ =>
        Sum.elim (fun q => Sum.elim (fun _ => (3 : Fin 9)) outOpt (stringOTNetQEquiv q))
          (fun p => subTag p.2) (DynNetQ.split cq))
      stringOTRealNetPort.query (encFinEnum (Fin 9)) :=
    (show ComputableInPolyTime
      (Sum.elim (fun q : StringOTNetQ =>
          Sum.elim (fun _ => (3 : Fin 9)) outOpt (stringOTNetQEquiv q))
        (fun p : ℕ × RoutedNetQ 2 (OTInput Bool) OTBackdoor => subTag p.2))
      (encSum stringOTNetPort.query (encProd encNat fotBoolIdealNetPort.query)) (encFinEnum (Fin 9))
      by realize_ppt).comp (ComputableInPolyTime.of_eq fun _ => rfl)
  refine (show ComputableInPolyTime
    (Sum.elim (fun _ : Fin 2 × OTInput (List Bool) => (0 : Fin 9))
      (fun cq : StringOTCompNetQ =>
        Sum.elim (fun q => Sum.elim (fun _ => (3 : Fin 9)) outOpt (stringOTNetQEquiv q))
          (fun p => subTag p.2) (DynNetQ.split cq)))
    stringOTRoutedNetPort.query (encFinEnum (Fin 9)) by
    unfold stringOTRoutedNetPort WordPort.sum
    realize_ppt).of_enc_eq fun q => by
      rcases q with _ | (⟨⟩ | ⟨⟩ | _ | ⟨⟩) | ⟨_, _ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩ <;> rfl

@[local fun_prop] private theorem computable_simQueryCipher :
    ComputableInPolyTime simQueryCipher stringOTRoutedNetPort.query encStringOTCipher := by
  have hOut : ComputableInPolyTime
      (fun q : StringOTNetQ =>
        Sum.elim id (fun _ => (⟨[], [], [], []⟩ : StringOTCipher)) (stringOTNetQEquiv q))
      stringOTNetPort.query encStringOTCipher :=
    (show ComputableInPolyTime
      (Sum.elim (fun c : StringOTCipher => c) (fun _ : Option Bool => ⟨[], [], [], []⟩))
      (encSum encStringOTCipher (encSilentOption encBool)) encStringOTCipher by
      realize_ppt).comp (ComputableInPolyTime.of_eq fun _ => rfl)
  have hReal : ComputableInPolyTime
      (fun cq : StringOTCompNetQ =>
        Sum.elim (fun q => Sum.elim id (fun _ => ⟨[], [], [], []⟩) (stringOTNetQEquiv q))
          (fun _ => ⟨[], [], [], []⟩) (DynNetQ.split cq))
      stringOTRealNetPort.query encStringOTCipher :=
    (show ComputableInPolyTime
      (Sum.elim (fun q : StringOTNetQ =>
          Sum.elim id (fun _ => (⟨[], [], [], []⟩ : StringOTCipher)) (stringOTNetQEquiv q))
        (fun _ : ℕ × RoutedNetQ 2 (OTInput Bool) OTBackdoor => ⟨[], [], [], []⟩))
      (encSum stringOTNetPort.query (encProd encNat fotBoolIdealNetPort.query)) encStringOTCipher
      by realize_ppt).comp (ComputableInPolyTime.of_eq fun _ => rfl)
  refine (show ComputableInPolyTime
    (Sum.elim (fun _ : Fin 2 × OTInput (List Bool) => (⟨[], [], [], []⟩ : StringOTCipher))
      (fun cq : StringOTCompNetQ =>
        Sum.elim (fun q => Sum.elim id (fun _ => ⟨[], [], [], []⟩) (stringOTNetQEquiv q))
          (fun _ => ⟨[], [], [], []⟩) (DynNetQ.split cq)))
    stringOTRoutedNetPort.query encStringOTCipher by
    unfold stringOTRoutedNetPort WordPort.sum
    realize_ppt).of_enc_eq fun q => by
      rcases q with _ | (⟨⟩ | ⟨⟩ | _ | ⟨⟩) | ⟨_, _⟩ <;> rfl

@[local fun_prop] private theorem computable_simQuerySid :
    ComputableInPolyTime simQuerySid stringOTRoutedNetPort.query encNat := by
  have hReal : ComputableInPolyTime
      (fun cq : StringOTCompNetQ => Sum.elim (fun _ => 0) Prod.fst (DynNetQ.split cq))
      stringOTRealNetPort.query encNat :=
    (show ComputableInPolyTime
      (Sum.elim (fun _ : StringOTNetQ => (0 : ℕ))
        (fun p : ℕ × RoutedNetQ 2 (OTInput Bool) OTBackdoor => p.1))
      (encSum stringOTNetPort.query (encProd encNat fotBoolIdealNetPort.query)) encNat
      by realize_ppt).comp (ComputableInPolyTime.of_eq fun _ => rfl)
  refine (show ComputableInPolyTime
    (Sum.elim (fun _ : Fin 2 × OTInput (List Bool) => (0 : ℕ))
      (fun cq : StringOTCompNetQ => Sum.elim (fun _ => 0) Prod.fst (DynNetQ.split cq)))
    stringOTRoutedNetPort.query encNat by
    unfold stringOTRoutedNetPort WordPort.sum
    realize_ppt).of_enc_eq fun q => by
      rcases q with _ | (_ | ⟨_, _⟩) <;> rfl

@[local fun_prop] private theorem computable_simQuerySubParty :
    ComputableInPolyTime simQuerySubParty stringOTRoutedNetPort.query fotBoolPartyPort.query := by
  have := finite_subNetQ
  let subEx : RoutedNetQ 2 (OTInput Bool) OTBackdoor → Fin 2 × OTInput Bool
    | .inl p => p | .inr _ => (0, .query)
  have hs : ComputableInPolyTime subEx fotBoolIdealNetPort.query fotBoolPartyPort.query :=
    .of_finite _
  have hReal : ComputableInPolyTime
      (fun cq : StringOTCompNetQ =>
        Sum.elim (fun _ => ((0 : Fin 2), OTInput.query)) (fun p => subEx p.2) (DynNetQ.split cq))
      stringOTRealNetPort.query fotBoolPartyPort.query :=
    (show ComputableInPolyTime
      (Sum.elim (fun _ : StringOTNetQ => ((0 : Fin 2), OTInput.query))
        (fun p : ℕ × RoutedNetQ 2 (OTInput Bool) OTBackdoor => subEx p.2))
      (encSum stringOTNetPort.query (encProd encNat fotBoolIdealNetPort.query))
      fotBoolPartyPort.query by realize_ppt).comp (ComputableInPolyTime.of_eq fun _ => rfl)
  refine (show ComputableInPolyTime
    (Sum.elim (fun _ : Fin 2 × OTInput (List Bool) => ((0 : Fin 2), OTInput.query))
      (fun cq : StringOTCompNetQ =>
        Sum.elim (fun _ => ((0 : Fin 2), OTInput.query)) (fun p => subEx p.2) (DynNetQ.split cq)))
    stringOTRoutedNetPort.query fotBoolPartyPort.query by
    unfold stringOTRoutedNetPort WordPort.sum
    realize_ppt).of_enc_eq fun q => by
      rcases q with _ | (_ | ⟨_, _ | _⟩) <;> rfl

private theorem oppt_branch_corruptCipher {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimIn encSimOut fun x =>
      let p := x.1.1; let s := x.1.2; let c := simQueryCipher x.2
      let l := len p.secParam; let M := stringOTHashInput len p.secParam
      let N := stringOTCount len p.secParam
      low p.replyBound (if (0 : Fin 2) ∈ p.corrupted && (1 : Fin 2) ∉ p.corrupted &&
          !s.outerAborted && s.effectiveRecvCipher.isNone then
        let s1 := { s with recvCipher := some c, recvFromSent := false }
        if s1.allDelivered N && !s1.idealDelivered && !s1.idealAborted then do
          let _ ← ProbOracleComp.query (spec := IdealNetSpec)
            (.inl (0, .send (s1.extractMsgs N l M c)))
          let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
          return (.inr (.inl .ack), { s1 with idealDelivered := true })
        else pure (.inr (.inl .ack), s1)
      else pure (.inr (.inl .ack), s)) := by
  refine idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine idealIf.isOraclePPTOn_lowerWith_bind
    (fotFixedLenIdealNetPort.isOraclePPTOn_netCall (by realize_ppt) (by realize_ppt)) ?_
  exact idealIf.isOraclePPTOn_lowerWith_bind
    (fotFixedLenIdealNetPort.isOraclePPTOn_netCall
      (ComputableInPolyTime.const (encOut := fotFixedLenIdealNetPort.query) (.inr .deliver))
      (by realize_ppt))
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_branch_outerAbort {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimIn encSimOut fun x =>
      let p := x.1.1; let s := x.1.2; let N := stringOTCount len p.secParam
      low p.replyBound (if (1 : Fin 2) ∈ p.corrupted || s.outerAborted then
          pure (.inr (.inl .ack), s)
        else if s.allDelivered N && s.effectiveRecvCipher.isSome then pure (.inr (.inl .ack), s)
        else
          let s1 := { s with outerAborted := true }
          if !s1.idealDelivered && !s1.idealAborted then do
            let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort)
            return (.inr (.inl .ack), { s1 with idealAborted := true })
          else pure (.inr (.inl .ack), s1)) :=
  idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)) <|
    idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
      (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)) <|
      oppt_idealAbort_cond (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem oppt_branch_subAbort {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimIn encSimOut fun x =>
      let p := x.1.1; let s := x.1.2; let sid := simQuerySid x.2
      let N := stringOTCount len p.secParam; let prev := s.subAt sid
      low p.replyBound (if prev.delivered then pure (.inr (.inr (.inr .ack)), s)
        else
          let s1 := { s with sub := (sid, { prev with aborted := true }) :: s.sub }
          if sid < N && (1 : Fin 2) ∉ p.corrupted && !s1.idealDelivered && !s1.idealAborted then do
            let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort)
            return (.inr (.inr (.inr .ack)), { s1 with idealAborted := true })
          else pure (.inr (.inr (.inr .ack)), s1)) := by
  have _ : ComputableInPolyTime
      (fun x : SimIn => decide (simQuerySid x.2 < stringOTCount len x.1.1.secParam))
      encSimIn encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt)
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  exact idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)) <|
    oppt_idealAbort_cond (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem oppt_branch_subParty :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encSimCtx encNat) fotBoolPartyPort.query) encSimOut fun z =>
        low z.1.1.1.replyBound
          (if z.2.1 ∈ z.1.1.1.corrupted then
            let res := fotBoolInput z.2.1 z.2.2 (z.1.1.2.subAt z.1.2)
            pure (.inr (.inr (.inl res.1)), { z.1.1.2 with sub := (z.1.2, res.2) :: z.1.1.2.sub })
          else pure (.inr (.inr (.inl none)), z.1.1.2)) :=
  idealIf.isOraclePPTOn_lowerWith_ite (by realize_ppt)
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))
    (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))

private def simHandleBranch (len : ℕ → ℕ) (t : Fin 9) (x : SimIn) :
    FunctionOracleComp Unit SimOut :=
  match t.val with
  | 0 => low x.1.1.replyBound (pure (.inl none, x.1.2))
  | 1 => low x.1.1.replyBound (simReadCipherWord len x.1.1.secParam x.1.1.corrupted x.1.2)
  | 2 => low x.1.1.replyBound (simDeliverCipherWord len x.1.1.secParam x.1.1.corrupted x.1.2)
  | 3 => low x.1.1.replyBound
      (simHandleWord len x.1.1.secParam x.1.1.corrupted
        (.inr (.outer (.corruptCipher (simQueryCipher x.2)))) x.1.2)
  | 4 => low x.1.1.replyBound
      (simHandleWord len x.1.1.secParam x.1.1.corrupted (.inr (.outer .abort)) x.1.2)
  | 5 => low x.1.1.replyBound
      (simHandleWord len x.1.1.secParam x.1.1.corrupted
        (.inr (.sub (simQuerySid x.2) (.inl (simQuerySubParty x.2)))) x.1.2)
  | 6 => low x.1.1.replyBound
      (simHandleWord len x.1.1.secParam x.1.1.corrupted
        (.inr (.sub (simQuerySid x.2) (.inr .query))) x.1.2)
  | 7 => low x.1.1.replyBound
      (simDeliverSubWord len x.1.1.secParam x.1.1.corrupted (simQuerySid x.2) x.1.2)
  | _ => low x.1.1.replyBound
      (simHandleWord len x.1.1.secParam x.1.1.corrupted
        (.inr (.sub (simQuerySid x.2) (.inr .abort))) x.1.2)

private theorem oppt_simHandleWord {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimIn encSimOut fun x =>
      low x.1.1.replyBound
        (simHandleWord len x.1.1.secParam x.1.1.corrupted x.2 x.1.2) := by
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin 9))
    (tag := fun x : SimIn => simQueryTag x.2) (branch := simHandleBranch len) (by realize_ppt)
    fun t => ?_).of_eq fun ⟨⟨p, s⟩, q⟩ => by
      rcases q with _ | (⟨⟩ | ⟨⟩ | _ | ⟨⟩) | ⟨_, ⟨_, _⟩ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩ <;> rfl
  fin_cases t <;> dsimp only [simHandleBranch]
  · exact idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)
  · exact (oppt_simReadCipherWord hlen).preprocess (by realize_ppt)
  · exact (oppt_simDeliverCipherWord hlen).preprocess (by realize_ppt)
  · exact oppt_branch_corruptCipher hlen
  · exact oppt_branch_outerAbort hlen
  · exact oppt_branch_subParty.preprocess
      (prepare := fun x : SimIn => ((x.1, simQuerySid x.2), simQuerySubParty x.2)) (by realize_ppt)
  · have _ : ComputableInPolyTime
        (fun x : SimIn => decide (simQuerySid x.2 < stringOTCount len x.1.1.secParam))
        encSimIn encBool :=
      ComputableInPolyTime.binary_lt' (by realize_ppt)
        (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
    exact idealIf.isOraclePPTOn_lowerWith_cond (by realize_ppt)
      (idealIf.isOraclePPTOn_lowerWith_bind (oppt_queryIdealStatus (by realize_ppt))
        (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
      (idealIf.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  · exact (oppt_simDeliverSubWord hlen).preprocess
      (prepare := fun x : SimIn => (x.1, simQuerySid x.2)) (by realize_ppt)
  · exact oppt_branch_subAbort hlen

/-- The lowered `wordHandle` of `stringOTSimWord len` over `fotFixedLenIdealNetPort` and
`stringOTRoutedNetPort` is uniform strict oracle PPT whenever `len` is computable in polynomial
time from unary `κ` to unary `len κ`. -/
theorem isOraclePPTOn_stringOTSimWord_wordHandle {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) (encProd encBits encBits)
      fun x => wordHandle (stringOTSimWord len) (WordInterface.net fotFixedLenIdealNetPort)
        (WordInterface.net stringOTRoutedNetPort)
        (fun _ _ => WordCodec.ofDecoder stringOTSimWordStateDecoder) x.1 x.2.1 x.2.2 := by
  have hqd := stringOTRoutedNetPort.queryDecoder.computableInPolyTime
  have hsd := stringOTSimWordStateDecoder.computableInPolyTime
  have hprep : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        ((x.1, stringOTSimWordStateDecoder.decode x.2.2),
          stringOTRoutedNetPort.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encSimIn := by
    unfold encHandlerCall encSimIn encSimCtx
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun r : SimOut => (stringOTRoutedNetPort.reply r.1, encStringOTSimWordState r.2))
      encSimOut (encProd encBits encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (((oppt_simHandleWord hlen).preprocess hprep).map hpost).congr fun _ _ _ _ => rfl

end Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

end
