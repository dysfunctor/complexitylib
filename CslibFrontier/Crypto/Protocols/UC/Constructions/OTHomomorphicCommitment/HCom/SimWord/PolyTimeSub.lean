/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.PolyTimeHelpers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Pure Polytime and Sub-Loop Certificates for `hComSim0Word`

Certifies the pure `SimOTTables` transitions, sampling loops (`setupTagsLoopWord`,
`openTagLoopWord`), vector/mask helpers (`linVecWord`, `strictMajorityWord`, `setupSampleMask`),
and `subCorruptVerifier` oracle-free corrupt-verifier OT handler for `hComSim0Word cap`
(`HCom.SimWord.Core`, #1212). Routed network ports live in `HCom.SimWord.Ports`, shared `HCom`
GF(2) and setup/opening checkers live in `HCom.PolyTimeHelpers`, and the outer-network handlers and
`HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle` live in `HCom.SimWord.PolyTime`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComWordInternal.encNatBoolList`: framed encoding for
  `List (ℕ × Bool)`.
* `Cslib.Crypto.Protocols.UC.HComWordInternal.pollStep`: one fold step summarizing sub-session
  abort/delivery status.

## Main results

* `Cslib.Crypto.Protocols.UC.HComWordInternal.computable_simOTTables_stepRouted`: polytime
  transition certificate for `SimOTTables.stepRouted`.
* `Cslib.Crypto.Protocols.UC.HComWordInternal.isPPTOn_setupTagsLoopWord` and
  `Cslib.Crypto.Protocols.UC.HComWordInternal.isPPTOn_openTagLoopWord`: closed probabilistic-loop
  PPT certificates for `setupTagsLoopWord` and `openTagLoopWord`.
* `Cslib.Crypto.Protocols.UC.HComWordInternal.isPPTOn_subCorruptVerifier`: strict-PPT
  certificate for `HComSimWordState.subCorruptVerifier`.

## Scope and guarantees

All certificates operate inside this library's two-party, static-corruption, pull-based
word-port UC model (`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, #1212); no equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComWordInternal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString HCom

/-- Word encoding for association tables mapping indices to booleans (`sentD`, `recvD`). -/
abbrev encNatBoolList : List (ℕ × Bool) ↪ List Bool :=
  encList (encProd encNat encBool)

/-- Word encoding for sub-session verification contexts `(((c, κ), s), sid)`. -/
private abbrev encSubStepCtx : (((ℕ × ℕ) × HComSimWordState) × ℕ) ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) encHComSimWordState) encNat

@[local fun_prop]
private theorem computable_simOTTables_recvOut :
    ComputableInPolyTime (fun p : ℕ × SimOTTables => (p.2.toSub 0 p.1).ot.receiverOutput)
      (encProd encNat encSimOTTables) fotFixedLenPartyPort.reply := by
  have hraw : ComputableInPolyTime (fun p : ℕ × SimOTTables =>
      if p.2.abort.contains p.1 then some (none : Option (List Bool))
      else if p.2.deliv.contains p.1 then
        match p.2.msgs.lookup p.1, p.2.choice.lookup p.1 with
        | some m, some b => some (some (if b then m.2 else m.1))
        | _, _ => none
      else none)
      (encProd encNat encSimOTTables) (encSilentOption (encSilentOption encBits)) := by
    realize_ppt
  refine hraw.of_enc_eq fun ⟨sid, t⟩ => ?_
  dsimp only [SimOTTables.toSub, OTState.receiverOutput, OTMessages.select]
  cases t.abort.contains sid <;> cases t.deliv.contains sid <;>
    cases t.msgs.lookup sid <;> cases t.choice.lookup sid <;> rfl

private theorem computable_simOTTables_stepInput_branch (t : Fin 3) :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × Fin 2) × OTInput (List Bool)) × SimOTTables =>
        match t with
        | 0 =>
          let msgs := otBitsInputMsgs p.1.2
          if p.1.1.2 = 0 && (p.2.msgs.lookup p.1.1.1.2).isNone then
            (none, { p.2 with msgs :=
              (p.1.1.1.2, listRow p.1.1.1.1 0 msgs.m₀, listRow p.1.1.1.1 0 msgs.m₁) :: p.2.msgs })
          else (none, p.2)
        | 1 =>
          if p.1.1.2 ≠ 0 && (p.2.choice.lookup p.1.1.1.2).isNone then
            (none, { p.2 with choice := (p.1.1.1.2, otBitsInputChoice p.1.2) :: p.2.choice })
          else (none, p.2)
        | 2 =>
          if p.1.1.2 ≠ 0 then ((p.2.toSub 0 p.1.1.1.2).ot.receiverOutput, p.2) else (none, p.2))
      (encProd (encProd (encProd (encProd encUnary encNat) (encFinEnum (Fin 2))) fotBitsIn.query)
        encSimOTTables)
      (encProd fotFixedLenPartyPort.reply encSimOTTables) := by
  have hnone : ComputableInPolyTime
      (fun _ : (((ℕ × ℕ) × Fin 2) × OTInput (List Bool)) × SimOTTables =>
        (none : Option (OTOutput (List Bool))))
      (encProd (encProd (encProd (encProd encUnary encNat) (encFinEnum (Fin 2))) fotBitsIn.query)
        encSimOTTables)
      fotFixedLenPartyPort.reply :=
    ComputableInPolyTime.const _
  fin_cases t <;> dsimp only <;> realize_ppt

@[local fun_prop]
private theorem computable_simOTTables_stepInput :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × Fin 2) × OTInput (List Bool)) × SimOTTables =>
        p.2.stepInput p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)
      (encProd (encProd (encProd (encProd encUnary encNat) (encFinEnum (Fin 2))) fotBitsIn.query)
        encSimOTTables)
      (encProd fotFixedLenPartyPort.reply encSimOTTables) := by
  refine (ComputableInPolyTime.finite_cases (tagEncoding := encFinEnum (Fin 3))
    (tag := fun p => otBitsInputTag p.1.2) (by realize_ppt)
    computable_simOTTables_stepInput_branch).of_enc_eq fun ⟨⟨⟨⟨L, sid⟩, i⟩, x⟩, tbl⟩ => ?_
  refine congrArg (encProd fotFixedLenPartyPort.reply encSimOTTables) ?_
  fin_cases i <;> cases x <;>
    dsimp only [SimOTTables.stepInput, SimOTTables.toSub, OTState.receiverOutput, otBitsInputTag,
      otBitsInputMsgs, otBitsInputChoice, otInputEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
      Sum.elim_inr, Option.isSome_some, Option.isSome_none, Option.getD_some]
  · by_cases h : (tbl.msgs.lookup sid).isNone = true <;> simp [h]
  · rfl
  · rfl
  · rfl
  · by_cases h : (tbl.choice.lookup sid).isNone = true <;> simp [h]
  · rfl

@[local fun_prop]
private theorem computable_simOTTables_stepBackdoor :
    ComputableInPolyTime
      (fun p : (ℕ × OTBackdoor) × SimOTTables => p.2.stepBackdoor 0 p.1.1 p.1.2)
      (encProd (encProd encNat fotBoolBackPort.query) encSimOTTables)
      (encProd fotBoolBackPort.reply encSimOTTables) := by
  have : Finite OTBackdoor := Finite.of_equiv _ otBackdoorEquiv.symm
  have := finite_otStatus
  have hstat : ComputableInPolyTime OTBackdoorReply.status encOTStatus fotBoolBackPort.reply :=
    ComputableInPolyTime.of_finite _
  let branch : OTBackdoor → (ℕ × OTBackdoor) × SimOTTables → OTBackdoorReply × SimOTTables
    | .query => fun p =>
      (.status ⟨(p.2.msgs.lookup p.1.1).isSome, (p.2.choice.lookup p.1.1).isSome,
        p.2.deliv.contains p.1.1, p.2.abort.contains p.1.1⟩, p.2)
    | .deliver => fun p =>
      if (p.2.msgs.lookup p.1.1).isSome && (p.2.choice.lookup p.1.1).isSome &&
          !p.2.abort.contains p.1.1 then
        (.ack, { p.2 with deliv := p.1.1 :: p.2.deliv })
      else (.ack, p.2)
    | .abort => fun p =>
      if !p.2.deliv.contains p.1.1 then (.ack, { p.2 with abort := p.1.1 :: p.2.abort })
      else (.ack, p.2)
  refine (ComputableInPolyTime.finite_cases (tagEncoding := fotBoolBackPort.query)
    (tag := fun p => p.1.2) (branch := branch) (by realize_ppt) fun q => ?_).of_enc_eq
      fun ⟨⟨sid, q⟩, t⟩ => congrArg _ ?_
  · cases q <;> dsimp only [branch] <;> realize_ppt
  · cases q <;>
      simp only [branch, SimOTTables.stepBackdoor, SimOTTables.toSub, OTState.status,
        Option.isSome_map]

private theorem computable_stepInputRouted {γ σ : Type} {eg : γ ↪ List Bool}
    {es : σ ↪ List Bool} {P : γ → Fin 2 → Prop} [∀ a i, Decidable (P a i)]
    {L sid : γ → ℕ} {st : γ → σ} {tbl : σ → SimOTTables} {upd : σ → SimOTTables → σ}
    (hcond : ComputableInPolyTime
      (fun z : γ × (Fin 2 × OTInput (List Bool)) => decide (P z.1 z.2.1))
      (encProd eg fotFixedLenPartyPort.query) encBool)
    (hL : ComputableInPolyTime L eg encUnary) (hsid : ComputableInPolyTime sid eg encNat)
    (hst : ComputableInPolyTime st eg es)
    (htbl : ComputableInPolyTime tbl es encSimOTTables)
    (hupd : ComputableInPolyTime (fun p : σ × SimOTTables => upd p.1 p.2)
      (encProd es encSimOTTables) es) :
    ComputableInPolyTime (fun z : γ × (Fin 2 × OTInput (List Bool)) =>
      if P z.1 z.2.1 then
        let p := (tbl (st z.1)).stepInput (L z.1) (sid z.1) z.2.1 z.2.2
        ((.inl p.1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), upd (st z.1) p.2)
      else (.inl none, st z.1))
      (encProd eg fotFixedLenPartyPort.query) (encProd fotFixedLenIdealNetPort.reply es) := by
  have hnone : ComputableInPolyTime
      (fun _ : γ × (Fin 2 × OTInput (List Bool)) => (none : Option (OTOutput (List Bool))))
      (encProd eg fotFixedLenPartyPort.query) fotFixedLenPartyPort.reply :=
    ComputableInPolyTime.const _
  have hstep : ComputableInPolyTime
      (fun z : γ × (Fin 2 × OTInput (List Bool)) =>
        (tbl (st z.1)).stepInput (L z.1) (sid z.1) z.2.1 z.2.2)
      (encProd eg fotFixedLenPartyPort.query)
      (encProd fotFixedLenPartyPort.reply encSimOTTables) := by
    have ha : ComputableInPolyTime
        (fun z : γ × (Fin 2 × OTInput (List Bool)) =>
          ((((L z.1, sid z.1), z.2.1), z.2.2), tbl (st z.1)))
        (encProd eg fotFixedLenPartyPort.query)
        (encProd (encProd (encProd (encProd encUnary encNat) (encFinEnum (Fin 2))) fotBitsIn.query)
          encSimOTTables) := by
      realize_ppt
    exact computable_simOTTables_stepInput.comp ha
  have hpair : ComputableInPolyTime
      (fun z : γ × (Fin 2 × OTInput (List Bool)) =>
        if P z.1 z.2.1 then
          let p := (tbl (st z.1)).stepInput (L z.1) (sid z.1) z.2.1 z.2.2
          (p.1, upd (st z.1) p.2)
        else (none, st z.1))
      (encProd eg fotFixedLenPartyPort.query) (encProd fotFixedLenPartyPort.reply es) := by
    have hst' : ComputableInPolyTime
        (fun q : (γ × (Fin 2 × OTInput (List Bool))) ×
            (Option (OTOutput (List Bool)) × SimOTTables) =>
          (q.2.1, upd (st q.1.1) q.2.2))
        (encProd (encProd eg fotFixedLenPartyPort.query)
          (encProd fotFixedLenPartyPort.reply encSimOTTables))
        (encProd fotFixedLenPartyPort.reply es) := by
      realize_ppt
    exact ComputableInPolyTime.ite_decide hcond (hst'.comp (ComputableInPolyTime.id'.prod hstep))
      (hnone.prod (hst.comp (.fst _ _)))
  have hpost : ComputableInPolyTime
      (fun p : Option (OTOutput (List Bool)) × σ =>
        ((.inl p.1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), p.2))
      (encProd fotFixedLenPartyPort.reply es) (encProd fotFixedLenIdealNetPort.reply es) :=
    ((ComputableInPolyTime.sumInl fotFixedLenPartyPort.reply fotBoolBackPort.reply).comp
      (.fst _ _)).prod (.snd _ _)
  exact (hpost.comp hpair).of_enc_eq fun z => by
    dsimp only [Function.comp_apply]
    split_ifs <;> rfl

private theorem computable_simOTTables_stepRouted_inl :
    ComputableInPolyTime
      (fun z : (((Finset (Fin 2) × ℕ) × ℕ) × SimOTTables) × (Fin 2 × OTInput (List Bool)) =>
        if z.2.1 ∈ z.1.1.1.1 then
          let p := z.1.2.stepInput z.1.1.1.2 z.1.1.2 z.2.1 z.2.2
          ((.inl p.1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), p.2)
        else (.inl none, z.1.2))
      (encProd (encProd (encProd (encProd (encFinite (Finset (Fin 2))) encUnary) encNat)
        encSimOTTables) fotFixedLenPartyPort.query)
      (encProd fotFixedLenIdealNetPort.reply encSimOTTables) := by
  have hmem : ComputableInPolyTime
      (fun z : (((Finset (Fin 2) × ℕ) × ℕ) × SimOTTables) × (Fin 2 × OTInput (List Bool)) =>
        decide (z.2.1 ∈ z.1.1.1.1))
      (encProd (encProd (encProd (encProd (encFinite (Finset (Fin 2))) encUnary) encNat)
        encSimOTTables) fotFixedLenPartyPort.query) encBool :=
    (ComputableInPolyTime.of_finite (fun x : Finset (Fin 2) × Fin 2 => decide (x.2 ∈ x.1))).comp
      ((by realize_ppt : ComputableInPolyTime
        (fun z : (((Finset (Fin 2) × ℕ) × ℕ) × SimOTTables) × (Fin 2 × OTInput (List Bool)) =>
          z.1.1.1.1) _ (encFinite (Finset (Fin 2)))).prod
        (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.snd _ _)))
  exact computable_stepInputRouted (eg := encProd (encProd (encProd (encFinite (Finset (Fin 2)))
      encUnary) encNat) encSimOTTables) (es := encSimOTTables)
    (P := fun a i => i ∈ a.1.1.1) (L := fun a => a.1.1.2) (sid := fun a => a.1.2)
    (st := fun a => a.2) (tbl := id) (upd := fun _ t => t)
    hmem (by realize_ppt) (by realize_ppt) (by realize_ppt) .id' (by realize_ppt)

@[fun_prop]
theorem computable_simOTTables_stepRouted :
    ComputableInPolyTime
      (fun p : (((Finset (Fin 2) × ℕ) × ℕ) × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) ×
          SimOTTables =>
        p.2.stepRouted p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)
      (encProd (encProd (encProd (encProd (encFinite (Finset (Fin 2))) encUnary) encNat)
        fotFixedLenIdealNetPort.query) encSimOTTables)
      (encProd fotFixedLenIdealNetPort.reply encSimOTTables) := by
  have hInr : ComputableInPolyTime
      (fun z : (((Finset (Fin 2) × ℕ) × ℕ) × SimOTTables) × OTBackdoor =>
        let p := z.1.2.stepBackdoor z.1.1.1.2 z.1.1.2 z.2
        ((.inr p.1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), p.2))
      (encProd (encProd (encProd (encProd (encFinite (Finset (Fin 2))) encUnary) encNat)
        encSimOTTables) fotBoolBackPort.query)
      (encProd fotFixedLenIdealNetPort.reply encSimOTTables) := by
    have h0 : ComputableInPolyTime
        (fun z : (((Finset (Fin 2) × ℕ) × ℕ) × SimOTTables) × OTBackdoor =>
          z.1.2.stepBackdoor 0 z.1.1.2 z.2)
        (encProd (encProd (encProd (encProd (encFinite (Finset (Fin 2))) encUnary) encNat)
          encSimOTTables) fotBoolBackPort.query)
        (encProd fotBoolBackPort.reply encSimOTTables) := by
      realize_ppt
    exact (((ComputableInPolyTime.sumInr fotFixedLenPartyPort.reply fotBoolBackPort.reply).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)).comp h0
      |>.of_enc_eq fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, bq⟩ => by
        dsimp only [Function.comp_apply]
        cases bq <;> simp only [SimOTTables.stepBackdoor, SimOTTables.toSub, OTState.status,
          Option.isSome_map] <;> rfl
  have hre : ComputableInPolyTime
      (fun p : (((Finset (Fin 2) × ℕ) × ℕ) × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) ×
          SimOTTables => ((((p.1.1.1.1, p.1.1.1.2), p.1.1.2), p.2), p.1.2))
      (encProd (encProd (encProd (encProd (encFinite (Finset (Fin 2))) encUnary) encNat)
        fotFixedLenIdealNetPort.query) encSimOTTables)
      (encProd (encProd (encProd (encProd (encFinite (Finset (Fin 2))) encUnary) encNat)
        encSimOTTables) (encSum fotFixedLenPartyPort.query fotBoolBackPort.query)) := by
    unfold fotFixedLenIdealNetPort WordPort.sum
    realize_ppt
  have hsum := ComputableInPolyTime.sumElimSnd
    (left := fun (z : ((Finset (Fin 2) × ℕ) × ℕ) × SimOTTables)
        (b : Fin 2 × OTInput (List Bool)) =>
      if b.1 ∈ z.1.1.1 then
        let p := z.2.stepInput z.1.1.2 z.1.2 b.1 b.2
        ((.inl p.1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), p.2)
      else (.inl none, z.2))
    (right := fun (z : ((Finset (Fin 2) × ℕ) × ℕ) × SimOTTables) (bq : OTBackdoor) =>
      let p := z.2.stepBackdoor z.1.1.2 z.1.2 bq
      ((.inr p.1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), p.2))
    computable_simOTTables_stepRouted_inl hInr
  exact (hsum.comp hre).of_enc_eq fun p => by
    rcases p with ⟨⟨⟨⟨C, L⟩, sid⟩, (_ | _)⟩, t⟩ <;> rfl

@[fun_prop]
theorem computable_simOTTables_fillMsgs :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × SimOTTables => p.2.fillMsgs p.1.1 p.1.2)
      (encProd (encProd encUnary encBits) encSimOTTables) encSimOTTables := by
  realize_ppt [SimOTTables.fillMsgs]

@[fun_prop]
theorem computable_simOTTables_fillChoice :
    ComputableInPolyTime (fun p : ℕ × SimOTTables => p.2.fillChoice p.1)
      (encProd encUnary encSimOTTables) encSimOTTables := by
  realize_ppt [SimOTTables.fillChoice]

@[local fun_prop]
private theorem computable_simOTTables_fullDiff :
    ComputableInPolyTime (fun p : (ℕ × SimOTTables) × ℕ => p.1.2.fullDiff p.1.1 p.2)
      (encProd (encProd encUnary encSimOTTables) encNat) encBits := by
  realize_ppt [SimOTTables.fullDiff]

@[fun_prop]
theorem computable_simOTTables_mainDiff :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × SimOTTables) × ℕ =>
        p.1.2.mainDiff p.1.1.1 p.1.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encSimOTTables) encNat) encBits := by
  realize_ppt [SimOTTables.mainDiff]

@[local fun_prop]
private theorem computable_simOTTables_select :
    ComputableInPolyTime (fun p : (SimOTTables × ℕ) × Bool => p.1.1.select p.1.2 p.2)
      (encProd (encProd encSimOTTables encNat) encBool) encBits := by
  realize_ppt [SimOTTables.select]

@[fun_prop]
theorem computable_simOTTables_selectAll :
    ComputableInPolyTime (fun p : (ℕ × SimOTTables) × List Bool => p.1.2.selectAll p.1.1 p.2)
      (encProd (encProd encUnary encSimOTTables) encBits) (encList encBits) := by
  realize_ppt [SimOTTables.selectAll]

private def pollTag : StringOTPollResult → Option Bool
  | .aborted => some false
  | .ready _ => some true
  | .pending => none

/-- One fold step combining sub-session `k`'s abort/delivery status into the accumulator
(`some false` = aborted, `none` = pending, `some true` = all checked sessions ready). -/
@[expose] def pollStep (t : SimOTTables) (acc : Option Bool) (k : ℕ) : Option Bool :=
  match acc with
  | some false => some false
  | none => if t.abort.contains k then some false else none
  | some true =>
    if t.abort.contains k then some false
    else if t.deliv.contains k && (t.msgs.lookup k).isSome && (t.choice.lookup k).isSome then
      some true
    else none

private theorem foldl_pollStep_eq_pollTag (t : SimOTTables) (L : ℕ) :
    ∀ k, (List.range k).foldl (pollStep t) (some true) =
      pollTag (pollFixedLenSubState (t.toSub L) k)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_pollStep_eq_pollTag t L k]
    dsimp only [pollFixedLenSubState, pollStep, SimOTTables.toSub, OTState.receiverOutput]
    cases pollFixedLenSubState (t.toSub L) k <;>
      cases t.abort.contains k <;> cases t.deliv.contains k <;>
      cases t.msgs.lookup k <;> cases t.choice.lookup k <;> rfl

theorem match_pollFixedLenSubState_eq {A : Type} (t : SimOTTables) (L k : ℕ)
    (fAborted fPending fReady : A) :
    (match pollFixedLenSubState (t.toSub L) k with
      | .aborted => fAborted
      | .pending => fPending
      | .ready _ => fReady) =
      match (List.range k).foldl (pollStep t) (some true) with
      | some false => fAborted
      | none => fPending
      | some true => fReady := by
  rw [foldl_pollStep_eq_pollTag t L k]
  cases pollFixedLenSubState (t.toSub L) k <;> rfl

@[fun_prop]
theorem computable_foldl_pollStep :
    ComputableInPolyTime
      (fun p : SimOTTables × ℕ => (List.range p.2).foldl (pollStep p.1) (some true))
      (encProd encSimOTTables encUnary) (encSilentOption encBool) := by
  have hstep : ComputableInPolyTime
      (fun q : (SimOTTables × Option Bool) × ℕ => pollStep q.1.1 q.1.2 q.2)
      (encProd (encProd encSimOTTables (encSilentOption encBool)) encUnary)
      (encSilentOption encBool) := by
    have hnone : ComputableInPolyTime
        (fun q : (SimOTTables × Option Bool) × ℕ =>
          if q.1.1.abort.contains q.2 then some false else none)
        (encProd (encProd encSimOTTables (encSilentOption encBool)) encUnary)
        (encSilentOption encBool) := by
      realize_ppt
    have hsome : ComputableInPolyTime
        (fun q : ((SimOTTables × Option Bool) × ℕ) × Bool =>
          if !q.2 then some false
          else if q.1.1.1.abort.contains q.1.2 then some false
          else if q.1.1.1.deliv.contains q.1.2 && (q.1.1.1.msgs.lookup q.1.2).isSome &&
              (q.1.1.1.choice.lookup q.1.2).isSome then some true
          else none)
        (encProd (encProd (encProd encSimOTTables (encSilentOption encBool)) encUnary) encBool)
        (encSilentOption encBool) := by
      realize_ppt
    exact (ComputableInPolyTime.optionElimWithInput
      (value := fun q : (SimOTTables × Option Bool) × ℕ => q.1.2)
      (fallback := fun q => if q.1.1.abort.contains q.2 then some false else none)
      (body := fun q b =>
        if !b then some false
        else if q.1.1.abort.contains q.2 then some false
        else if q.1.1.deliv.contains q.2 && (q.1.1.msgs.lookup q.2).isSome &&
            (q.1.1.choice.lookup q.2).isSome then some true
        else none)
      (by realize_ppt) hnone hsome).of_enc_eq fun ⟨⟨t, acc⟩, k⟩ => by
        rcases acc with _ | (_ | _) <;> rfl
  exact ComputableInPolyTime.foldlWith_inv (encA := encUnary) (par := Prod.fst)
    (list := fun p : SimOTTables × ℕ => List.range p.2) (init := fun _ => some true)
    (step := pollStep) (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.const (some true)) hstep
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (size := fun _ => 2) (PolyBounded.const 2) fun _ acc _ => by
      rcases acc with _ | (_ | _) <;> decide

/-! ### Pure vector, mask, and delivery helpers -/

@[local fun_prop]
private theorem computable_openEqsAt :
    ComputableInPolyTime (fun p : List (ℕ × OpenEqWord) × ℕ => openEqsAt p.1 p.2)
      (encProd (encList (encProd encNat encOpenEqWord)) encNat) (encList encOpenEqWord) := by
  realize_ppt [openEqsAt]

@[fun_prop]
theorem computable_linVecWord :
    ComputableInPolyTime (fun p : ℕ × List ℕ => linVecWord p.1 p.2)
      (encProd encUnary (encList encNat)) encBits := by
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ =>
        q.1.2.foldl (fun acc id => acc ^^ (id == q.2)) false)
      (encProd (encProd encUnary (encList encNat)) encUnary) encBool := by
    refine (ComputableInPolyTime.foldlWith_inv (encA := encNat) (encB := encBool)
      (par := fun q : (ℕ × List ℕ) × ℕ => q.2)
      (list := fun q : (ℕ × List ℕ) × ℕ => q.1.2) (init := fun _ => false)
      (step := fun i acc id => acc ^^ (id == i))
      (by realize_ppt) (by realize_ppt) (ComputableInPolyTime.const false)
      (by realize_ppt) (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (size := fun _ => 1) (PolyBounded.const 1) fun _ b _ => by cases b <;> rfl).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.mapToBitsWithInput
    (input := encProd encUnary (encList encNat))
    (list := fun p => List.range p.1) (by realize_ppt) hfold).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computable_strictMajorityWord :
    ComputableInPolyTime strictMajorityWord (encList encBits) (encSilentOption encBits) := by
  realize_ppt [strictMajorityWord]

@[local fun_prop]
private theorem computable_maskColumn_with {γ : Type} {eg : γ ↪ List Bool}
    {c κ : γ → ℕ} {es : γ → List (List Bool)} {ys main : γ → List Bool} {δ : γ → Bool}
    {base : γ → ℕ → Bool}
    (hc : ComputableInPolyTime c eg encUnary) (hκ : ComputableInPolyTime κ eg encUnary)
    (hes : ComputableInPolyTime es eg (encList encBits))
    (hys : ComputableInPolyTime ys eg encBits) (hmain : ComputableInPolyTime main eg encBits)
    (hδ : ComputableInPolyTime δ eg encBool)
    (hbase : ComputableInPolyTime (fun p : γ × ℕ => base p.1 p.2) (encProd eg encUnary) encBool) :
    ComputableInPolyTime
      (fun a => maskColumn (c a) (κ a) (es a) (ys a) (main a) (δ a) (base a)) eg encBits := by
  have hrow : ComputableInPolyTime
      (fun p : γ × ℕ => base p.1 p.2 ^^
        dotMain (c p.1) ((es p.1).getD p.2 []) (main p.1) ^^
        (δ p.1 && (ys p.1).getD p.2 false))
      (encProd eg encUnary) encBool := by
    realize_ppt
  exact (ComputableInPolyTime.mapToBitsWithInput (list := fun a => List.range (κ a))
    (by realize_ppt) hrow).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computable_setupSampleMask :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × HComSimWordState) × List (List Bool)) × List Bool =>
        p.1.1.2.setupSampleMask p.1.1.1.1 p.1.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) encHComSimWordState) (encList encBits))
        encBits)
      encBits := by
  realize_ppt [HComSimWordState.setupSampleMask]

@[local fun_prop]
private theorem computable_deliverEqs :
    ComputableInPolyTime
      (fun p : ((ℕ × HComSimWordState) × ℕ) × Bool =>
        p.1.1.2.deliverEqs p.1.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encHComSimWordState) encNat) encBool)
      encGF2AffineEqs := by
  realize_ppt [HComSimWordState.deliverEqs]

@[local fun_prop]
private theorem computable_recordDelivery :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × HComSimWordState) × ℕ) × Bool) × (List Bool × List Bool) =>
        p.1.1.1.2.recordDelivery p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd (encProd (encProd encUnary encUnary) encHComSimWordState) encNat)
        encBool) (encProd encBits encBits))
      encHComSimWordState := by
  realize_ppt [HComSimWordState.recordDelivery]

/-! ### Closed sampling loops and `subCorruptVerifier` -/

private structure SetupLoopIn where
  c : ℕ
  κ : ℕ
  es : List (List Bool)
  ys : List Bool
  delQ : List (ℕ × DelQWord)

private enc_structure encSetupLoopIn : SetupLoopIn where
  c : encUnary,
  κ : encUnary,
  es : (encList encBits),
  ys : encBits,
  delQ : (encList (encProd encNat encDelQWord))

private def setupIterStep (x : SetupLoopIn) (st : ℕ × List (ℕ × List Bool)) :
    ProbComp (ℕ × List (ℕ × List Bool)) :=
  match x.delQ.lookup st.1 with
  | some q =>
    pure (st.1 + 1,
      (st.1, maskColumn x.c x.κ x.es x.ys q.main q.choice fun t => q.mask.getD t false) :: st.2)
  | none =>
    (fun col => (st.1 + 1, (st.1, col) :: st.2)) <$> uniformBits x.κ

private theorem iterate_setupIterStep_eq (x : SetupLoopIn) :
    ∀ k, OracleComp.iterate k (setupIterStep x) (0, []) =
      Prod.mk k <$> setupTagsLoopWord x.c x.κ x.es x.ys x.delQ k
  | 0 => rfl
  | k + 1 => by
    rw [OracleComp.iterate_succ, iterate_setupIterStep_eq x k, bind_map_left]
    simp only [setupTagsLoopWord, map_bind]
    congr 1
    funext acc
    dsimp only [setupIterStep]
    cases x.delQ.lookup k <;> simp

private theorem length_uniformBits_mem_support {w : ℕ} {bs : List Bool}
    (h : bs ∈ (ProbComp.eval (uniformBits w)).support) : bs.length = w := by
  rw [eval_uniformBits] at h
  exact length_of_mem_support_uniformList h

private theorem isPPTOn_setupIterStep :
    IsPPTOn (encProd encSetupLoopIn (encProd encUnary (encList (encProd encUnary encBits))))
      (encProd encUnary (encList (encProd encUnary encBits)))
      (fun p => setupIterStep p.1 p.2) := by
  have hnone := (ComputableInPolyTime.uniformBits
    (by realize_ppt : ComputableInPolyTime
      (fun p : SetupLoopIn × (ℕ × List (ℕ × List Bool)) => p.1.κ)
      (encProd encSetupLoopIn (encProd encUnary (encList (encProd encUnary encBits))))
      encUnary)).map_with
    (f := fun p col => (p.2.1 + 1, (p.2.1, col) :: p.2.2)) (by realize_ppt)
  have hsome : IsPPTOn
      (encProd (encProd encSetupLoopIn (encProd encUnary (encList (encProd encUnary encBits))))
        encDelQWord)
      (encProd encUnary (encList (encProd encUnary encBits)))
      (fun z => pure (z.1.2.1 + 1,
        (z.1.2.1, maskColumn z.1.1.c z.1.1.κ z.1.1.es z.1.1.ys z.2.main z.2.choice
          fun t => z.2.mask.getD t false) :: z.1.2.2)) :=
    (by realize_ppt : ComputableInPolyTime _ _ _).isPPTOn
  exact (IsPPTOn.optionElim
    (opt := fun p : SetupLoopIn × (ℕ × List (ℕ × List Bool)) => p.1.delQ.lookup p.2.1)
    (onSome := fun p q => pure (p.2.1 + 1,
      (p.2.1, maskColumn p.1.c p.1.κ p.1.es p.1.ys q.main q.choice
        fun t => q.mask.getD t false) :: p.2.2))
    (by realize_ppt) hnone hsome).congr fun ⟨x, st⟩ => by
      dsimp only [setupIterStep]
      cases x.delQ.lookup st.1 <;> rfl

private theorem isPPTOn_setupTagsLoopWord_in :
    IsPPTOn encSetupLoopIn (encList (encProd encUnary encBits))
      (fun x => setupTagsLoopWord x.c x.κ x.es x.ys x.delQ (4 * x.κ)) := by
  let inv (x : SetupLoopIn) (i : ℕ) (st : ℕ × List (ℕ × List Bool)) : Prop :=
    st.1 = i ∧ st.2.length = i ∧ ∀ p ∈ st.2, p.1 < i ∧ p.2.length = x.κ
  let size (x : SetupLoopIn) : ℕ :=
    2 * (4 * x.κ) + 1 + 4 * x.κ * (2 * (2 * (4 * x.κ) + 1 + x.κ) + 1)
  have hsize : PolyBounded (fun x => (encSetupLoopIn x).length) size := by
    have hκ : PolyBounded (fun x => (encSetupLoopIn x).length) (fun x => x.κ) :=
      PolyBounded.self.mono fun x => by
        rw [encSetupLoopIn_apply]
        enc_len [encSetupLoopInFields, encUnary_apply]
    dsimp only [size]
    growth_poly [hκ]
  have hspec := IsPPTOn.iterateWith_spec
    (count := fun x : SetupLoopIn => 4 * x.κ)
    (initial := fun _ : SetupLoopIn => (0, [])) (step := setupIterStep)
    (by realize_ppt) (ComputableInPolyTime.const (0, [])) isPPTOn_setupIterStep
    inv (fun _ => ⟨rfl, rfl, fun _ h => by simp at h⟩)
    (fun x i ⟨k, acc⟩ hi ⟨rfl, hlen, hmem⟩ next hnext => by
      dsimp only [setupIterStep] at hnext
      cases hk : x.delQ.lookup k with
      | none =>
        rw [hk, ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
        obtain ⟨col, hcol, rfl⟩ := hnext
        refine ⟨rfl, by simp [hlen], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Nat.lt_succ_self _, length_uniformBits_mem_support hcol⟩
        · exact ⟨Nat.lt_succ_of_lt (hmem p hp').1, (hmem p hp').2⟩
      | some q =>
        rw [hk, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
        subst hnext
        refine ⟨rfl, by simp [hlen], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Nat.lt_succ_self _, by simp [maskColumn]⟩
        · exact ⟨Nat.lt_succ_of_lt (hmem p hp').1, (hmem p hp').2⟩)
    hsize fun x i ⟨k, acc⟩ hi ⟨rfl, hlen, hmem⟩ => by
      dsimp only at hlen
      have hacc : (encList (encProd encUnary encBits) acc).length ≤
          4 * x.κ * (2 * (2 * (4 * x.κ) + 1 + x.κ) + 1) := by
        refine length_encList_le_mul (encProd encUnary encBits) (by omega) fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := hmem p hp
        have hle : (encUnary p.1).length ≤ 4 * x.κ := by
          simpa [encUnary_apply] using Nat.le_of_lt (Nat.lt_of_lt_of_le hp1 hi)
        enc_len [hle, hp2]
      have hk : (encUnary k).length ≤ 4 * x.κ := by simpa [encUnary_apply] using hi
      dsimp only [size]
      enc_len [hacc, hk]
  exact (hspec.1.map (f := Prod.snd) (by realize_ppt)).congr fun x => by
    simp only [iterate_setupIterStep_eq, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    exact PMF.map_id _

theorem isPPTOn_setupTagsLoopWord {γ : Type} {eg : γ ↪ List Bool}
    {c κ : γ → ℕ} {es : γ → List (List Bool)} {ys : γ → List Bool}
    {delQ : γ → List (ℕ × DelQWord)}
    (hc : ComputableInPolyTime c eg encUnary) (hκ : ComputableInPolyTime κ eg encUnary)
    (hes : ComputableInPolyTime es eg (encList encBits))
    (hys : ComputableInPolyTime ys eg encBits)
    (hdq : ComputableInPolyTime delQ eg (encList (encProd encNat encDelQWord))) :
    IsPPTOn eg (encList (encProd encUnary encBits))
      fun a => setupTagsLoopWord (c a) (κ a) (es a) (ys a) (delQ a) (4 * κ a) :=
  isPPTOn_setupTagsLoopWord_in.preprocess (encSetupLoopIn_mk_polyTime hc hκ hes hys hdq)

private structure OpenLoopIn where
  c : ℕ
  κ : ℕ
  ids : List ℕ
  a : List Bool
  v : Bool
  sentD : List (ℕ × Bool)
  delQ : List (ℕ × DelQWord)
  openEqs : List (ℕ × OpenEqWord)

private enc_structure encOpenLoopIn : OpenLoopIn where
  c : encUnary,
  κ : encUnary,
  ids : (encList encNat),
  a : encBits,
  v : encBool,
  sentD : (encList (encProd encNat encBool)),
  delQ : (encList (encProd encNat encDelQWord)),
  openEqs : (encList (encProd encNat encOpenEqWord))

private abbrev OpenLoopSt := ℕ × (List (ℕ × Bool) × List (ℕ × OpenEqWord))

private abbrev encOpenLoopSt : OpenLoopSt ↪ List Bool :=
  encProd encUnary (encProd (encList (encProd encUnary encBool))
    (encList (encProd encNat encOpenEqWord)))

private def openIterStep (x : OpenLoopIn) (st : OpenLoopSt) : ProbComp OpenLoopSt :=
  match x.delQ.lookup st.1 with
  | some q =>
    let bit := dotMain x.c x.a q.main ^^
      (q.choice && (x.v ^^ xorBits (fun id => x.sentD.lookup id) x.ids))
    pure (st.1 + 1, (st.1, bit) :: st.2.1, st.2.2)
  | none => do
    let eqs0 := (openEqsAt st.2.2 st.1).map fun e => (e.vec, e.tagBit)
    let h0 := gf2Consistent x.c ((x.a, false) :: eqs0)
    let h1 := gf2Consistent x.c ((x.a, true) :: eqs0)
    let bit ← if h0 && h1 then unifBool else pure (if h0 then false else true)
    return (st.1 + 1, (st.1, bit) :: st.2.1, (st.1, ⟨x.a, x.v, bit⟩) :: st.2.2)

private theorem iterate_openIterStep_eq (x : OpenLoopIn) :
    ∀ k, OracleComp.iterate k (openIterStep x) (0, [], x.openEqs) =
      Prod.mk k <$> openTagLoopWord x.c x.ids x.a x.v x.sentD x.delQ x.openEqs k
  | 0 => rfl
  | k + 1 => by
    rw [OracleComp.iterate_succ, iterate_openIterStep_eq x k, bind_map_left]
    simp only [openTagLoopWord, map_bind]
    congr 1
    funext ⟨bits, eqs⟩
    dsimp only [openIterStep]
    cases x.delQ.lookup k with
    | some q => simp
    | none =>
      dsimp only
      split_ifs <;> simp [Functor.map_map]

private theorem isPPTOn_openIterStep :
    IsPPTOn (encProd encOpenLoopIn encOpenLoopSt) encOpenLoopSt
      (fun p => openIterStep p.1 p.2) := by
  have hh (b : Bool) : ComputableInPolyTime
      (fun p : OpenLoopIn × OpenLoopSt =>
        gf2Consistent p.1.c ((p.1.a, b) ::
          (openEqsAt p.2.2.2 p.2.1).map fun e => (e.vec, e.tagBit)))
      (encProd encOpenLoopIn encOpenLoopSt) encBool :=
    computableInPolyTime_gf2Consistent (by realize_ppt) (by realize_ppt)
  have hbit := IsPPTOn.cond (ComputableInPolyTime.bool_and' (hh false) (hh true))
    ((isPPTOn_uniform_bool _).congr (program' := fun _ => unifBool) fun _ => by
      rw [ProbComp.eval_uniform, eval_unifBool])
    (ComputableInPolyTime.ite (hh false) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true)).isPPTOn
  have _ : ComputableInPolyTime (fun q : (OpenLoopIn × OpenLoopSt) × Bool => q.1.2.1)
      (encProd (encProd encOpenLoopIn encOpenLoopSt) encBool) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hnone := hbit.map_with (f := fun p bit =>
    (p.2.1 + 1, (p.2.1, bit) :: p.2.2.1, (p.2.1, ⟨p.1.a, p.1.v, bit⟩) :: p.2.2.2)) (by realize_ppt)
  exact (IsPPTOn.optionElim
    (opt := fun p : OpenLoopIn × OpenLoopSt => p.1.delQ.lookup p.2.1)
    (onSome := fun p q =>
      let bit := dotMain p.1.c p.1.a q.main ^^
        (q.choice && (p.1.v ^^ xorBits (fun id => p.1.sentD.lookup id) p.1.ids))
      pure (p.2.1 + 1, (p.2.1, bit) :: p.2.2.1, p.2.2.2))
    (by realize_ppt) hnone
    (by realize_ppt : ComputableInPolyTime _ _ encOpenLoopSt).isPPTOn).congr fun ⟨x, st⟩ => by
      dsimp only [openIterStep]
      cases x.delQ.lookup st.1 with
      | some _ => rfl
      | none => dsimp only; split_ifs <;> simp [ProbComp.eval_map]

private theorem length_encOpenEqWord_cons_le (k : ℕ) (a : List Bool) (v bit : Bool)
    (eqs : List (ℕ × OpenEqWord)) :
    (encList (encProd encNat encOpenEqWord) ((k, ⟨a, v, bit⟩) :: eqs)).length ≤
      (encList (encProd encNat encOpenEqWord) eqs).length + (4 * k + 8 * a.length + 17) := by
  have hk : (encNat k).length ≤ k := length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self
  rw [encList_cons]
  enc_len [encOpenEqWord_apply, encOpenEqWordFields, hk]

private theorem openIterStep_invariant (x : OpenLoopIn) (i : ℕ) (st next : OpenLoopSt)
    (hi : i < 4 * x.κ)
    (hinv : st.1 = i ∧ st.2.1.length = i ∧ (∀ p ∈ st.2.1, p.1 < i) ∧
      (encList (encProd encNat encOpenEqWord) st.2.2).length ≤
        (encList (encProd encNat encOpenEqWord) x.openEqs).length +
          i * (4 * (4 * x.κ) + 8 * x.a.length + 17))
    (hnext : next ∈ (ProbComp.eval (openIterStep x st)).support) :
    next.1 = i + 1 ∧ next.2.1.length = i + 1 ∧ (∀ p ∈ next.2.1, p.1 < i + 1) ∧
      (encList (encProd encNat encOpenEqWord) next.2.2).length ≤
        (encList (encProd encNat encOpenEqWord) x.openEqs).length +
          (i + 1) * (4 * (4 * x.κ) + 8 * x.a.length + 17) := by
  rcases st with ⟨k, bits, eqs⟩; rcases hinv with ⟨rfl, hlen, hmem, heqs⟩
  have hcons_lt (b : Bool) : ∀ p ∈ (k, b) :: bits, p.1 < k + 1 := fun p hp =>
    (List.mem_cons.mp hp).elim (· ▸ Nat.lt_succ_self _) fun hp' => Nat.lt_succ_of_lt (hmem p hp')
  dsimp only [openIterStep] at hnext
  cases hk : x.delQ.lookup k with
  | some q =>
    rw [hk, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext; subst hnext
    exact ⟨rfl, by simp [hlen], hcons_lt _, by nlinarith⟩
  | none =>
    rw [hk] at hnext; dsimp only at hnext
    have hbit : ∃ bit, next = (k + 1, (k, bit) :: bits, (k, ⟨x.a, x.v, bit⟩) :: eqs) := by
      split_ifs at hnext <;>
        (rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
         obtain ⟨bit, _, hret⟩ := hnext
         rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hret
         exact ⟨bit, hret⟩)
    obtain ⟨bit, rfl⟩ := hbit
    have hcons := length_encOpenEqWord_cons_le k x.a x.v bit eqs
    exact ⟨rfl, by simp [hlen], hcons_lt bit, by nlinarith⟩

private theorem isPPTOn_openTagLoopWord_in :
    IsPPTOn encOpenLoopIn
      (encProd (encList (encProd encUnary encBool)) (encList (encProd encNat encOpenEqWord)))
      (fun x => openTagLoopWord x.c x.ids x.a x.v x.sentD x.delQ x.openEqs (4 * x.κ)) := by
  let inv (x : OpenLoopIn) (i : ℕ) (st : OpenLoopSt) : Prop :=
    st.1 = i ∧ st.2.1.length = i ∧ (∀ p ∈ st.2.1, p.1 < i) ∧
      (encList (encProd encNat encOpenEqWord) st.2.2).length ≤
        (encList (encProd encNat encOpenEqWord) x.openEqs).length +
          i * (4 * (4 * x.κ) + 8 * x.a.length + 17)
  let size (x : OpenLoopIn) : ℕ :=
    2 * (4 * x.κ) + 2 * (4 * x.κ * (2 * (2 * (4 * x.κ) + 2) + 1)) +
      ((encList (encProd encNat encOpenEqWord) x.openEqs).length +
        4 * x.κ * (4 * (4 * x.κ) + 8 * x.a.length + 17)) + 4
  have hsize : PolyBounded (fun x => (encOpenLoopIn x).length) size := by
    have hκ : PolyBounded (fun x => (encOpenLoopIn x).length) (fun x => x.κ) :=
      PolyBounded.self.mono fun x => by
        rw [encOpenLoopIn_apply]; enc_len [encOpenLoopInFields, encUnary_apply]
    have ha : PolyBounded (fun x => (encOpenLoopIn x).length) (fun x => x.a.length) :=
      PolyBounded.self.mono fun x => by rw [encOpenLoopIn_apply]; enc_len [encOpenLoopInFields]
    have he : PolyBounded (fun x => (encOpenLoopIn x).length)
        (fun x => (encList (encProd encNat encOpenEqWord) x.openEqs).length) :=
      PolyBounded.self.mono fun x => by rw [encOpenLoopIn_apply]; enc_len [encOpenLoopInFields]
    dsimp only [size]; growth_poly [hκ, ha, he]
  have hspec := IsPPTOn.iterateWith_spec
    (count := fun x : OpenLoopIn => 4 * x.κ) (initial := fun x : OpenLoopIn => (0, [], x.openEqs))
    (step := openIterStep) (by realize_ppt) (by realize_ppt) isPPTOn_openIterStep
    inv (fun _ => ⟨rfl, rfl, fun _ h => by simp at h, by simp⟩)
    (fun x i st hi hinv next hnext => openIterStep_invariant x i st next hi hinv hnext)
    hsize fun x i ⟨k, bits, eqs⟩ hi ⟨rfl, hlen, hmem, heqs⟩ => by
      dsimp only at hlen
      have hbits : (encList (encProd encUnary encBool) bits).length ≤
          4 * x.κ * (2 * (2 * (4 * x.κ) + 2) + 1) := by
        refine length_encList_le_mul (encProd encUnary encBool) (by omega) fun p hp => ?_
        have hle : p.1 ≤ 4 * x.κ := Nat.le_of_lt (Nat.lt_of_lt_of_le (hmem p hp) hi)
        have hb : (encBool p.2).length = 1 := by cases p.2 <;> rfl
        enc_len [hle, hb]
      have hk : (encUnary k).length ≤ 4 * x.κ := by simpa [encUnary_apply] using hi
      have heqs' : (encList (encProd encNat encOpenEqWord) eqs).length ≤
          (encList (encProd encNat encOpenEqWord) x.openEqs).length +
            4 * x.κ * (4 * (4 * x.κ) + 8 * x.a.length + 17) := by nlinarith
      dsimp only [size]; enc_len [hk, hbits, heqs']
  exact (hspec.1.map (f := Prod.snd) (by realize_ppt)).congr fun x => by
    simp only [iterate_openIterStep_eq, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    exact PMF.map_id _

theorem isPPTOn_openTagLoopWord {γ : Type} {eg : γ ↪ List Bool}
    {c κ : γ → ℕ} {ids : γ → List ℕ} {a : γ → List Bool} {v : γ → Bool}
    {sentD : γ → List (ℕ × Bool)} {delQ : γ → List (ℕ × DelQWord)}
    {openEqs : γ → List (ℕ × OpenEqWord)}
    (hc : ComputableInPolyTime c eg encUnary) (hκ : ComputableInPolyTime κ eg encUnary)
    (hids : ComputableInPolyTime ids eg (encList encNat))
    (ha : ComputableInPolyTime a eg encBits) (hv : ComputableInPolyTime v eg encBool)
    (hsd : ComputableInPolyTime sentD eg encNatBoolList)
    (hdq : ComputableInPolyTime delQ eg (encList (encProd encNat encDelQWord)))
    (hoq : ComputableInPolyTime openEqs eg (encList (encProd encNat encOpenEqWord))) :
    IsPPTOn eg
      (encProd (encList (encProd encUnary encBool)) (encList (encProd encNat encOpenEqWord)))
      fun x => openTagLoopWord (c x) (ids x) (a x) (v x) (sentD x) (delQ x) (openEqs x)
        (4 * κ x) :=
  isPPTOn_openTagLoopWord_in.preprocess (encOpenLoopIn_mk_polyTime hc hκ hids ha hv hsd hdq hoq)

@[local fun_prop]
private theorem isPPTOn_deliverMask :
    IsPPTOn
      (encProd (encProd (encProd (encProd encUnary encUnary) encHComSimWordState) encNat)
        (encProd encBool encBits))
      encBits
      (fun p => p.1.1.2.deliverMask p.1.1.1.1 p.1.1.1.2 p.1.2 p.2.1 p.2.2) := by
  have hsome : IsPPTOn
      (encProd (encProd (encProd (encProd (encProd encUnary encUnary) encHComSimWordState) encNat)
          (encProd encBool encBits))
        (encProd (encList encBits) (encProd encBits (encList encBits))))
      encBits
      (fun z => pure (maskColumn z.1.1.1.1.1 z.1.1.1.1.2 z.2.1 z.2.2.1 z.1.2.2 z.1.2.1
        fun t => (z.2.2.2.getD t []).getD z.1.1.2 false)) :=
    (computable_maskColumn_with (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encBits) false
        (by realize_ppt) (by realize_ppt))).isPPTOn
  have hnone : IsPPTOn
      (encProd (encProd (encProd (encProd encUnary encUnary) encHComSimWordState) encNat)
        (encProd encBool encBits))
      encBits (fun p => uniformBits p.1.1.1.2) :=
    ComputableInPolyTime.uniformBits (by realize_ppt)
  exact (IsPPTOn.optionElim
    (by realize_ppt : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × HComSimWordState) × ℕ) × (Bool × List Bool)) => p.1.1.2.setupResp)
      _ (encSilentOption (encProd (encList encBits) (encProd encBits (encList encBits)))))
    hnone hsome).congr fun p => by
      dsimp only [HComSimWordState.deliverMask]
      cases p.1.1.2.setupResp <;> rfl

@[local fun_prop]
private theorem isPPTOn_deliver :
    IsPPTOn
      (encProd (encProd (encProd encUnary encUnary) encHComSimWordState) (encProd encNat encBool))
      encHComSimWordState
      (fun p => p.1.2.deliver p.1.1.1 p.1.1.2 p.2.1 p.2.2) := by
  have hsamp : IsPPTOn
      (encProd (encProd (encProd encUnary encUnary) encHComSimWordState) (encProd encNat encBool))
      (encSilentOption encBits)
      (fun p => sampleGF2Affine p.1.1.1 (p.1.2.deliverEqs p.1.1.1 p.2.1 p.2.2)) :=
    isPPTOn_sampleGF2Affine (by realize_ppt) (by realize_ppt)
  have hmask := isPPTOn_deliverMask.preprocess
    (input := encProd (encProd (encProd (encProd encUnary encUnary) encHComSimWordState)
      (encProd encNat encBool)) (encSilentOption encBits))
    (prepare := fun z : (((ℕ × ℕ) × HComSimWordState) × (ℕ × Bool)) × Option (List Bool) =>
      ((((z.1.1.1.1, z.1.1.1.2), z.1.1.2), z.1.2.1), (z.1.2.2, z.2.getD []))) (by realize_ppt)
  have hfin : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × HComSimWordState) × (ℕ × Bool)) × Option (List Bool)) × List Bool =>
        q.1.1.1.2.recordDelivery q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2.1 q.1.1.2.2 (q.1.2.getD []) q.2)
      (encProd (encProd (encProd (encProd (encProd encUnary encUnary) encHComSimWordState)
        (encProd encNat encBool)) (encSilentOption encBits)) encBits)
      encHComSimWordState := by
    realize_ppt
  exact (hsamp.bind_with (hmask.bind_with hfin.isPPTOn)).congr fun _ => rfl

private theorem isPPTOn_subCorruptVerifier_inl :
    IsPPTOn (encProd encSubStepCtx fotFixedLenPartyPort.query)
      (encProd fotFixedLenIdealNetPort.reply encHComSimWordState)
      (fun z => z.1.1.2.subCorruptVerifier z.1.1.1.1 z.1.1.1.2 z.1.2 (.inl z.2)) := by
  have hcond : ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × HComSimWordState) × ℕ) × (Fin 2 × OTInput (List Bool)) =>
        decide (z.2.1 = 1))
      (encProd encSubStepCtx fotFixedLenPartyPort.query) encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin 2 => decide (i = 1))).comp
      (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.snd _ _))
  exact (computable_stepInputRouted (eg := encSubStepCtx) (es := encHComSimWordState)
    (P := fun _ i => i = 1) (L := fun a => a.1.1.1 + a.1.1.2) (sid := fun a => a.2)
    (st := fun a => a.1.2) (tbl := fun s => s.sub) (upd := fun s t => { s with sub := t })
    hcond (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)).isPPTOn.congr fun z => by
      dsimp only [HComSimWordState.subCorruptVerifier]
      by_cases h : z.2.1 = 1 <;> simp [h]

private theorem isPPTOn_subCorruptVerifier_inr :
    IsPPTOn (encProd encSubStepCtx fotBoolBackPort.query)
      (encProd fotFixedLenIdealNetPort.reply encHComSimWordState)
      (fun z => z.1.1.2.subCorruptVerifier z.1.1.1.1 z.1.1.1.2 z.1.2 (.inr z.2)) := by
  have : Finite OTBackdoor := Finite.of_equiv _ otBackdoorEquiv.symm
  have := finite_otStatus
  have := finite_otBackdoorReply
  have : ComputableInPolyTime OTBackdoorReply.status encOTStatus fotBoolBackPort.reply :=
    .of_finite _
  refine (IsPPTOn.finite_cases (tagEncoding := fotBoolBackPort.query) (tag := Prod.snd)
    (branch := fun bq (z : (((ℕ × ℕ) × HComSimWordState) × ℕ) × OTBackdoor) =>
      z.1.1.2.subCorruptVerifier z.1.1.1.1 z.1.1.1.2 z.1.2 (.inr bq))
    (by realize_ppt) fun bq => ?_).congr fun _ => rfl
  let eIn := encProd encSubStepCtx fotBoolBackPort.query
  let eOut := encProd fotFixedLenIdealNetPort.reply encHComSimWordState
  cases bq with
  | query =>
    refine (by realize_ppt [eIn, eOut, fotFixedLenIdealNetPort, WordPort.sum] :
      ComputableInPolyTime (fun z : (((ℕ × ℕ) × HComSimWordState) × ℕ) × OTBackdoor =>
        ((.inr (.status ⟨(z.1.1.2.sub.msgs.lookup z.1.2).isSome,
          (z.1.1.2.sub.choice.lookup z.1.2).isSome, z.1.1.2.sub.deliv.contains z.1.2,
          z.1.1.2.sub.abort.contains z.1.2⟩) :
          RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), z.1.1.2)) eIn eOut).isPPTOn.congr
      fun _ => by simp only [HComSimWordState.subCorruptVerifier, SimOTTables.toSub,
        OTState.status, Option.isSome_map]
  | abort =>
    refine (by realize_ppt [eIn, eOut, fotFixedLenIdealNetPort, WordPort.sum] :
      ComputableInPolyTime (fun z : (((ℕ × ℕ) × HComSimWordState) × ℕ) × OTBackdoor =>
        let p := z.1.1.2.sub.stepBackdoor 0 z.1.2 .abort
        ((.inr p.1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply),
          { z.1.1.2 with sub := p.2 })) eIn eOut).isPPTOn.congr fun _ => by
      simp only [HComSimWordState.subCorruptVerifier, SimOTTables.stepBackdoor]
  | deliver =>
    have hstay : IsPPTOn eIn eOut (fun z =>
        pure ((.inr .ack : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), z.1.1.2)) :=
      (by realize_ppt [eIn, eOut, fotFixedLenIdealNetPort, WordPort.sum] :
        ComputableInPolyTime _ eIn eOut).isPPTOn
    have hdel : IsPPTOn (encProd eIn encBool) eOut (fun z =>
        (fun s' => ((.inr .ack : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), s')) <$>
          z.1.1.1.2.deliver z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.2 z.2) :=
      ((isPPTOn_deliver.preprocess (input := encProd eIn encBool)
        (prepare := fun z => ((z.1.1.1.1, z.1.1.1.2), (z.1.1.2, z.2)))
        (by realize_ppt [eIn])).map_with
        (f := fun _ s' => ((.inr .ack : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply), s'))
        (by realize_ppt [eIn, eOut, fotFixedLenIdealNetPort, WordPort.sum])).congr fun _ => by
          simp only [ProbComp.eval_map]
    dsimp only [HComSimWordState.subCorruptVerifier]
    refine IsPPTOn.cond (by realize_ppt) ?_ hstay
    exact (IsPPTOn.optionElim
      (opt := fun z : (((ℕ × ℕ) × HComSimWordState) × ℕ) × OTBackdoor =>
        z.1.1.2.sub.choice.lookup z.1.2) (by realize_ppt [eIn]) hstay hdel).congr fun z => by
      cases z.1.1.2.sub.choice.lookup z.1.2 <;> rfl

@[fun_prop]
theorem isPPTOn_subCorruptVerifier :
    IsPPTOn
      (encProd (encProd (encProd encUnary encUnary) encHComSimWordState)
        (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd fotFixedLenIdealNetPort.reply encHComSimWordState)
      (fun p => p.1.2.subCorruptVerifier p.1.1.1 p.1.1.2 p.2.1 p.2.2) := by
  have hre : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × HComSimWordState) × ℕ ×
          RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
        ((p.1, p.2.1), p.2.2))
      (encProd (encProd (encProd encUnary encUnary) encHComSimWordState)
        (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd encSubStepCtx (encSum fotFixedLenPartyPort.query fotBoolBackPort.query)) := by
    unfold fotFixedLenIdealNetPort WordPort.sum
    realize_ppt
  exact ((IsPPTOn.sumElimSnd isPPTOn_subCorruptVerifier_inl
    isPPTOn_subCorruptVerifier_inr).preprocess hre).congr fun p => by
    rcases p with ⟨⟨⟨c, κ⟩, s⟩, ⟨sid, (⟨i, x⟩ | bq)⟩⟩ <;> rfl

end Cslib.Crypto.Protocols.UC.HComWordInternal

end
