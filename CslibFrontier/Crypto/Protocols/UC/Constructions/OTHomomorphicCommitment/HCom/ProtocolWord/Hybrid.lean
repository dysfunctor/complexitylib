/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Ports
import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
import CslibFrontier.Foundations.Data.List.LookupUpdate

/-!
# Association-List Word State and UC Equivalence for `hComProtocol0Word`

`HComSenderState` and `HComReceiverState` store slot tables as total functions (`ℕ → Option Bool`,
`List ℕ → Option Bool`), so the state of `hComHybrid0` is uncountable and cannot carry a
`WordCodec`. This module defines the association-list counterpart `HComHybridWordState` with its
binary codec, the word-state `fotFixedLen`-hybrid protocol `hComHybrid0Word cap`, and the composed
protocol `hComProtocol0Word cap` (#1212). It proves that every activation of the word-state hybrid
projects onto the corresponding activation of `hComHybrid0 cap`, and hence that both composed
protocols have equal UC output distributions.

Each table becomes a prepend-only association list whose head entry wins on `List.lookup`. The
sampling and subroutine loops (`sendStringOTLoop`, `chooseStringOTLoop`, `pollStringOTLoop`) and the
checks (`mkSetupResp`, `checkSetupResp`, `mkOpenTag`, `checkOpenMsg`) are those of `hComHybrid0`.
The handlers that make no subroutine call are plain functions on the state.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HCom.HComSenderWordState`, `HComReceiverWordState`,
  `HComHybridWordState`: association-list party states and their combination.
* `Cslib.Crypto.Protocols.UC.HCom.encHComHybridWordState`, `hComHybridWordStateDecoder`: framed
  binary state encoding and total decoder, assembled from the two party codecs.
* `Cslib.Crypto.Protocols.UC.HCom.HComHybridWordState.toAbstract`: projection to
  `HComHybridState`.
* `Cslib.Crypto.Protocols.UC.hComHybrid0Word`, `hComProtocol0Word`: word-state hybrid protocol and
  its composition with `fotFixedLen (hComOTLen cap)`.

## Main results

* `Cslib.Crypto.Protocols.UC.map_toAbstract_hComHybrid0Word_handle`: single-step refinement; each
  activation of `hComHybrid0Word cap` maps to the activation of `hComHybrid0 cap` as a program.
* `Cslib.Crypto.Protocols.UC.eval_exec_composeDyn_hComHybrid0Word_eq`: UC execution equivalence
  over an arbitrary dynamic subroutine protocol.
* `Cslib.Crypto.Protocols.UC.eval_exec_hComProtocol0Word_eq`: UC execution equivalence between
  `hComProtocol0Word cap` and `hComProtocol0 cap`.
* `Cslib.Crypto.Protocols.UC.hComHybrid0Word_polyBounded`, `hComProtocol0Word_polyBounded`: the
  capacity-independent call budgets of `hComHybrid0` and `hComProtocol0`.

## Scope and guarantees

The equivalences hold in this library's two-party, static-corruption, pull-based UC model for every
adversary, corruption set, environment, security parameter, and auxiliary input, with no query
bound. The strict-PPT certificate `hComHybrid0Word_isPPT` (#1212) is in the sibling module
`HCom.ProtocolWord.PPT`. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.BitString Cslib.Probability Cslib.ForMathlib.List

namespace HCom

/-! ### Association-list word states and codecs -/

/-- Association-list state of honest committer `0`, mirroring `HComSenderState`. In every list the
head entry wins on `List.lookup`. -/
structure HComSenderWordState : Type where
  /-- Committed bits `(id, b)`. -/
  bits : List (ℕ × Bool) := []
  /-- Opened linear combinations `(ids, y)`. -/
  opened : List (List ℕ × Bool) := []
  /-- Setup randomness `(r, M_0)` once `startCommitterSetup` has run. -/
  setup : Option (List Bool × List (List Bool)) := none
  /-- Setup response published on `sendSetupResponse`. -/
  setupResp : Option SetupResp := none
  /-- Published masked bits `(id, d)`. -/
  sentD : List (ℕ × Bool) := []
  /-- Published opening payloads `(ids, (y, tag))`. -/
  sentOpen : List (List ℕ × (Bool × List Bool)) := []
  deriving DecidableEq, Repr

/-- Association-list state of honest verifier `1`, mirroring `HComReceiverState`. In every list the
head entry wins on `List.lookup`. -/
structure HComReceiverWordState : Type where
  /-- Choice vector `Δ` once `startVerifierSetup` has run. -/
  delta : Option (List Bool) := none
  /-- Collected OT outputs and challenge vectors. -/
  chal : Option (List (List Bool) × List (List Bool)) := none
  /-- Whether `verifySetup` succeeded. -/
  setupPassed : Bool := false
  /-- Accepted masked bits `(id, d)`. -/
  recvD : List (ℕ × Bool) := []
  /-- Accepted linear openings `(ids, y)`. -/
  recvOpen : List (List ℕ × Bool) := []
  /-- Sticky abort flag. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Combined word state of `hComHybrid0Word`, mirroring `HComHybridState`. -/
structure HComHybridWordState : Type where
  /-- Word state of honest committer `0`. -/
  sender : HComSenderWordState := {}
  /-- Word state of honest verifier `1`. -/
  receiver : HComReceiverWordState := {}
  deriving DecidableEq, Repr

/-- Framed tuple encoding `(bits, opened, setup, setupResp, sentD, sentOpen)` (binary `encNat`
slots, framed lists, tagged options) and total decoder for `HComSenderWordState`. -/
dec_structure encHComSenderWordState hComSenderWordStateDecoder : HComSenderWordState where
  bits : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  opened : (Decoder.list ((Decoder.list Decoder.nat).pair Decoder.bool)),
  setup : (Decoder.option (Decoder.bits.pair (Decoder.list Decoder.bits))),
  setupResp : (Decoder.option setupRespDecoder),
  sentD : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  sentOpen : (Decoder.list ((Decoder.list Decoder.nat).pair (Decoder.bool.pair Decoder.bits)))

/-- Framed tuple encoding `(delta, chal, setupPassed, recvD, recvOpen, aborted)` (binary `encNat`
slots, framed lists, tagged options) and total decoder for `HComReceiverWordState`. -/
dec_structure encHComReceiverWordState hComReceiverWordStateDecoder : HComReceiverWordState where
  delta : (Decoder.option Decoder.bits),
  chal : (Decoder.option ((Decoder.list Decoder.bits).pair (Decoder.list Decoder.bits))),
  setupPassed : Decoder.bool,
  recvD : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  recvOpen : (Decoder.list ((Decoder.list Decoder.nat).pair Decoder.bool)),
  aborted : Decoder.bool

/-- Framed pair encoding `(sender, receiver)` and total decoder for `HComHybridWordState`. -/
dec_structure encHComHybridWordState hComHybridWordStateDecoder : HComHybridWordState where
  sender : hComSenderWordStateDecoder,
  receiver : hComReceiverWordStateDecoder

/-- Interpret an association-list committer state as an `HComSenderState`. -/
@[expose] def HComSenderWordState.toAbstract (s : HComSenderWordState) : HComSenderState where
  bits id := s.bits.lookup id
  opened ids := s.opened.lookup ids
  setup := s.setup
  setupResp := s.setupResp
  sentD id := s.sentD.lookup id
  sentOpen ids := s.sentOpen.lookup ids

/-- Interpret an association-list verifier state as an `HComReceiverState`. -/
@[expose] def HComReceiverWordState.toAbstract (s : HComReceiverWordState) :
    HComReceiverState where
  delta := s.delta
  chal := s.chal
  setupPassed := s.setupPassed
  recvD id := s.recvD.lookup id
  recvOpen ids := s.recvOpen.lookup ids
  aborted := s.aborted

/-- Interpret an `HComHybridWordState` as an `HComHybridState`. -/
@[expose] def HComHybridWordState.toAbstract (s : HComHybridWordState) : HComHybridState where
  sender := s.sender.toAbstract
  receiver := s.receiver.toAbstract

/-! ### Word-state party and network handlers -/

/-- Word-state party input of honest committer `0`. -/
@[expose] def HComSenderWordState.stepInput (c : ℕ) (x : HComInput) (s : HComSenderWordState) :
    HComSenderWordState :=
  match x with
  | .commit id b =>
    if id < c && (s.bits.lookup id).isNone then { s with bits := (id, b) :: s.bits } else s
  | .openLin ids =>
    if ids.all (fun id => (s.bits.lookup id).isSome) then
      { s with opened := (ids, xorBits (fun id => s.bits.lookup id) ids) :: s.opened }
    else s
  | .queryCommit _ | .queryOpen _ => s

/-- Word-state party poll of honest verifier `1`. -/
@[expose] def HComReceiverWordState.poll (x : HComInput) (s : HComReceiverWordState) :
    Option HComOutput :=
  match x with
  | .queryCommit id =>
    if (s.recvD.lookup id).isSome then some (.committed id)
    else if s.aborted then some .aborted else none
  | .queryOpen ids =>
    match s.recvOpen.lookup ids with
    | some y => some (.openedLin ids y)
    | none => if s.aborted then some .aborted else none
  | .commit _ _ | .openLin _ => none

namespace HComHybridWordState

/-- Word-state party-port transition; ports of corrupted parties are inert. -/
@[expose] def stepParty (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComInput)
    (s : HComHybridWordState) : Option HComOutput × HComHybridWordState :=
  if i = 0 then
    if (0 : Fin 2) ∈ C then (none, s) else (none, { s with sender := s.sender.stepInput c x })
  else if (1 : Fin 2) ∈ C then (none, s) else (s.receiver.poll x, s)

/-- Word-state `startCommitterSetup` handler. -/
@[expose] def netStartCommitterSetup (c κ : ℕ) (C : Finset (Fin 2)) (s : HComHybridWordState) :
    ProbOracleComp StringOTDynSpec (HComNetR × HComHybridWordState) :=
  if (0 : Fin 2) ∈ C || s.sender.setup.isSome then pure (.ack, s)
  else do
    let r ← ProbOracleComp.sample (uniformBits (c + κ))
    let m0s ← ProbOracleComp.sample (OracleComp.replicate (hComOTCount κ) (uniformBits (c + κ)))
    sendStringOTLoop (c + κ) r m0s (hComOTCount κ)
    return (.ack, { s with sender := { s.sender with setup := some (r, m0s) } })

/-- Word-state `startVerifierSetup` handler. -/
@[expose] def netStartVerifierSetup (κ : ℕ) (C : Finset (Fin 2)) (s : HComHybridWordState) :
    ProbOracleComp StringOTDynSpec (HComNetR × HComHybridWordState) :=
  if (1 : Fin 2) ∈ C || s.receiver.delta.isSome then pure (.ack, s)
  else do
    let delta ← ProbOracleComp.sample (uniformBits (hComOTCount κ))
    chooseStringOTLoop delta (hComOTCount κ)
    return (.ack, { s with receiver := { s.receiver with delta := some delta } })

/-- Word-state `sendSetupChallenge` handler. -/
@[expose] def netSendSetupChallenge (c κ : ℕ) (C : Finset (Fin 2)) (s : HComHybridWordState) :
    ProbOracleComp StringOTDynSpec (HComNetR × HComHybridWordState) :=
  if (1 : Fin 2) ∈ C then pure (.challenge none, s)
  else match s.receiver.chal with
    | some (_, es) => pure (.challenge (some es), s)
    | none =>
      if s.receiver.aborted || s.receiver.delta.isNone then pure (.challenge none, s)
      else do
        match ← pollStringOTLoop (hComOTCount κ) with
        | .ready qs =>
          let es ← ProbOracleComp.sample (OracleComp.replicate κ (uniformBits c))
          return (.challenge (some es),
            { s with receiver := { s.receiver with chal := some (qs, es) } })
        | .aborted =>
          return (.challenge none, { s with receiver := { s.receiver with aborted := true } })
        | .pending => return (.challenge none, s)

/-- Word-state `sendSetupResponse` transition. -/
@[expose] def netSendSetupResponse (c κ : ℕ) (C : Finset (Fin 2)) (es : List (List Bool))
    (s : HComHybridWordState) : HComNetR × HComHybridWordState :=
  if (0 : Fin 2) ∈ C then (.setupResp none, s)
  else match s.sender.setupResp with
    | some resp => (.setupResp (some resp), s)
    | none =>
      let authOk := if (1 : Fin 2) ∈ C then true
        else match s.receiver.chal with | some (_, es') => es == es' | none => false
      match s.sender.setup with
      | some (r, m0s) =>
        if authOk && es.length == κ then
          let resp := mkSetupResp c κ r m0s es
          (.setupResp (some resp), { s with sender := { s.sender with setupResp := some resp } })
        else (.setupResp none, s)
      | none => (.setupResp none, s)

/-- Word-state `verifySetup` transition. -/
@[expose] def netVerifySetup (c κ : ℕ) (C : Finset (Fin 2)) (resp : SetupResp)
    (s : HComHybridWordState) : HComNetR × HComHybridWordState :=
  if (1 : Fin 2) ∈ C || s.receiver.aborted || s.receiver.setupPassed then (.ack, s)
  else match s.receiver.delta, s.receiver.chal with
    | some delta, some (qs, es) =>
      let authOk := if (0 : Fin 2) ∈ C then true else s.sender.setupResp == some resp
      if !authOk then (.ack, s)
      else if checkSetupResp c κ delta qs es resp then
        (.ack, { s with receiver := { s.receiver with setupPassed := true } })
      else (.ack, { s with receiver := { s.receiver with aborted := true } })
    | _, _ => (.ack, s)

/-- Word-state `sendCommit` transition. -/
@[expose] def netSendCommit (C : Finset (Fin 2)) (id : ℕ) (s : HComHybridWordState) :
    HComNetR × HComHybridWordState :=
  if (0 : Fin 2) ∈ C then (.commitBit none, s)
  else match s.sender.sentD.lookup id with
    | some d => (.commitBit (some d), s)
    | none =>
      match s.sender.setup, s.sender.bits.lookup id with
      | some (r, _), some b =>
        let d := b ^^ r.getD id false
        (.commitBit (some d),
          { s with sender := { s.sender with sentD := (id, d) :: s.sender.sentD } })
      | _, _ => (.commitBit none, s)

/-- Word-state `recvCommit` transition. -/
@[expose] def netRecvCommit (c : ℕ) (C : Finset (Fin 2)) (id : ℕ) (d : Bool)
    (s : HComHybridWordState) : HComNetR × HComHybridWordState :=
  if (1 : Fin 2) ∈ C || s.receiver.aborted || !s.receiver.setupPassed ||
      !(id < c) || (s.receiver.recvD.lookup id).isSome then (.ack, s)
  else
    let authOk := if (0 : Fin 2) ∈ C then true else s.sender.sentD.lookup id == some d
    if authOk then
      (.ack, { s with receiver := { s.receiver with recvD := (id, d) :: s.receiver.recvD } })
    else (.ack, s)

/-- Word-state `sendOpen` transition. -/
@[expose] def netSendOpen (κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ) (s : HComHybridWordState) :
    HComNetR × HComHybridWordState :=
  if (0 : Fin 2) ∈ C then (.openMsg none, s)
  else match s.sender.sentOpen.lookup ids with
    | some msg => (.openMsg (some msg), s)
    | none =>
      match s.sender.setup, s.sender.opened.lookup ids with
      | some (_, m0s), some y =>
        if ids.all (fun id => (s.sender.sentD.lookup id).isSome) then
          let tag := mkOpenTag κ m0s ids
          (.openMsg (some (y, tag)),
            { s with sender :=
              { s.sender with sentOpen := (ids, (y, tag)) :: s.sender.sentOpen } })
        else (.openMsg none, s)
      | _, _ => (.openMsg none, s)

/-- Word-state `recvOpen` transition. -/
@[expose] def netRecvOpen (κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ) (y : Bool) (tag : List Bool)
    (s : HComHybridWordState) : HComNetR × HComHybridWordState :=
  if (1 : Fin 2) ∈ C || s.receiver.aborted || !s.receiver.setupPassed ||
      (s.receiver.recvOpen.lookup ids).isSome ||
      !ids.all (fun id => (s.receiver.recvD.lookup id).isSome) then (.ack, s)
  else match s.receiver.delta, s.receiver.chal with
    | some delta, some (qs, _) =>
      let authOk := if (0 : Fin 2) ∈ C then true
        else s.sender.sentOpen.lookup ids == some (y, tag)
      if !authOk then (.ack, s)
      else if checkOpenMsg κ delta qs (fun id => s.receiver.recvD.lookup id) ids y tag then
        (.ack, { s with receiver :=
          { s.receiver with recvOpen := (ids, y) :: s.receiver.recvOpen } })
      else (.ack, { s with receiver := { s.receiver with aborted := true } })
    | _, _ => (.ack, s)

/-- Word-state outer network handler of `hComHybrid0Word`. -/
@[expose] def netHandle (c κ : ℕ) (C : Finset (Fin 2)) (q : HComNetQ) (s : HComHybridWordState) :
    ProbOracleComp StringOTDynSpec (HComNetR × HComHybridWordState) :=
  match q with
  | .startCommitterSetup => netStartCommitterSetup c κ C s
  | .startVerifierSetup => netStartVerifierSetup κ C s
  | .sendSetupChallenge => netSendSetupChallenge c κ C s
  | .sendSetupResponse es => pure (netSendSetupResponse c κ C es s)
  | .verifySetup resp => pure (netVerifySetup c κ C resp s)
  | .sendCommit id => pure (netSendCommit C id s)
  | .recvCommit id d => pure (netRecvCommit c C id d s)
  | .sendOpen ids => pure (netSendOpen κ C ids s)
  | .recvOpen ids y tag => pure (netRecvOpen κ C ids y tag s)

end HComHybridWordState

end HCom

open HCom

/-! ### Word-state hybrid and composed protocols -/

/-- Word-state counterpart of `hComHybrid0 cap`: the dynamic-SID `fotFixedLen`-hybrid commitment
protocol on association-list states. -/
@[expose] def hComHybrid0Word (cap : ℕ → ℕ) :
    DynHybridProtocol ℕ 2 HComInput HComOutput HComNetQ HComNetR
      (OTInput (List Bool)) (OTOutput (List Bool)) :=
  fun κ C =>
    { State := HComHybridWordState
      init := pure {}
      handle q s :=
        match q with
        | .inl (i, x) => pure (s.stepParty (cap κ) C i x)
        | .inr nq => s.netHandle (cap κ) κ C nq }

/-- Composed word-state `fotFixedLen`-hybrid protocol, mirroring `hComProtocol0 cap`. -/
abbrev hComProtocol0Word (cap : ℕ → ℕ) :=
  composeDyn (hComHybrid0Word cap) (fotFixedLen (hComOTLen cap)).toProtocol

/-! ### Single-step refinement -/

section Refinement

variable (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (s : HComHybridWordState)

/-- Result of `hComHybrid0 cap κ C` on network query `q` from the projection of `s`. -/
private abbrev abstractNet (q : HComNetQ) :
    ProbOracleComp StringOTDynSpec (HComNetR × HComHybridState) :=
  ((hComHybrid0 cap κ C).handle (.inr q)).run s.toAbstract

private theorem stepParty_refines (i : Fin 2) (x : HComInput) :
    ((hComHybrid0 cap κ C).handle (.inl (i, x))).run s.toAbstract =
      pure (Prod.map _root_.id HComHybridWordState.toAbstract (s.stepParty (cap κ) C i x)) := by
  dsimp only [hComHybrid0, StateT.run, HComHybridWordState.stepParty]
  by_cases hi : i = 0
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [hi, h0, ↓reduceIte, Prod.map_apply, id_eq]
    · simp only [hi, h0, ↓reduceIte]
      cases x with
      | commit id b =>
        by_cases h : (id < cap κ && (s.sender.bits.lookup id).isNone) = true <;>
          simp only [HComSenderWordState.stepInput, HComHybridWordState.toAbstract,
            HComSenderWordState.toAbstract, Prod.map_apply, id_eq, h, ↓reduceIte,
            Bool.false_eq_true, lookup_cons_eq_functionUpdate]
      | openLin ids =>
        by_cases h : (ids.all fun id => (s.sender.bits.lookup id).isSome) = true <;>
          simp only [HComSenderWordState.stepInput, HComHybridWordState.toAbstract,
            HComSenderWordState.toAbstract, Prod.map_apply, id_eq, h, ↓reduceIte,
            Bool.false_eq_true, lookup_cons_eq_functionUpdate]
      | queryCommit _ | queryOpen _ => rfl
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [hi, h1, ↓reduceIte, Prod.map_apply, id_eq]
    · simp only [hi, h1, ↓reduceIte]
      cases x <;> rfl

private theorem netStartCommitterSetup_refines :
    abstractNet cap κ C s .startCommitterSetup =
      Prod.map _root_.id HComHybridWordState.toAbstract <$>
        s.netStartCommitterSetup (cap κ) κ C := by
  dsimp only [abstractNet, hComHybrid0, StateT.run, HComHybridWordState.netStartCommitterSetup,
    HComHybridWordState.toAbstract, HComSenderWordState.toAbstract]
  split_ifs
  · rfl
  · simp only [map_bind, map_pure]
    rfl

private theorem netStartVerifierSetup_refines :
    abstractNet cap κ C s .startVerifierSetup =
      Prod.map _root_.id HComHybridWordState.toAbstract <$> s.netStartVerifierSetup κ C := by
  dsimp only [abstractNet, hComHybrid0, StateT.run, HComHybridWordState.netStartVerifierSetup,
    HComHybridWordState.toAbstract, HComReceiverWordState.toAbstract]
  split_ifs
  · rfl
  · simp only [map_bind, map_pure]
    rfl

private theorem netSendSetupChallenge_refines :
    abstractNet cap κ C s .sendSetupChallenge =
      Prod.map _root_.id HComHybridWordState.toAbstract <$>
        s.netSendSetupChallenge (cap κ) κ C := by
  rcases s with ⟨_, ⟨_, _ | ⟨_, _⟩, _, _, _, _⟩⟩ <;>
    dsimp only [abstractNet, hComHybrid0, StateT.run, HComHybridWordState.netSendSetupChallenge,
      HComHybridWordState.toAbstract, HComReceiverWordState.toAbstract] <;>
    split_ifs
  · rfl
  · rfl
  · rw [map_bind]
    refine congrArg _ (funext fun res => ?_)
    cases res with
    | ready qs =>
      simp only [map_bind, map_pure]
      rfl
    | aborted | pending => rfl
  · rfl
  · rfl

private theorem netSendSetupResponse_refines (es : List (List Bool)) :
    abstractNet cap κ C s (.sendSetupResponse es) =
      pure (Prod.map _root_.id HComHybridWordState.toAbstract
        (s.netSendSetupResponse (cap κ) κ C es)) := by
  rcases s with ⟨⟨_, _, _ | ⟨_, _⟩, _ | _, _, _⟩, ⟨_, _ | ⟨_, _⟩, _, _, _, _⟩⟩ <;>
    dsimp only [abstractNet, hComHybrid0, StateT.run, HComHybridWordState.netSendSetupResponse,
      HComHybridWordState.toAbstract, HComSenderWordState.toAbstract,
      HComReceiverWordState.toAbstract] <;>
    split_ifs <;> rfl

private theorem netVerifySetup_refines (resp : SetupResp) :
    abstractNet cap κ C s (.verifySetup resp) =
      pure (Prod.map _root_.id HComHybridWordState.toAbstract
        (s.netVerifySetup (cap κ) κ C resp)) := by
  rcases s with ⟨_, ⟨_ | _, _ | ⟨_, _⟩, _, _, _, _⟩⟩ <;>
    dsimp only [abstractNet, hComHybrid0, StateT.run, HComHybridWordState.netVerifySetup,
      HComHybridWordState.toAbstract, HComSenderWordState.toAbstract,
      HComReceiverWordState.toAbstract] <;>
    split_ifs <;> rfl

private theorem netSendCommit_refines (id : ℕ) :
    abstractNet cap κ C s (.sendCommit id) =
      pure (Prod.map _root_.id HComHybridWordState.toAbstract (s.netSendCommit C id)) := by
  rcases s with ⟨⟨bits, _, _ | ⟨_, _⟩, _, sentD, _⟩, _⟩ <;>
    dsimp only [abstractNet, hComHybrid0, StateT.run, HComHybridWordState.netSendCommit,
      HComHybridWordState.toAbstract, HComSenderWordState.toAbstract] <;>
    cases sentD.lookup id <;> cases bits.lookup id <;> dsimp only <;> split_ifs <;>
    simp only [Prod.map_apply, id_eq, HComHybridWordState.toAbstract,
      HComSenderWordState.toAbstract, lookup_cons_eq_functionUpdate]

private theorem netRecvCommit_refines (id : ℕ) (d : Bool) :
    abstractNet cap κ C s (.recvCommit id d) =
      pure (Prod.map _root_.id HComHybridWordState.toAbstract
        (s.netRecvCommit (cap κ) C id d)) := by
  dsimp only [abstractNet, hComHybrid0, StateT.run, HComHybridWordState.netRecvCommit,
    HComHybridWordState.toAbstract, HComSenderWordState.toAbstract,
    HComReceiverWordState.toAbstract]
  split_ifs <;>
    simp only [Prod.map_apply, id_eq, HComHybridWordState.toAbstract,
      HComSenderWordState.toAbstract, HComReceiverWordState.toAbstract,
      lookup_cons_eq_functionUpdate]

private theorem netSendOpen_refines (ids : List ℕ) :
    abstractNet cap κ C s (.sendOpen ids) =
      pure (Prod.map _root_.id HComHybridWordState.toAbstract (s.netSendOpen κ C ids)) := by
  rcases s with ⟨⟨_, opened, _ | ⟨_, _⟩, _, _, sentOpen⟩, _⟩ <;>
    dsimp only [abstractNet, hComHybrid0, StateT.run, HComHybridWordState.netSendOpen,
      HComHybridWordState.toAbstract, HComSenderWordState.toAbstract] <;>
    cases sentOpen.lookup ids <;> cases opened.lookup ids <;> dsimp only <;> split_ifs <;>
    simp only [Prod.map_apply, id_eq, HComHybridWordState.toAbstract,
      HComSenderWordState.toAbstract, lookup_cons_eq_functionUpdate]

private theorem netRecvOpen_refines (ids : List ℕ) (y : Bool) (tag : List Bool) :
    abstractNet cap κ C s (.recvOpen ids y tag) =
      pure (Prod.map _root_.id HComHybridWordState.toAbstract
        (s.netRecvOpen κ C ids y tag)) := by
  rcases s with ⟨_, ⟨_ | _, _ | ⟨_, _⟩, _, _, _, _⟩⟩ <;>
    dsimp only [abstractNet, hComHybrid0, StateT.run, HComHybridWordState.netRecvOpen,
      HComHybridWordState.toAbstract, HComSenderWordState.toAbstract,
      HComReceiverWordState.toAbstract] <;>
    split_ifs <;>
    simp only [Prod.map_apply, id_eq, HComHybridWordState.toAbstract,
      HComSenderWordState.toAbstract, HComReceiverWordState.toAbstract,
      lookup_cons_eq_functionUpdate]

/-- **Single-step refinement:** every activation of `hComHybrid0Word cap`, mapped along
`HComHybridWordState.toAbstract`, is the activation of `hComHybrid0 cap` from the projected state,
as a program with the same private samples and `fotFixedLen` calls. -/
theorem map_toAbstract_hComHybrid0Word_handle (q : (Fin 2 × HComInput) ⊕ HComNetQ) :
    Prod.map _root_.id HComHybridWordState.toAbstract <$>
        ((hComHybrid0Word cap κ C).handle q).run s =
      ((hComHybrid0 cap κ C).handle q).run s.toAbstract := by
  rcases q with ⟨i, x⟩ | nq
  · exact (stepParty_refines cap κ C s i x).symm
  · cases nq with
    | startCommitterSetup => exact (netStartCommitterSetup_refines cap κ C s).symm
    | startVerifierSetup => exact (netStartVerifierSetup_refines cap κ C s).symm
    | sendSetupChallenge => exact (netSendSetupChallenge_refines cap κ C s).symm
    | sendSetupResponse es => exact (netSendSetupResponse_refines cap κ C s es).symm
    | verifySetup resp => exact (netVerifySetup_refines cap κ C s resp).symm
    | sendCommit id => exact (netSendCommit_refines cap κ C s id).symm
    | recvCommit id d => exact (netRecvCommit_refines cap κ C s id d).symm
    | sendOpen ids => exact (netSendOpen_refines cap κ C s ids).symm
    | recvOpen ids y tag => exact (netRecvOpen_refines cap κ C s ids y tag).symm

end Refinement

/-! ### UC execution equivalence and call budgets -/

/-- Replacing `hComHybrid0 cap` by `hComHybrid0Word cap` preserves the UC output distribution over
every dynamic subroutine protocol `σ`, for every adversary, static corruption set, environment,
security parameter, and auxiliary input. -/
theorem eval_exec_composeDyn_hComHybrid0Word_eq (cap : ℕ → ℕ) {NQ NR AdvQ AdvR : Type}
    (σ : Protocol 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR)
    (A : ExecAdversary 2 HComInput HComOutput
      (DynNetQ ℕ HComNetQ (RoutedNetQ 2 (OTInput (List Bool)) NQ))
      (HComNetR ⊕ RoutedNetR (OTOutput (List Bool)) NR) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (composeDyn (hComHybrid0Word cap) σ) A C Z κ z).eval =
      (exec (composeDyn (hComHybrid0 cap) σ) A C Z κ z).eval :=
  eval_exec_composeDyn_eq_of_represent (hComHybrid0Word cap) (hComHybrid0 cap) σ A C Z κ z
    HComHybridWordState.toAbstract
    (by simp only [hComHybrid0Word, hComHybrid0, ProbComp.eval_pure, PMF.pure_map]; rfl)
    fun q s => map_toAbstract_hComHybrid0Word_handle cap κ C s q

/-- **UC execution equivalence:** `hComProtocol0Word cap` and `hComProtocol0 cap` have the same UC
output distribution for every adversary, static corruption set, environment, security parameter, and
auxiliary input. -/
theorem eval_exec_hComProtocol0Word_eq (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 HComInput HComOutput
      (DynNetQ ℕ HComNetQ (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (HComNetR ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (hComProtocol0Word cap) A C Z κ z).eval = (exec (hComProtocol0 cap) A C Z κ z).eval :=
  eval_exec_composeDyn_hComHybrid0Word_eq cap _ A C Z κ z

/-- Every activation of `hComHybrid0Word cap` makes at most `8 * κ + 1` calls, as for
`hComHybrid0 cap`. -/
theorem hComHybrid0Word_polyBounded (cap : ℕ → ℕ) :
    (hComHybrid0Word cap).PolyBounded (8 * Polynomial.X + 1) := fun κ C =>
  ⟨OracleComp.IsCostBounded.pure _ _, fun q s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mp
      (map_toAbstract_hComHybrid0Word_handle cap κ C s q ▸
        (hComHybrid0_polyBounded cap κ C).2 q s.toAbstract)⟩

/-- `hComProtocol0Word cap` has the capacity-independent polynomial call budget `8 * X + 2` of
`hComProtocol0 cap`. -/
theorem hComProtocol0Word_polyBounded (cap : ℕ → ℕ) :
    (hComProtocol0Word cap).PolyBounded (8 * Polynomial.X + 2) :=
  (composeDyn_polyBounded (hComHybrid0Word_polyBounded cap)
      (fotFixedLen_polyBounded (hComOTLen cap))).mono fun κ => by
    simp

end Cslib.Crypto.Protocols.UC

end
