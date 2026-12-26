/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.FinFnLength
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-State Counterpart and Strict-PPT Certificate for `n`-Party `fsyncSig`

Certifies the `n`-party synchronous multi-signer PKI hybrid functionality `fsyncSig`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSig.lean`, the setup primitive for
dishonest-majority Dolev–Strong broadcast) as uniform strict PPT over arbitrary-length `List Bool`
message payloads (`#1212`).

## Why a word-state counterpart `fSyncSigWord` is required

`SyncSigState n (List Bool)` stores `delivered : ℕ → Fin n → Finset (SyncSigChain n (List Bool))`,
an arbitrary function from `ℕ`, so it is uncountable whenever `n ≥ 1` and admits no `WordCodec`
(`isEmpty_wordCodec_syncSigState`, `not_fsyncSig_isPPT`).

`SyncSigWordState n` replaces `delivered` with the previous round's split `(prevHonest,
prevInjected)`, where `prevHonest : Finset (SyncSigChain n (List Bool))` is stored once rather than
duplicated across all `n` recipients and
`prevInjected : Fin n → Finset (SyncSigChain n (List Bool))`
holds recipient-specific adversary injections. This achieves:

1. **Exact UC execution equivalence** (`exec_fSyncSigWord_eq`, `eval_exec_fSyncSigWord_eq`) with
   `fsyncSig n sender rounds (List Bool)` for every adversary, static corruption set, environment,
   security parameter, and auxiliary word.
2. **Additive encoded-state growth on `advanceRound`:** moving `outbox` into `prevHonest` (stored
   once) and `injected` into `prevInjected` (unframed last field) avoids multiplying outbox size by
   `n`, yielding `StepPolyBounded cert (n + 8) 1` (`fSyncSigWord_exists_stepPolyBounded`).
3. **Zero `ComputableInPolyTime.of_finite` or `Decoder.finite` on message payloads:** message sets
   and chain sets use `Turing.MultiTapeTM.encSortedFinset` and
   `Turing.MultiTapeTM.sortedFinsetDecoder`
   (`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/SortedFinset.lean`), round
   indices use binary `encNat`, and `Fin n` tables use `encFinFn` / `Decoder.finFn`. The only
   `ComputableInPolyTime.of_finite` use converts the static corruption set `C : Finset (Fin n)`
   from `IdealFunctionality.PPTCertificate.init`'s `encFinite (Finset (Fin n))` encoding into
   `encSortedFinset (encFinEnum (Fin n))`.

## Sharp reply-bound characterization

* **Universal-state `Machine.IsReplyBounded` fails for every `rounds : ℕ`** (including `0`) on both
  `fSyncSigWord` and `fsyncSig` (`not_isReplyBounded_fSyncSigWord`, `not_isReplyBounded_fsyncSig`),
  because `Machine.IsReplyBounded` quantifies over arbitrary states and `readInbox` echoes stored
  chains verbatim.
* **At `rounds = 0`, reachable replies are bounded by `5` bits** for every corruption set and every
  environment (`fSyncSigWord_replyCap_zero`), since every transition from `{ corrupt := C }` is a
  no-op.
* **At `rounds ≥ 1`, replies are unbounded even on reachable states**
  (`fSyncSigWord_exists_reachable_reply_gt`): for every `C : Finset (Fin n)` and every `B : ℕ`, a
  short sequence of `onInput`/`onBackdoor` transitions from `{ corrupt := C }` produces an encoded
  reply strictly longer than `B`.

## Scope and model boundary

Party count `n` is a fixed constant (`[NeZero n]`), and `rounds : ℕ` is fixed per instance.
All results live in this library's static-corruption, pull-based word-port UC model; no equivalence
with interactive Turing machine UC [Canetti2020] is claimed. Certifying the full Dolev–Strong
protocol and simulator over `syncSigPartyPort` / `syncSigBackPort` is unresolved scope.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSigWordState`,
  `Cslib.Crypto.Protocols.UC.SyncSigWordState.prevInbox`,
  `Cslib.Crypto.Protocols.UC.SyncSigWordState.canSendChain`,
  `Cslib.Crypto.Protocols.UC.SyncSigWordState.onInput`,
  `Cslib.Crypto.Protocols.UC.SyncSigWordState.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.fSyncSigWord`: split-previous-round word-state counterpart of
  `fsyncSig n sender rounds (List Bool)`.
* `Cslib.Crypto.Protocols.UC.SyncSigWordState.step`: single protocol-port transition helper.

## Main results

* `Cslib.Crypto.Protocols.UC.isEmpty_wordCodec_syncSigState`,
  `Cslib.Crypto.Protocols.UC.not_fsyncSig_isPPT`: `SyncSigState n (List Bool)` is uncountable and
  cannot directly carry a `WordCodec` or `IdealFunctionality.IsPPT` certificate.
* `Cslib.Crypto.Protocols.UC.exec_fSyncSigWord_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fSyncSigWord_eq`: exact UC execution equivalence between
  `fSyncSigWord` and `fsyncSig`.
* `Cslib.Crypto.Protocols.UC.fSyncSigWord_isPPT`: uniform strict-PPT certificate for `fSyncSigWord`
  over `(syncSigPartyPort n, syncSigBackPort n)`.
* `Cslib.Crypto.Protocols.UC.fSyncSigWord_exists_stepPolyBounded`: `fSyncSigWord` admits a
  `PPTCertificate` satisfying `StepPolyBounded cert (n + 8) 1`.
* `Cslib.Crypto.Protocols.UC.not_isReplyBounded_fSyncSigWord`,
  `Cslib.Crypto.Protocols.UC.not_isReplyBounded_fsyncSig`,
  `Cslib.Crypto.Protocols.UC.fSyncSigWord_replyCap_zero`,
  `Cslib.Crypto.Protocols.UC.fSyncSigWord_exists_reachable_reply_gt`: sharp reply-bound
  characterization.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Split-previous-round word state and `fSyncSigWord` -/

/-- Word-encodable state counterpart of `SyncSigState n (List Bool)`. Retains only the previous
round's delivered chains, split into the shared honest union `prevHonest` (stored once) and
recipient-specific adversary injections `prevInjected` so `advanceRound` has additive encoded-state
growth. -/
structure SyncSigWordState (n : ℕ) : Type where
  /-- Static corruption set, fixed at initialization. -/
  corrupt : Finset (Fin n)
  /-- Number of completed communication rounds (`0 .. rounds`). -/
  currentRound : ℕ := 0
  /-- Authentic messages signed so far by each honest party. -/
  signed : Fin n → Finset (List Bool) := fun _ => ∅
  /-- Whether each honest party has submitted its `currentRound` batch. -/
  ready : Fin n → Bool := fun _ => false
  /-- Valid chains broadcast by each honest party during `currentRound`. -/
  outbox : Fin n → Finset (SyncSigChain n (List Bool)) := fun _ => ∅
  /-- Valid chains injected by the rushing adversary to each recipient during `currentRound`. -/
  injected : Fin n → Finset (SyncSigChain n (List Bool)) := fun _ => ∅
  /-- Union of honest outboxes from round `currentRound - 1` (empty in round `0`). -/
  prevHonest : Finset (SyncSigChain n (List Bool)) := ∅
  /-- Recipient-specific adversary injections from round `currentRound - 1` (empty in round `0`). -/
  prevInjected : Fin n → Finset (SyncSigChain n (List Bool)) := fun _ => ∅

/-- Reconstructed previous-round delivered inbox for party `i`. -/
@[expose] def SyncSigWordState.prevInbox {n : ℕ} (s : SyncSigWordState n) (i : Fin n) :
    Finset (SyncSigChain n (List Bool)) :=
  s.prevHonest ∪ s.prevInjected i

/-- Honest sender/receipt provenance check matching `SyncSigState.canSendChain`. -/
@[expose] def SyncSigWordState.canSendChain {n : ℕ} (sender i : Fin n)
    (s : SyncSigWordState n) (ch : SyncSigChain n (List Bool)) : Bool :=
  if s.currentRound = 0 then
    decide (i = sender ∧ ch.signers = [sender])
  else
    decide (ch.signers.getLast? = some i ∧ i ∉ ch.signers.dropLast ∧
      { msg := ch.msg, signers := ch.signers.dropLast } ∈ s.prevInbox i)

/-- Pure party-port transition of `fSyncSigWord n sender rounds`. -/
@[expose] def SyncSigWordState.onInput {n : ℕ} (sender : Fin n) (rounds : ℕ) (i : Fin n)
    (x : SyncSigIn n (List Bool)) (s : SyncSigWordState n) :
    Option (SyncSigOut n (List Bool)) × SyncSigWordState n :=
  match x with
  | .readInbox =>
    let prev := if s.currentRound = 0 then ∅ else s.prevInbox i
    (some (.inbox s.currentRound prev), s)
  | .sendRound r chains =>
    if i ∉ s.corrupt ∧ r = s.currentRound ∧ s.currentRound < rounds ∧ s.ready i = false then
      let validChains := chains.filter fun ch => s.canSendChain sender i ch = true
      let signed' := Function.update s.signed i (validChains.image SyncSigChain.msg ∪ s.signed i)
      (some .ack,
        { s with
          signed := signed'
          ready := Function.update s.ready i true
          outbox := Function.update s.outbox i validChains })
    else (some .ack, s)

/-- Pure backdoor transition of `fSyncSigWord n sender rounds`. -/
@[expose] def SyncSigWordState.onBackdoor {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (q : SyncSigBackQ n (List Bool)) (s : SyncSigWordState n) :
    SyncSigBackR n (List Bool) × SyncSigWordState n :=
  match q with
  | .inspectParty i => (.partyView s.currentRound (s.ready i) (s.outbox i), s)
  | .inject recipient ch =>
    if s.corrupt.Nonempty ∧ s.currentRound < rounds ∧
        ch.isValid sender s.corrupt s.signed s.currentRound = true then
      (.injected true,
        { s with
          injected := Function.update s.injected recipient (insert ch (s.injected recipient)) })
    else (.injected false, s)
  | .advanceRound =>
    if s.currentRound < rounds ∧ ∀ i : Fin n, i ∉ s.corrupt → s.ready i = true then
      (.advanced true,
        { s with
          currentRound := s.currentRound + 1
          ready := fun _ => false
          outbox := fun _ => ∅
          injected := fun _ => ∅
          prevHonest := honestOutboxChains s.corrupt s.outbox
          prevInjected := s.injected })
    else (.advanced false, s)

/-- Single combined protocol-port transition of `SyncSigWordState`. -/
@[expose] def SyncSigWordState.step {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (s : SyncSigWordState n)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigBackQ n (List Bool)) :
    SyncSigWordState n :=
  match q with
  | .inl (i, x) => (s.onInput sender rounds i x).2
  | .inr bq => (s.onBackdoor sender rounds bq).2

/-- Word-state ideal functionality counterpart of `fsyncSig n sender rounds (List Bool)`. -/
@[expose] def fSyncSigWord (n : ℕ) (sender : Fin n) (rounds : ℕ) :
    IdealFunctionality n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) where
  State := SyncSigWordState n
  init _ C := pure { corrupt := C }
  onInput i x s := pure (s.onInput sender rounds i x)
  onBackdoor q s := pure (s.onBackdoor sender rounds q)

/-! ### Uncountability of `SyncSigState` -/

/-- `SyncSigState n (List Bool)` cannot carry a `WordCodec` when `n ≥ 1`, because its
`delivered : ℕ → Fin n → Finset (SyncSigChain n (List Bool))` field embeds `ℕ → Bool`. -/
theorem isEmpty_wordCodec_syncSigState (n : ℕ) [NeZero n] :
    IsEmpty (WordCodec (SyncSigState n (List Bool))) := by
  refine ⟨fun c => ?_⟩
  let embed : (ℕ → Bool) → SyncSigState n (List Bool) := fun f =>
    { corrupt := ∅, delivered := fun r _ => if f r then {⟨[], []⟩} else ∅ }
  let f : ℕ → Bool := fun k =>
    match Encodable.decode (α := List Bool) k with
    | none => true
    | some w => decide ((c.decode w).delivered k ⟨0, NeZero.pos n⟩ = ∅)
  let k := Encodable.encode (c.enc (embed f))
  have hf : f k = decide ((embed f).delivered k ⟨0, NeZero.pos n⟩ = ∅) := by
    simp only [f, k, Encodable.encodek, c.decode_enc]
  dsimp only [embed] at hf
  cases hfk : f k <;> simp [hfk, (Finset.singleton_nonempty _).ne_empty] at hf

/-- Consequently, `fsyncSig n sender rounds (List Bool)` admits no direct
`IdealFunctionality.IsPPT` certificate over any pair of word ports. -/
theorem not_fsyncSig_isPPT (n : ℕ) (sender : Fin n) (rounds : ℕ)
    (party : WordPort (Fin n × SyncSigIn n (List Bool)) (Option (SyncSigOut n (List Bool))))
    (back : WordPort (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))) :
    ¬ (fsyncSig n sender rounds (List Bool)).IsPPT party back := by
  have _ : NeZero n := ⟨Nat.ne_of_gt sender.pos⟩
  exact fun ⟨cert⟩ => (isEmpty_wordCodec_syncSigState n).false cert.stateCodec

/-! ### Exact UC execution equivalence with `fsyncSig` -/

private structure SyncSigPrevState (n : ℕ) : Type where
  corrupt : Finset (Fin n)
  currentRound : ℕ := 0
  signed : Fin n → Finset (List Bool) := fun _ => ∅
  ready : Fin n → Bool := fun _ => false
  outbox : Fin n → Finset (SyncSigChain n (List Bool)) := fun _ => ∅
  injected : Fin n → Finset (SyncSigChain n (List Bool)) := fun _ => ∅
  prevInbox : Fin n → Finset (SyncSigChain n (List Bool)) := fun _ => ∅

private def SyncSigPrevState.canSendChain {n : ℕ} (sender i : Fin n)
    (s : SyncSigPrevState n) (ch : SyncSigChain n (List Bool)) : Bool :=
  if s.currentRound = 0 then
    decide (i = sender ∧ ch.signers = [sender])
  else
    decide (ch.signers.getLast? = some i ∧ i ∉ ch.signers.dropLast ∧
      { msg := ch.msg, signers := ch.signers.dropLast } ∈ s.prevInbox i)

private def SyncSigPrevState.onInput {n : ℕ} (sender : Fin n) (rounds : ℕ) (i : Fin n)
    (x : SyncSigIn n (List Bool)) (s : SyncSigPrevState n) :
    Option (SyncSigOut n (List Bool)) × SyncSigPrevState n :=
  match x with
  | .readInbox =>
    (some (.inbox s.currentRound (if s.currentRound = 0 then ∅ else s.prevInbox i)), s)
  | .sendRound r chains =>
    if i ∉ s.corrupt ∧ r = s.currentRound ∧ s.currentRound < rounds ∧ s.ready i = false then
      let validChains := chains.filter fun ch => s.canSendChain sender i ch = true
      (some .ack,
        { s with
          signed := Function.update s.signed i (validChains.image SyncSigChain.msg ∪ s.signed i)
          ready := Function.update s.ready i true
          outbox := Function.update s.outbox i validChains })
    else (some .ack, s)

private def SyncSigPrevState.onBackdoor {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (q : SyncSigBackQ n (List Bool)) (s : SyncSigPrevState n) :
    SyncSigBackR n (List Bool) × SyncSigPrevState n :=
  match q with
  | .inspectParty i => (.partyView s.currentRound (s.ready i) (s.outbox i), s)
  | .inject recipient ch =>
    if s.corrupt.Nonempty ∧ s.currentRound < rounds ∧
        ch.isValid sender s.corrupt s.signed s.currentRound = true then
      (.injected true,
        { s with
          injected := Function.update s.injected recipient (insert ch (s.injected recipient)) })
    else (.injected false, s)
  | .advanceRound =>
    if s.currentRound < rounds ∧ ∀ i : Fin n, i ∉ s.corrupt → s.ready i = true then
      (.advanced true,
        { s with
          currentRound := s.currentRound + 1
          ready := fun _ => false
          outbox := fun _ => ∅
          injected := fun _ => ∅
          prevInbox := fun j => honestOutboxChains s.corrupt s.outbox ∪ s.injected j })
    else (.advanced false, s)

private def fSyncSigPrev (n : ℕ) (sender : Fin n) (rounds : ℕ) :
    IdealFunctionality n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) where
  State := SyncSigPrevState n
  init _ C := pure { corrupt := C }
  onInput i x s := pure (s.onInput sender rounds i x)
  onBackdoor q s := pure (s.onBackdoor sender rounds q)

private def wordToPrev {n : ℕ} (s : SyncSigWordState n) : SyncSigPrevState n where
  corrupt := s.corrupt
  currentRound := s.currentRound
  signed := s.signed
  ready := s.ready
  outbox := s.outbox
  injected := s.injected
  prevInbox := fun j => s.prevHonest ∪ s.prevInjected j

private def sigToPrev {n : ℕ} (s : SyncSigState n (List Bool)) : SyncSigPrevState n where
  corrupt := s.corrupt
  currentRound := s.currentRound
  signed := s.signed
  ready := s.ready
  outbox := s.outbox
  injected := s.injected
  prevInbox := if s.currentRound = 0 then fun _ => ∅ else s.delivered (s.currentRound - 1)

private theorem wordToPrev_exec {n : ℕ} {AdvQ AdvR : Type} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fSyncSigWord n sender rounds).toProtocol A C Z κ z =
      exec (fSyncSigPrev n sender rounds).toProtocol A C Z κ z := by
  refine exec_eq_of_protocol_map_state _ _ A C Z κ z wordToPrev
    (by simp [IdealFunctionality.toProtocol, fSyncSigWord, fSyncSigPrev, wordToPrev]) fun q s => ?_
  change SyncSigWordState n at s
  rcases q with ⟨i, x⟩ | bq <;>
    simp only [IdealFunctionality.toProtocol, fSyncSigWord, fSyncSigPrev, StateT.run,
      ProbOracleComp.sample_pure, map_pure]
  · cases x <;> dsimp only [SyncSigWordState.onInput, SyncSigPrevState.onInput, wordToPrev]
    · rfl
    · split_ifs <;> rfl
  · cases bq <;> dsimp only [SyncSigWordState.onBackdoor, SyncSigPrevState.onBackdoor, wordToPrev]
    · rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl

private theorem sigToPrev_exec {n : ℕ} {AdvQ AdvR : Type} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fsyncSig n sender rounds (List Bool)).toProtocol A C Z κ z =
      exec (fSyncSigPrev n sender rounds).toProtocol A C Z κ z := by
  refine exec_eq_of_protocol_map_state _ _ A C Z κ z sigToPrev
    (by simp [IdealFunctionality.toProtocol, fsyncSig, fSyncSigPrev, sigToPrev]) fun q s => ?_
  change SyncSigState n (List Bool) at s
  rcases q with ⟨i, x⟩ | bq <;>
    simp only [IdealFunctionality.toProtocol, fsyncSig, fSyncSigPrev, StateT.run,
      ProbOracleComp.sample_pure, map_pure]
  · cases x with
    | readInbox =>
      dsimp only [SyncSigState.onInput, SyncSigPrevState.onInput, sigToPrev, Prod.map_apply, id_eq]
      split_ifs with hr0 <;> simp [hr0]
    | sendRound r chains =>
      have hcan : ∀ ch, (sigToPrev s).canSendChain sender i ch = s.canSendChain sender i ch := by
        intro ch
        dsimp only [SyncSigPrevState.canSendChain, SyncSigState.canSendChain, sigToPrev]
        by_cases hr0 : s.currentRound = 0
        · simp [hr0]
        · simp [hr0]
      dsimp only [SyncSigState.onInput, SyncSigPrevState.onInput]
      simp only [hcan]
      by_cases hc : i ∉ s.corrupt ∧ r = s.currentRound ∧ s.currentRound < rounds ∧ s.ready i = false
      · obtain ⟨h1, h2, h3, h4⟩ := hc
        simp only [sigToPrev, h1, h2, h3, h4, not_false_eq_true, and_self, ↓reduceIte,
          Prod.map_apply, id_eq]
      · simp only [sigToPrev, hc, ↓reduceIte, Prod.map_apply, id_eq]
  · cases bq with
    | inspectParty i => rfl
    | inject recipient ch =>
      by_cases hc : s.corrupt.Nonempty ∧ s.currentRound < rounds ∧
          ch.isValid sender s.corrupt s.signed s.currentRound = true
      · simp [SyncSigState.onBackdoor, SyncSigPrevState.onBackdoor, sigToPrev, hc.1, hc.2.1, hc.2.2]
      · simp [SyncSigState.onBackdoor, SyncSigPrevState.onBackdoor, sigToPrev, hc]
    | advanceRound =>
      by_cases hc : s.currentRound < rounds ∧ ∀ i : Fin n, i ∉ s.corrupt → s.ready i = true
      · have htrue : (s.currentRound < rounds ∧ ∀ i : Fin n, i ∉ s.corrupt → s.ready i = true) ↔
            True := iff_true_intro hc
        dsimp only [SyncSigState.onBackdoor, SyncSigPrevState.onBackdoor]
        simp only [sigToPrev, htrue, ↓reduceIte, Prod.map_apply, id_eq, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.add_sub_cancel, Function.update_self]
      · simp [SyncSigState.onBackdoor, SyncSigPrevState.onBackdoor, sigToPrev, hc]

/-- Exact program-level UC execution equivalence between `fSyncSigWord` and `fsyncSig` over
`List Bool` payloads for every adversary, static corruption set, environment, security parameter,
and auxiliary word. -/
theorem exec_fSyncSigWord_eq {n : ℕ} {AdvQ AdvR : Type} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fSyncSigWord n sender rounds).toProtocol A C Z κ z =
      exec (fsyncSig n sender rounds (List Bool)).toProtocol A C Z κ z :=
  (wordToPrev_exec sender rounds A C Z κ z).trans (sigToPrev_exec sender rounds A C Z κ z).symm

/-- Exact PMF-level UC execution equivalence between `fSyncSigWord` and `fsyncSig` over
`List Bool` payloads. -/
theorem eval_exec_fSyncSigWord_eq {n : ℕ} {AdvQ AdvR : Type} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fSyncSigWord n sender rounds).toProtocol A C Z κ z).eval =
      (exec (fsyncSig n sender rounds (List Bool)).toProtocol A C Z κ z).eval :=
  congrArg ProbComp.eval (exec_fSyncSigWord_eq sender rounds A C Z κ z)

/-! ### Private state codec and encoded-length bounds -/

private dec_structure encSyncSigWordState syncSigWordStateDecoder (m : ℕ) :
    SyncSigWordState (m + 1) where
  corrupt : (sortedFinsetDecoder (WordPort.finDecoder (m + 1))),
  currentRound : Decoder.nat,
  signed : (Decoder.finFn (m + 1) (sortedFinsetDecoder Decoder.bits)),
  ready : (Decoder.finFn (m + 1) Decoder.bool),
  outbox : (Decoder.finFn (m + 1) (sortedFinsetDecoder (syncSigChainDecoder (m + 1)))),
  injected : (Decoder.finFn (m + 1) (sortedFinsetDecoder (syncSigChainDecoder (m + 1)))),
  prevHonest : (sortedFinsetDecoder (syncSigChainDecoder (m + 1))),
  prevInjected : (Decoder.finFn (m + 1) (sortedFinsetDecoder (syncSigChainDecoder (m + 1))))

private theorem length_encWordState {m : ℕ} (s : SyncSigWordState (m + 1)) :
    (encSyncSigWordState m s).length =
      2 * (encSortedFinset (encFinEnum (Fin (m + 1))) s.corrupt).length +
      2 * (encNat s.currentRound).length +
      2 * (encFinFn (m + 1) (encSortedFinset encBits) s.signed).length +
      2 * (encFinFn (m + 1) encBool s.ready).length +
      2 * (encFinFn (m + 1) (encChainSet (m + 1)) s.outbox).length +
      2 * (encFinFn (m + 1) (encChainSet (m + 1)) s.injected).length +
      2 * (encChainSet (m + 1) s.prevHonest).length +
      (encFinFn (m + 1) (encChainSet (m + 1)) s.prevInjected).length + 7 := by
  enc_len [encSyncSigWordState_apply, encSyncSigWordStateFields, encChainSet]

private theorem length_honestOutbox_le {n : ℕ} (C : Finset (Fin n))
    (outbox : Fin n → Finset (SyncSigChain n (List Bool))) :
    2 * (encChainSet n (honestOutboxChains C outbox)).length + n ≤
      (encFinFn n (encChainSet n) outbox).length := by
  have hbi := length_encSortedFinset_biUnion_le (encSyncSigChain n)
    (Finset.univ.filter fun p => p ∉ C) outbox
  have hsub : ∑ p ∈ Finset.univ.filter (fun p => p ∉ C), (encChainSet n (outbox p)).length ≤
      ∑ p : Fin n, (encChainSet n (outbox p)).length :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [length_encFinFn, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hbi.trans hsub)) n

private theorem length_stepInput_le {m : ℕ} (sender : Fin (m + 1)) (rounds : ℕ)
    (q : Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) (s : SyncSigWordState (m + 1)) :
    ((syncSigPartyPort (m + 1)).reply (s.onInput sender rounds q.1 q.2).1).length ≤
        (encSyncSigWordState m s).length + 3 ∧
      (encSyncSigWordState m (s.onInput sender rounds q.1 q.2).2).length ≤
        (encSyncSigWordState m s).length + 8 * ((syncSigPartyPort (m + 1)).query q).length := by
  rcases q with ⟨i, x⟩
  cases x with
  | readInbox =>
    refine ⟨?_, Nat.le_add_right _ _⟩
    dsimp only [SyncSigWordState.onInput]
    rw [length_syncSigPartyPort_reply, length_encWordState]
    dsimp only [encChainSet]
    split_ifs
    · simp only [length_encSortedFinset_empty]
      omega
    · have hu := length_encSortedFinset_union_le (encSyncSigChain (m + 1))
        s.prevHonest (s.prevInjected i)
      have hi := length_encFinFn_entry_le (encChainSet (m + 1)) s.prevInjected i
      dsimp only [SyncSigWordState.prevInbox, encChainSet] at hi ⊢
      omega
  | sendRound r chains =>
    dsimp only [SyncSigWordState.onInput]
    split_ifs with hc
    · set vc := chains.filter fun ch => s.canSendChain sender i ch = true
      have hvc : (encChainSet (m + 1) vc).length ≤ (encChainSet (m + 1) chains).length :=
        length_encSortedFinset_subset _ (Finset.filter_subset _ _)
      have himg : (encSortedFinset encBits (vc.image SyncSigChain.msg)).length ≤
          (encChainSet (m + 1) vc).length :=
        length_encSortedFinset_image_le _ _ (fun ch => by
          rw [encBits_apply, length_encSyncSigChain]
          omega) vc
      have hsig := length_encFinFn_update_le (encSortedFinset encBits) s.signed i
        (vc.image SyncSigChain.msg ∪ s.signed i) (growth := (encChainSet (m + 1) chains).length)
        ((length_encSortedFinset_union_le _ _ _).trans (by omega))
      have hout := length_encFinFn_update_le (encChainSet (m + 1)) s.outbox i vc
        (growth := (encChainSet (m + 1) chains).length) (hvc.trans (Nat.le_add_left _ _))
      have hq := length_syncSigPartyPort_query_sendRound_le i r chains
      rw [length_syncSigPartyPort_reply, length_encWordState, length_encWordState]
      dsimp only
      rw [length_encFinFn_of_forall (m + 1) encBool _ (k := 1) (fun _ => rfl),
        length_encFinFn_of_forall (m + 1) encBool _ (k := 1) (fun _ => rfl)]
      omega
    · rw [length_syncSigPartyPort_reply]
      exact ⟨by
        dsimp only
        omega, Nat.le_add_right _ _⟩

private theorem length_stepBackdoor_le {m : ℕ} (sender : Fin (m + 1)) (rounds : ℕ)
    (q : SyncSigBackQ (m + 1) (List Bool)) (s : SyncSigWordState (m + 1)) :
    ((syncSigBackPort (m + 1)).reply (s.onBackdoor sender rounds q).1).length ≤
        (encSyncSigWordState m s).length + 5 ∧
      (encSyncSigWordState m (s.onBackdoor sender rounds q).2).length ≤
        (encSyncSigWordState m s).length +
          8 * ((syncSigBackPort (m + 1)).query q).length + (m + 5) := by
  cases q with
  | inspectParty i =>
    refine ⟨?_, Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)⟩
    dsimp only [SyncSigWordState.onBackdoor]
    rw [length_syncSigBackPort_reply, length_encWordState]
    dsimp only
    have hi := length_encFinFn_entry_le (encChainSet (m + 1)) s.outbox i
    omega
  | inject recipient ch =>
    dsimp only [SyncSigWordState.onBackdoor]
    split_ifs
    · have hinj := length_encFinFn_update_le (encChainSet (m + 1)) s.injected recipient
        (insert ch (s.injected recipient)) (growth := 2 * (encSyncSigChain (m + 1) ch).length + 1)
        (length_encSortedFinset_insert_le _ _ _)
      have hq := length_syncSigBackPort_query_inject_le recipient ch
      rw [length_syncSigBackPort_reply, length_encWordState, length_encWordState]
      dsimp only
      omega
    · rw [length_syncSigBackPort_reply]
      exact ⟨by
        dsimp only
        omega, Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)⟩
  | advanceRound =>
    dsimp only [SyncSigWordState.onBackdoor]
    split_ifs
    · have hr := length_encNat_add_le s.currentRound 1
      have hh := length_honestOutbox_le s.corrupt s.outbox
      have hj : m + 1 ≤ (encFinFn (m + 1) (encChainSet (m + 1)) s.injected).length := by
        rw [length_encFinFn]
        exact (by simp : m + 1 = ∑ _i : Fin (m + 1), 1).trans_le
          (Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _)
      rw [length_syncSigBackPort_reply, length_encWordState, length_encWordState]
      dsimp only
      rw [length_encFinFn_of_forall (m + 1) encBool _ (k := 1) (fun _ => rfl),
        length_encFinFn_of_forall (m + 1) encBool _ (k := 1) (fun _ => rfl),
        length_encFinFn_of_forall (m + 1) (encChainSet (m + 1)) (fun _ => ∅)
          (fun _ => length_encSortedFinset_empty _)]
      omega
    · rw [length_syncSigBackPort_reply]
      exact ⟨by
        dsimp only
        omega, Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)⟩

/-! ### Polynomial-time transitions -/

@[local fun_prop] private theorem computable_chain_msg {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {ch : γ → SyncSigChain n (List Bool)}
    (h : ComputableInPolyTime ch eg (encSyncSigChain n)) :
    ComputableInPolyTime (fun x => (ch x).msg) eg encBits :=
  (ComputableInPolyTime.fst encBits (encList (encFinEnum (Fin n)))).comp (h.of_enc_eq fun _ => rfl)

@[local fun_prop] private theorem computable_chain_signers {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {ch : γ → SyncSigChain n (List Bool)}
    (h : ComputableInPolyTime ch eg (encSyncSigChain n)) :
    ComputableInPolyTime (fun x => (ch x).signers) eg (encList (encFinEnum (Fin n))) :=
  (ComputableInPolyTime.snd encBits (encList (encFinEnum (Fin n)))).comp (h.of_enc_eq fun _ => rfl)

@[local fun_prop] private theorem computable_chain_mk {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {msg : γ → List Bool} {sigs : γ → List (Fin n)}
    (hm : ComputableInPolyTime msg eg encBits)
    (hs : ComputableInPolyTime sigs eg (encList (encFinEnum (Fin n)))) :
    ComputableInPolyTime (fun x => (⟨msg x, sigs x⟩ : SyncSigChain n (List Bool)))
      eg (encSyncSigChain n) :=
  (hm.prod hs).of_enc_eq fun _ => rfl

private abbrev PartyArg (m : ℕ) : Type :=
  (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) × SyncSigWordState (m + 1)

private abbrev BackArg (m : ℕ) : Type :=
  SyncSigBackQ (m + 1) (List Bool) × SyncSigWordState (m + 1)

private abbrev encBackArg (m : ℕ) : BackArg m ↪ List Bool :=
  encProd (syncSigBackPort (m + 1)).query (encSyncSigWordState m)

private abbrev encBackRes (m : ℕ) :
    SyncSigBackR (m + 1) (List Bool) × SyncSigWordState (m + 1) ↪ List Bool :=
  encProd (syncSigBackPort (m + 1)).reply (encSyncSigWordState m)

@[local fun_prop] private theorem computable_state_ready {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → SyncSigWordState (m + 1)} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encSyncSigWordState m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).ready (i x)) eg encBool :=
  .finFn_apply' (by realize_ppt) hi

@[local fun_prop] private theorem computable_state_signed {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → SyncSigWordState (m + 1)} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encSyncSigWordState m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).signed (i x)) eg (encSortedFinset encBits) :=
  .finFn_apply' (by realize_ppt) hi

private theorem computable_canSendChain {m : ℕ} (sender : Fin (m + 1)) :
    ComputableInPolyTime
      (fun p : (SyncSigWordState (m + 1) × Fin (m + 1)) × SyncSigChain (m + 1) (List Bool) =>
        p.1.1.canSendChain sender p.1.2 p.2)
      (encProd (encProd (encSyncSigWordState m) (encFinEnum (Fin (m + 1))))
        (encSyncSigChain (m + 1))) encBool := by
  let E := encProd (encProd (encSyncSigWordState m) (encFinEnum (Fin (m + 1))))
    (encSyncSigChain (m + 1))
  have _ : ComputableInPolyTime
      (fun p : (SyncSigWordState (m + 1) × Fin (m + 1)) × SyncSigChain (m + 1) (List Bool) =>
        p.1.1.prevInjected p.1.2) E (encChainSet (m + 1)) :=
    .finFn_apply' (by realize_ppt) (by realize_ppt)
  have h : ComputableInPolyTime
      (fun p : (SyncSigWordState (m + 1) × Fin (m + 1)) × SyncSigChain (m + 1) (List Bool) =>
        if p.1.1.currentRound = 0 then decide (p.1.2 = sender ∧ p.2.signers = [sender])
        else
          let dl := p.2.signers.reverse.tail.reverse
          decide (p.2.signers.reverse.head? = some p.1.2 ∧ p.1.2 ∉ dl ∧
            { msg := p.2.msg, signers := dl } ∈ p.1.1.prevHonest ∪ p.1.1.prevInjected p.1.2))
      E encBool := by realize_ppt
  refine h.of_enc_eq fun ⟨⟨s, i⟩, ch⟩ => congrArg encBool ?_
  by_cases hr : s.currentRound = 0 <;>
    simp [SyncSigWordState.canSendChain, SyncSigWordState.prevInbox, hr, List.head?_reverse,
      List.tail_reverse, List.reverse_reverse]

private theorem computable_isValid {m : ℕ} (sender : Fin (m + 1)) :
    ComputableInPolyTime
      (fun p : SyncSigWordState (m + 1) × SyncSigChain (m + 1) (List Bool) =>
        p.2.isValid sender p.1.corrupt p.1.signed p.1.currentRound)
      (encProd (encSyncSigWordState m) (encSyncSigChain (m + 1))) encBool := by
  let E := encProd (encSyncSigWordState m) (encSyncSigChain (m + 1))
  have _ := ComputableInPolyTime.decide_nodup (encIn := E)
    (list := fun p : SyncSigWordState (m + 1) × SyncSigChain (m + 1) (List Bool) => p.2.signers)
    (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun p : SyncSigWordState (m + 1) × SyncSigChain (m + 1) (List Bool) => p.2.signers.length)
      E encNat := ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun p : SyncSigWordState (m + 1) × SyncSigChain (m + 1) (List Bool) =>
        p.2.signers.all fun q => decide (q ∈ p.1.corrupt) || decide (p.2.msg ∈ p.1.signed q))
      E encBool :=
    ComputableInPolyTime.allWith
      (test := fun z : (SyncSigWordState (m + 1) × SyncSigChain (m + 1) (List Bool)) ×
        Fin (m + 1) => decide (z.2 ∈ z.1.1.corrupt) || decide (z.1.2.msg ∈ z.1.1.signed z.2))
      (by realize_ppt) .id' (by realize_ppt)
  realize_ppt [SyncSigChain.isValid]

private theorem computable_honestOutbox {m : ℕ} :
    ComputableInPolyTime
      (fun s : SyncSigWordState (m + 1) => honestOutboxChains s.corrupt s.outbox)
      (encSyncSigWordState m) (encChainSet (m + 1)) := by
  have hflat : ComputableInPolyTime
      (fun s : SyncSigWordState (m + 1) => (List.finRange (m + 1)).flatMap fun p =>
        if p ∈ s.corrupt then [] else sortedFinsetList (encSyncSigChain (m + 1)) (s.outbox p))
      (encSyncSigWordState m) (encList (encSyncSigChain (m + 1))) :=
    .flatMapConst (List.finRange (m + 1)) fun _ _ => by realize_ppt
  refine (computable_sortedFinset_ofList hflat).of_enc_eq fun s =>
    congrArg (encChainSet (m + 1)) (Finset.ext fun _ => ?_)
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
    mem_honestOutboxChains_iff]
  exact exists_congr fun p => by by_cases hpc : p ∈ s.corrupt <;> simp [hpc]

private theorem computable_sendBranch {m : ℕ} (sender : Fin (m + 1)) (rounds : ℕ) :
    ComputableInPolyTime
      (fun q : PartyArg m × (ℕ × Finset (SyncSigChain (m + 1) (List Bool))) =>
        q.1.2.onInput sender rounds q.1.1.1 (.sendRound q.2.1 q.2.2))
      (encProd (encProd (syncSigPartyPort (m + 1)).query (encSyncSigWordState m))
        (encProd encNat (encChainSet (m + 1))))
      (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigWordState m)) := by
  let E := encProd (encProd (syncSigPartyPort (m + 1)).query (encSyncSigWordState m))
    (encProd encNat (encChainSet (m + 1)))
  have hvc : ComputableInPolyTime
      (fun q : PartyArg m × (ℕ × Finset (SyncSigChain (m + 1) (List Bool))) =>
        q.2.2.filter fun ch => q.1.2.canSendChain sender q.1.1.1 ch = true)
      E (encChainSet (m + 1)) :=
    computable_sortedFinset_filter
      ((ComputableInPolyTime.snd _ (encProd encNat (encChainSet (m + 1)))).snd')
      ((computable_canSendChain sender).comp (by realize_ppt : ComputableInPolyTime
        (fun p : (PartyArg m × (ℕ × Finset (SyncSigChain (m + 1) (List Bool)))) ×
            SyncSigChain (m + 1) (List Bool) => ((p.1.1.2, p.1.1.1.1), p.2))
        (encProd E (encSyncSigChain (m + 1))) _))
  have _ : ComputableInPolyTime
      (fun q : PartyArg m × (ℕ × Finset (SyncSigChain (m + 1) (List Bool))) =>
        (q.2.2.filter fun ch => q.1.2.canSendChain sender q.1.1.1 ch = true).image
          SyncSigChain.msg) E (encSortedFinset encBits) :=
    computable_sortedFinset_image hvc (by realize_ppt)
  realize_ppt [SyncSigWordState.onInput]

private theorem computable_stepInput {m : ℕ} (sender : Fin (m + 1)) (rounds : ℕ) :
    ComputableInPolyTime
      (fun p : PartyArg m => p.2.onInput sender rounds p.1.1 p.1.2)
      (encProd (syncSigPartyPort (m + 1)).query (encSyncSigWordState m))
      (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigWordState m)) := by
  let E := encProd (syncSigPartyPort (m + 1)).query (encSyncSigWordState m)
  have heq : ComputableInPolyTime (syncSigInEquiv (m + 1)) (syncSigInPort (m + 1)).query
      (encSilentOption (encProd encNat (encChainSet (m + 1)))) := .of_eq fun _ => rfl
  have _ : ComputableInPolyTime (syncSigOutEquiv (m + 1)).symm
      (encSilentOption (encProd encNat (encChainSet (m + 1))))
      (syncSigInPort (m + 1)).reply := .of_eq fun _ => by simp [syncSigInPort]
  have hread : ComputableInPolyTime
      (fun p : PartyArg m => (some ((syncSigOutEquiv (m + 1)).symm (some (p.2.currentRound,
        if p.2.currentRound = 0 then ∅ else p.2.prevHonest ∪ p.2.prevInjected p.1.1))), p.2))
      E (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigWordState m)) := by
    have _ : ComputableInPolyTime (fun p : PartyArg m => p.2.prevInjected p.1.1) E
        (encChainSet (m + 1)) := .finFn_apply' (by realize_ppt) (by realize_ppt)
    realize_ppt
  have hkey := heq.comp ((ComputableInPolyTime.fst (syncSigPartyPort (m + 1)).query
    (encSyncSigWordState m)).snd')
  have helim := hkey.optionElimWithInput
    (body := fun p rc => p.2.onInput sender rounds p.1.1 (.sendRound rc.1 rc.2))
    hread (computable_sendBranch sender rounds)
  exact helim.of_enc_eq fun ⟨⟨_, x⟩, _⟩ => by cases x <;> rfl

private theorem computable_advBranch {m : ℕ} (rounds : ℕ) :
    ComputableInPolyTime
      (fun p : BackArg m =>
        let s := p.2
        if decide (s.currentRound < rounds) &&
            (List.finRange (m + 1)).all fun i => decide (i ∈ s.corrupt) || s.ready i then
          (.advanced true, { s with
            currentRound := s.currentRound + 1, ready := fun _ => false, outbox := fun _ => ∅,
            injected := fun _ => ∅, prevHonest := honestOutboxChains s.corrupt s.outbox,
            prevInjected := s.injected })
        else (.advanced false, s))
      (encBackArg m) (encBackRes m) := by
  have _ := computable_honestOutbox (m := m)
  have _ : ComputableInPolyTime
      (fun s : SyncSigWordState (m + 1) =>
        (List.finRange (m + 1)).all fun i => decide (i ∈ s.corrupt) || s.ready i)
      (encSyncSigWordState m) encBool :=
    ComputableInPolyTime.allWith
      (test := fun z : SyncSigWordState (m + 1) × Fin (m + 1) =>
        decide (z.2 ∈ z.1.corrupt) || z.1.ready z.2) (by realize_ppt) .id' (.const _)
  realize_ppt

private theorem computable_inspectBranch {m : ℕ} (sender : Fin (m + 1)) (rounds : ℕ) :
    ComputableInPolyTime
      (fun q : BackArg m × Fin (m + 1) => q.1.2.onBackdoor sender rounds (.inspectParty q.2))
      (encProd (encBackArg m) (encFinEnum (Fin (m + 1)))) (encBackRes m) := by
  have _ : ComputableInPolyTime (syncSigBackREquiv (m + 1)).symm
      (encSum (encProd encNat (encProd encBool (encChainSet (m + 1)))) (encSum encBool encBool))
      (syncSigBackPort (m + 1)).reply := .of_eq fun _ => by simp [syncSigBackPort, encChainSet]
  have _ : ComputableInPolyTime (fun q : BackArg m × Fin (m + 1) => q.1.2.outbox q.2)
      (encProd (encBackArg m) (encFinEnum (Fin (m + 1)))) (encChainSet (m + 1)) :=
    .finFn_apply' (by realize_ppt) (by realize_ppt)
  exact (show ComputableInPolyTime (fun q : BackArg m × Fin (m + 1) =>
      ((syncSigBackREquiv (m + 1)).symm (.inl (q.1.2.currentRound, q.1.2.ready q.2,
        q.1.2.outbox q.2)), q.1.2))
    (encProd (encBackArg m) (encFinEnum (Fin (m + 1)))) (encBackRes m) by realize_ppt).of_enc_eq
      fun _ => rfl

private theorem computable_injectBranch {m : ℕ} (sender : Fin (m + 1)) (rounds : ℕ) :
    ComputableInPolyTime
      (fun q : BackArg m × (Fin (m + 1) × SyncSigChain (m + 1) (List Bool)) =>
        q.1.2.onBackdoor sender rounds (.inject q.2.1 q.2.2))
      (encProd (encBackArg m) (encProd (encFinEnum (Fin (m + 1))) (encSyncSigChain (m + 1))))
      (encBackRes m) := by
  have _ := computable_isValid sender
  have _ : ComputableInPolyTime (fun s : SyncSigWordState (m + 1) => decide s.corrupt.Nonempty)
      (encSyncSigWordState m) encBool :=
    (show ComputableInPolyTime (fun s : SyncSigWordState (m + 1) =>
        !(sortedFinsetList (encFinEnum (Fin (m + 1))) s.corrupt).isEmpty)
        (encSyncSigWordState m) encBool by realize_ppt).of_enc_eq fun _ => congrArg encBool <| by
      rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
        decide_eq_true_iff, Finset.Nonempty]
      simp only [mem_sortedFinsetList]
  have _ : ComputableInPolyTime
      (fun q : BackArg m × (Fin (m + 1) × SyncSigChain (m + 1) (List Bool)) => q.1.2.injected q.2.1)
      (encProd (encBackArg m) (encProd (encFinEnum (Fin (m + 1))) (encSyncSigChain (m + 1))))
      (encChainSet (m + 1)) := .finFn_apply' (by realize_ppt) (by realize_ppt)
  realize_ppt [SyncSigWordState.onBackdoor]

private theorem computable_stepBackdoor {m : ℕ} (sender : Fin (m + 1)) (rounds : ℕ) :
    ComputableInPolyTime (fun p : BackArg m => p.2.onBackdoor sender rounds p.1)
      (encBackArg m) (encBackRes m) := by
  let inspect (p : BackArg m) (i : Fin (m + 1)) := p.2.onBackdoor sender rounds (.inspectParty i)
  let inject (p : BackArg m) (ic : Fin (m + 1) × SyncSigChain (m + 1) (List Bool)) :=
    p.2.onBackdoor sender rounds (.inject ic.1 ic.2)
  have heq : ComputableInPolyTime (syncSigBackQEquiv (m + 1)) (syncSigBackPort (m + 1)).query
      (encSilentOption (encSum (encFinEnum (Fin (m + 1)))
        (encProd (encFinEnum (Fin (m + 1))) (encSyncSigChain (m + 1))))) := .of_eq fun _ => rfl
  have hbody := ComputableInPolyTime.sumElimSnd (left := inspect) (right := inject)
    (computable_inspectBranch sender rounds) (computable_injectBranch sender rounds)
  have helim := (heq.comp (ComputableInPolyTime.fst _ (encSyncSigWordState m))).optionElimWithInput
    (body := fun p u => u.elim (inspect p) (inject p)) (computable_advBranch rounds) hbody
  refine helim.of_enc_eq fun ⟨q, s⟩ => congrArg _ ?_
  cases q with
  | inspectParty _ | inject _ _ => rfl
  | advanceRound =>
    have hiff : (decide (s.currentRound < rounds) &&
        (List.finRange (m + 1)).all fun i => decide (i ∈ s.corrupt) || s.ready i) = true ↔
        s.currentRound < rounds ∧ ∀ i : Fin (m + 1), i ∉ s.corrupt → s.ready i = true := by
      simp [or_iff_not_imp_left]
    simp only [Function.comp_def, syncSigBackQEquiv, Equiv.coe_fn_mk, Option.elim,
      SyncSigWordState.onBackdoor, hiff]

/-! ### Uniform strict-PPT certificate and `StepPolyBounded` -/

private noncomputable def fSyncSigWordCert {m : ℕ} (sender : Fin (m + 1)) (rounds : ℕ) :
    (fSyncSigWord (m + 1) sender rounds).PPTCertificate
      (syncSigPartyPort (m + 1)) (syncSigBackPort (m + 1)) :=
  let dec := syncSigWordStateDecoder m
  have hC : ComputableInPolyTime (id : Finset (Fin (m + 1)) → Finset (Fin (m + 1)))
      (encFinite (Finset (Fin (m + 1)))) (encSortedFinset (encFinEnum (Fin (m + 1)))) :=
    .of_finite _
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin (m + 1)) => ({ corrupt := p.2 } : SyncSigWordState (m + 1)))
      (encProd encUnary (encFinite (Finset (Fin (m + 1))))) (encSyncSigWordState m) := by
    realize_ppt
  { stateCodec := WordCodec.ofDecoder dec
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      simp only [fSyncSigWord, map_pure]
      rfl
    onInput := IdealFunctionality.wordStep_isPPTOn dec _ _ (fun _ _ => rfl)
      (computable_stepInput sender rounds)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn dec _ _ (fun _ _ => rfl)
      (computable_stepBackdoor sender rounds)
    normalize := dec.computableInPolyTime.encoding_comp
    growth := fun req =>
      8 * (((syncSigPartyPort (m + 1)).query
            ((syncSigPartyPort (m + 1)).queryDecoder.decode req)).length +
          ((syncSigBackPort (m + 1)).query
            ((syncSigBackPort (m + 1)).queryDecoder.decode req)).length) + (m + 5)
    growth_poly := ((PolyBounded.const 8).mul
      ((syncSigPartyPort (m + 1)).queryDecoder.computableInPolyTime.polyBounded_length.add
        (syncSigBackPort (m + 1)).queryDecoder.computableInPolyTime.polyBounded_length)).add
      (.const (m + 5))
    preserve_onInput := fun req s res hres => by
      simp only [fSyncSigWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
      exact (length_stepInput_le sender rounds _ s).2.trans (by
        dsimp only
        omega)
    preserve_onBackdoor := fun req s res hres => by
      simp only [fSyncSigWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
      exact (length_stepBackdoor_le sender rounds _ s).2.trans (by
        dsimp only
        omega) }

/-- `fSyncSigWord n sender rounds` is uniform strict PPT over
`(syncSigPartyPort n, syncSigBackPort n)` for every fixed `n ≥ 1`, `sender : Fin n`, and
`rounds : ℕ`. -/
theorem fSyncSigWord_isPPT (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) :
    (fSyncSigWord n sender rounds).IsPPT (syncSigPartyPort n) (syncSigBackPort n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact ⟨fSyncSigWordCert sender rounds⟩

/-- `(fSyncSigWord n sender rounds).toProtocol` admits a `PPTCertificate` satisfying
`StepPolyBounded cert (n + 8) 1`. -/
theorem fSyncSigWord_exists_stepPolyBounded (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) :
    ∃ cert : PPTCertificate (fSyncSigWord n sender rounds).toProtocol WordInterface.empty
      (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)),
      StepPolyBounded cert (n + 8) 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    refine ⟨(fSyncSigWordCert sender rounds).toProtocol, fun p q s y hy => ?_⟩
    rcases q with ⟨i, x⟩ | bq <;>
      dsimp only [IdealFunctionality.toProtocol, fSyncSigWord, StateT.run,
        IdealFunctionality.PPTCertificate.toProtocol, fSyncSigWordCert,
        WordInterface.protocol, WordInterface.sum, WordInterface.net] at hy ⊢ <;>
      rw [ProbOracleComp.sample_pure] at hy <;>
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    · have h := length_stepInput_le sender rounds (i, x) s
      dsimp only at h
      simp only [Sum.elim_inl, pow_one, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    · have h := length_stepBackdoor_le sender rounds bq s
      simp only [Sum.elim_inr, pow_one, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

/-! ### Sharp reply-bound characterization -/

private theorem length_inbox_singleton_gt {n : ℕ} [NeZero n] (r B : ℕ)
    (ch : SyncSigChain n (List Bool)) (hch : B ≤ ch.msg.length) :
    B < ((syncSigPartyPort n).reply (some (.inbox r {ch}))).length := by
  rw [length_syncSigPartyPort_reply]
  dsimp only
  rw [encChainSet, length_encSortedFinset, Finset.sum_singleton, length_encSyncSigChain]
  omega

/-- Universal-state `Machine.IsReplyBounded` fails for `(fSyncSigWord n sender rounds).toProtocol`
for every `n ≥ 1`, `sender`, and `rounds : ℕ` (including `rounds = 0`), because
`Machine.IsReplyBounded`
quantifies over arbitrary states and `readInbox` echoes `prevHonest` verbatim. -/
theorem not_isReplyBounded_fSyncSigWord (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) :
    ¬ Machine.IsReplyBounded (fSyncSigWord n sender rounds).toProtocol WordInterface.empty
        (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam n := ⟨0, 0, ∅⟩
  let ch : SyncSigChain n (List Bool) := ⟨List.replicate (bound p) false, []⟩
  let s : SyncSigWordState n := { corrupt := ∅, currentRound := 1, prevHonest := {ch} }
  have hmem : (some (.inbox 1 {ch}), s) ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty 0
        (((fSyncSigWord n sender rounds).toProtocol 0 ∅).handle (.inl (sender, .readInbox)) |>.run
          s)) := by
    simp only [IdealFunctionality.toProtocol, fSyncSigWord, StateT.run, SyncSigWordState.onInput,
      SyncSigWordState.prevInbox, s, Finset.union_empty, ProbOracleComp.sample_pure,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, OracleComp.supportWith_pure]
    rfl
  have h1 := hle p (.inl (sender, .readInbox)) s _ hmem
  have h2 : bound p < ((syncSigPartyPort n).reply (some (.inbox 1 {ch}))).length :=
    length_inbox_singleton_gt 1 (bound p) ch (by simp [ch])
  exact Nat.not_lt_of_ge h1 h2

/-- Universal-state `Machine.IsReplyBounded` also fails for
`(fsyncSig n sender rounds (List Bool)).toProtocol` for every `n ≥ 1`, `sender`, and `rounds`. -/
theorem not_isReplyBounded_fsyncSig (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) :
    ¬ Machine.IsReplyBounded (fsyncSig n sender rounds (List Bool)).toProtocol WordInterface.empty
        (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam n := ⟨0, 0, ∅⟩
  let ch : SyncSigChain n (List Bool) := ⟨List.replicate (bound p) false, []⟩
  let s : SyncSigState n (List Bool) :=
    { corrupt := ∅, currentRound := 1, delivered := fun _ _ => {ch} }
  have hmem : (some (.inbox 1 {ch}), s) ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty 0
        (((fsyncSig n sender rounds (List Bool)).toProtocol 0 ∅).handle
          (.inl (sender, .readInbox)) |>.run s)) := by
    simp only [IdealFunctionality.toProtocol, fsyncSig, StateT.run, SyncSigState.onInput, s,
      ProbOracleComp.sample_pure, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
      OracleComp.supportWith_pure]
    rfl
  have h1 := hle p (.inl (sender, .readInbox)) s _ hmem
  have h2 : bound p < ((syncSigPartyPort n).reply (some (.inbox 1 {ch}))).length :=
    length_inbox_singleton_gt 1 (bound p) ch (by simp [ch])
  exact Nat.not_lt_of_ge h1 h2

/-- At `rounds = 0`, every reachable state of `fSyncSigWord n sender 0` equals `{ corrupt := C }`
and every encoded reply fits in `5` bits, yielding a constant caller-independent
`Computational.ReplyCapOn` of `5`. -/
theorem fSyncSigWord_replyCap_zero (n : ℕ) [NeZero n] (sender : Fin n) (C : Finset (Fin n))
    (Z : ℕ → List Bool →
      ProbOracleComp (protocolSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
        (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))) Bool) :
    Computational.ReplyCapOn (fSyncSigWord n sender 0).toProtocol WordInterface.empty
      (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)) C Z := by
  refine ⟨fun _ => 5, .const 5, fun e _ o sO s₀ hs₀ => ?_⟩
  simp only [IdealFunctionality.toProtocol, fSyncSigWord, ProbComp.eval_pure] at hs₀
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs₀
  refine RepliesFitOn.of_inv ((fSyncSigWord n sender 0).toProtocol e.secParam C)
    WordInterface.empty (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n))
    e.replyBound 5 (fun s => s = ({ corrupt := C } : SyncSigWordState n))
    (fun q s x hinv hx => ?_) o (Z e.secParam e.aux)
    ({ corrupt := C } : SyncSigWordState n) rfl sO
  subst hinv
  rcases q with ⟨i, inp⟩ | bq <;>
    simp only [IdealFunctionality.toProtocol, fSyncSigWord, StateT.run,
      ProbOracleComp.sample_pure] at hx <;>
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
  · have h0 : (encNat 0).length = 0 := rfl
    cases inp with
    | readInbox =>
      refine ⟨?_, rfl⟩
      simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        SyncSigWordState.onInput, ↓reduceIte, length_syncSigPartyPort_reply, encChainSet,
        length_encSortedFinset_empty, h0]
      omega
    | sendRound _ _ =>
      refine ⟨?_, ?_⟩
      · simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
          SyncSigWordState.onInput, Nat.not_lt_zero, and_false, false_and, ↓reduceIte,
          length_syncSigPartyPort_reply]
        omega
      · simp only [SyncSigWordState.onInput, Nat.not_lt_zero, and_false, false_and, ↓reduceIte]
        rfl
  · have h0 : (encNat 0).length = 0 := rfl
    cases bq with
    | inspectParty _ =>
      refine ⟨?_, rfl⟩
      simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        SyncSigWordState.onBackdoor, length_syncSigBackPort_reply, encChainSet,
        length_encSortedFinset_empty, h0]
      omega
    | inject _ _ =>
      refine ⟨?_, ?_⟩
      · simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
          SyncSigWordState.onBackdoor, Nat.not_lt_zero, and_false, false_and, ↓reduceIte,
          length_syncSigBackPort_reply]
        omega
      · simp only [SyncSigWordState.onBackdoor, Nat.not_lt_zero, and_false, false_and, ↓reduceIte]
        rfl
    | advanceRound =>
      refine ⟨?_, ?_⟩
      · simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
          SyncSigWordState.onBackdoor, Nat.not_lt_zero, false_and, ↓reduceIte,
          length_syncSigBackPort_reply]
        omega
      · simp only [SyncSigWordState.onBackdoor, Nat.not_lt_zero, false_and, ↓reduceIte]
        rfl

private theorem foldl_ready_honest {n : ℕ} (sender : Fin n) {rounds : ℕ} (hr : 0 < rounds)
    (ps : List (Fin n)) (s : SyncSigWordState n) (hr0 : s.currentRound = 0) :
    let s' := ps.foldl (fun st i => (st.onInput sender rounds i (.sendRound 0 ∅)).2) s
    s'.corrupt = s.corrupt ∧ s'.currentRound = 0 ∧ s'.injected = s.injected ∧
      ∀ j, s'.ready j = (s.ready j || decide (j ∈ ps ∧ j ∉ s.corrupt)) := by
  induction ps generalizing s with
  | nil => simp [hr0]
  | cons p rest ih =>
    dsimp only [List.foldl_cons]
    set s1 := (s.onInput sender rounds p (.sendRound 0 ∅)).2
    have hs1 : s1.corrupt = s.corrupt ∧ s1.currentRound = 0 ∧ s1.injected = s.injected ∧
        ∀ j, s1.ready j = (s.ready j || decide (j = p ∧ j ∉ s.corrupt)) := by
      dsimp only [s1, SyncSigWordState.onInput]
      split_ifs with hc
      · refine ⟨rfl, hr0, rfl, fun j => ?_⟩
        rcases eq_or_ne j p with rfl | hjp
        · simp [hc.1]
        · simp [hjp]
      · refine ⟨rfl, hr0, rfl, fun j => ?_⟩
        rcases eq_or_ne j p with rfl | hjp
        · by_cases hjc : j ∉ s.corrupt <;> by_cases hjr : s.ready j = false <;> simp_all
        · simp [hjp]
    obtain ⟨hc, hcr, hinj, hrdy⟩ := ih s1 hs1.2.1
    refine ⟨hc.trans hs1.1, hcr, hinj.trans hs1.2.2.1, fun j => ?_⟩
    rw [hrdy, hs1.2.2.2, hs1.1]
    by_cases h1 : j = p <;> by_cases h2 : j ∈ rest <;> by_cases h3 : j ∉ s.corrupt <;>
      cases s.ready j <;> simp [h1, h2, h3]

/-- At `rounds ≥ 1`, failure of `Machine.IsReplyBounded` is genuinely reachable: for every static
corruption set `C : Finset (Fin n)` and every bit bound `B : ℕ`, there exists a finite trace of
protocol-port queries from `{ corrupt := C }` followed by a query whose encoded reply exceeds `B`
bits. -/
theorem fSyncSigWord_exists_reachable_reply_gt (n : ℕ) [NeZero n] (sender : Fin n) {rounds : ℕ}
    (hr : 0 < rounds) (C : Finset (Fin n)) (B : ℕ) :
    ∃ (trace : List ((Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigBackQ n (List Bool)))
      (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigBackQ n (List Bool)),
    let s := trace.foldl (SyncSigWordState.step sender rounds) { corrupt := C }
    B < match q with
        | .inl (i, x) => ((syncSigPartyPort n).reply (s.onInput sender rounds i x).1).length
        | .inr bq => ((syncSigBackPort n).reply (s.onBackdoor sender rounds bq).1).length := by
  let ch : SyncSigChain n (List Bool) := ⟨List.replicate B false, [sender]⟩
  by_cases hs : sender ∈ C
  · let injS := (({ corrupt := C } : SyncSigWordState n).onBackdoor sender rounds
      (.inject sender ch)).2
    have hvalid : ch.isValid sender C (fun _ => ∅) 0 = true :=
      SyncSigChain.isValid_singleton (Or.inl hs)
    have hinjEq :
        injS = { corrupt := C, injected := Function.update (fun _ => ∅) sender {ch} } := by
      simp [injS, SyncSigWordState.onBackdoor, hr, hvalid, show C.Nonempty from ⟨sender, hs⟩]
    let readyTrace := (List.finRange n).map fun i =>
      (Sum.inl (i, SyncSigIn.sendRound 0 ∅) :
        (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigBackQ n (List Bool))
    refine ⟨[.inr (.inject sender ch)] ++ readyTrace ++ [.inr .advanceRound],
      .inl (sender, .readInbox), ?_⟩
    dsimp only
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, List.foldl_map]
    have hf := foldl_ready_honest sender hr (List.finRange n) injS (by simp [hinjEq])
    set mid := (List.finRange n).foldl
      (fun st i => (st.onInput sender rounds i (.sendRound 0 ∅)).2) injS
    change B < ((syncSigPartyPort n).reply
      (((mid.onBackdoor sender rounds .advanceRound).2).onInput sender rounds sender
        .readInbox).1).length
    have hall : ∀ i : Fin n, i ∉ mid.corrupt → mid.ready i = true := fun i hi => by
      rw [hf.2.2.2, decide_eq_true ⟨List.mem_finRange i, hf.1 ▸ hi⟩, Bool.or_true]
    have hsub : {ch} ⊆ honestOutboxChains mid.corrupt mid.outbox ∪ mid.injected sender := by
      rw [hf.2.2.1, hinjEq]
      simp
    have hlt := length_inbox_singleton_gt 1 B ch (by simp [ch])
    have hmono := length_encSortedFinset_subset (encSyncSigChain n) hsub
    have hadv : (mid.onBackdoor sender rounds .advanceRound).2 =
        { mid with
          currentRound := 1
          ready := fun _ => false
          outbox := fun _ => ∅
          injected := fun _ => ∅
          prevHonest := honestOutboxChains mid.corrupt mid.outbox
          prevInjected := mid.injected } := by
      dsimp only [SyncSigWordState.onBackdoor]
      split_ifs with hnot
      · simp only [hf.2.1, Nat.zero_add]
      · exact absurd ⟨hf.2.1 ▸ hr, hall⟩ hnot
    rw [hadv]
    dsimp only [SyncSigWordState.onInput, SyncSigWordState.prevInbox]
    simp only [Nat.one_ne_zero, ↓reduceIte, length_syncSigPartyPort_reply, encChainSet] at hlt ⊢
    omega
  · refine ⟨[.inl (sender, .sendRound 0 {ch})], .inr (.inspectParty sender), ?_⟩
    dsimp only [List.foldl_cons, List.foldl_nil, SyncSigWordState.step, SyncSigWordState.onInput,
      SyncSigWordState.onBackdoor]
    simp only [hs, not_false_eq_true, hr, and_self, ↓reduceIte, Function.update_self,
      SyncSigWordState.canSendChain, ch, Finset.filter_singleton, decide_true,
      length_syncSigBackPort_reply, encChainSet, length_encSortedFinset, Finset.sum_singleton,
      length_encSyncSigChain, List.length_replicate]
    omega

end Cslib.Crypto.Protocols.UC

end
