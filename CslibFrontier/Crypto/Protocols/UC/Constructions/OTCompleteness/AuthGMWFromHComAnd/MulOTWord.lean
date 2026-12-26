/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulLayout
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulPorts
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.Ports
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
public import CslibFrontier.Crypto.Protocols.UC.SubSessionPorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Word Ports and Session State for `MulOTSID` Multi-Session String OT

Defines the shared low-fan-out binary `WordPort` presentations, four-table association-list state
`MulOTWordState`, width-parameterized transitions, and refinement core shared by `HComMulSimWord`
and `HComMulProtocolWord` (#1212).

* **Codecs and ports:** reuses `mulSpecDecoder` (`AuthGMWFromHComAnd.HComMulPorts`),
  `encOTBitsMsgs`, `otBitsMsgsDecoder`, and `fotBitsIn` (`UC.Functionality.StringOT.Ports`),
  `fotBoolBackPort` (`UC.ObliviousTransfer.Ports`), and `subSessionInputPort` /
  `subSessionBackdoorPort` (`UC.SubSessionPorts`) to expose `encMulOTSID`, `mulOTSIDDecoder`,
  `mulOTPartyPort`, and `mulOTBackPort` without duplicate definitions.
* **Parameterized normalization:** `MulOTWordState.stepIn L eagerNorm` shares one party-port
  transition and refinement theorem `MulOTWordState.stepIn_toSession` across both callers: the
  simulator `HComMulSimWord` passes `eagerNorm = true` (`L = mulOTLen κ`) for eager normalized
  writes, while `fMulOTWord` (`HComMulProtocolWord.MultiOT`) passes `eagerNorm = false` so raw
  submitted sender messages satisfy the request-only additive growth bound and normalize lazily on
  receiver `query` via `BitString.listRow L 0`.
* **Bounds-checked request lookup:** `lookupMulReq c` (with `lookupMulReq_inBounds` and
  `lookupMulReq_cons_of_inBounds`) filters stored `MulSpec` association lists by
  `MulSpec.inBounds c`, shared across `HComMulSimWord` and `HComMulProtocolWord`.

## Model boundary

All definitions operate inside this library's static-corruption, two-party, pull-based word-port UC
model (`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encMulOTSID`, `mulOTSIDDecoder`: framed tuple encoding and total
  decoder for `MulOTSID`.
* `Cslib.Crypto.Protocols.UC.mulOTPartyPort`, `mulOTBackPort`: two-party and backdoor word ports for
  `MulOTSID`-indexed multi-session string OT.
* `Cslib.Crypto.Protocols.UC.lookupMulReq`: bounds-checked multiplication request lookup.
* `Cslib.Crypto.Protocols.UC.MulOTWordState`, `encMulOTWordState`,
  `mulOTWordStateDecoder`: four-table OT word state and framing codecs.
* `Cslib.Crypto.Protocols.UC.MulOTWordState.toSession`, `MulOTWordState.recvOut`,
  `MulOTWordState.statusOf`, `MulOTWordState.stepIn`, `MulOTWordState.stepBack`: session
  interpretation, receiver query output, status query, and parameterized step transitions.

## Main results

* `Cslib.Crypto.Protocols.UC.lookupMulReq_inBounds`, `lookupMulReq_cons_of_inBounds`:
  in-bounds guarantee and `Function.update` law for `lookupMulReq`.
* `Cslib.Crypto.Protocols.UC.MulOTWordState.recvOut_eq_receiverOutput`,
  `MulOTWordState.stepIn_toSession`, `MulOTWordState.stepBack_toSession`: exact single-step
  refinement laws against `fotFixedLenInput` and `fotFixedLenBackdoor` for both eager and lazy
  normalization modes.
* `Cslib.Crypto.Protocols.UC.MulOTWordState.length_stepIn_le`,
  `MulOTWordState.length_stepBack_le`, `MulOTWordState.length_reply_stepIn_le`,
  `length_mulOTBackPort_reply_le`: encoded state-growth and reply-length bounds for one step.
* `Cslib.Crypto.Protocols.UC.computable_mulCheckReps_unary`, `computable_mulOTLen_unary`,
  `computable_mulCheckReps_bin`, `computable_mulOTLen_bin`, `computable_mulSlotStride_bin`,
  `computable_slotR`, `computable_slotMaskR`, `computable_slotMaskU`, `computable_slotChoiceC`,
  `computable_slotRecvV`, `computable_linB2`, `computable_linD`, `computable_linE`,
  `computable_linCheckU`, `computable_linCheckV`, `computable_lookupMulReq`,
  `computable_mulOTWord_stepIn`, `computable_mulOTWord_stepBack`:
  shared `@[fun_prop]` polynomial-time certificates for `HComMulLayout` schedules/slots/linear
  openings, `lookupMulReq`, and `MulOTWordState` transitions.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (printed pp. 1056-1061; ideal functionality F_ot defined on p. 1056): ideal 1-out-of-2 oblivious
  transfer interface.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM
open Cslib.ForMathlib.List (lookup_cons_eq_functionUpdate contains_cons_eq_functionUpdate)

/-! ### Codecs for `MulOTSID` and `List Bool` string-OT ports -/

/-- Framed tuple encoding `(spec, mId, rep)` and total decoder for `MulOTSID`, reusing
`mulSpecDecoder` with binary `encNat` session and repetition indices. -/
dec_structure encMulOTSID mulOTSIDDecoder : MulOTSID where
  spec : mulSpecDecoder, mId : Decoder.nat, rep : Decoder.nat

/-- Two-party word port for `MulOTSID`-indexed multi-session string OT. -/
abbrev mulOTPartyPort :
    WordPort (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool)))
      (Option (OTOutput (List Bool))) :=
  WordPort.party (subSessionInputPort mulOTSIDDecoder fotBitsIn)

/-- Backdoor word port for `MulOTSID`-indexed multi-session string OT, reusing `fotBoolBackPort`
for the message-independent `OTBackdoor` / `OTBackdoorReply` interface. -/
@[expose] def mulOTBackPort :
    WordPort (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply :=
  subSessionBackdoorPort mulOTSIDDecoder fotBoolBackPort

/-! ### Bounds-checked multiplication request lookup -/

/-- Bounds-checked request lookup: returns `l.lookup mId` only when the stored `MulSpec` satisfies
`MulSpec.inBounds c`, sanitizing unreachable decoded states. -/
@[expose] def lookupMulReq (c : ℕ) (l : List (ℕ × MulSpec)) (mId : ℕ) : Option MulSpec :=
  match l.lookup mId with
  | some sp => if sp.inBounds c then some sp else none
  | none => none

/-- Every specification returned by `lookupMulReq c` satisfies `MulSpec.inBounds c = true`. -/
theorem lookupMulReq_inBounds {c : ℕ} {l : List (ℕ × MulSpec)} {mId : ℕ} {sp : MulSpec}
    (h : lookupMulReq c l mId = some sp) : sp.inBounds c = true := by
  dsimp only [lookupMulReq] at h
  cases hl : l.lookup mId with
  | none => simp [hl] at h
  | some sp' =>
    rw [hl] at h
    by_cases hb : sp'.inBounds c = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hb
    · simp [hb] at h

/-- Prepending an in-bounds `(m, sp)` updates `lookupMulReq c` via `Function.update`. -/
theorem lookupMulReq_cons_of_inBounds {c : ℕ} (m : ℕ) {sp : MulSpec}
    (l : List (ℕ × MulSpec)) (hsp : sp.inBounds c = true) :
    (fun m' => lookupMulReq c ((m, sp) :: l) m') =
      Function.update (fun m' => lookupMulReq c l m') m (some sp) := by
  funext m'
  dsimp only [lookupMulReq]
  rw [congrFun (lookup_cons_eq_functionUpdate m sp l) m']
  by_cases hm : m' = m <;> simp [Function.update, hm, hsp]

/-! ### Shared four-table `MulOTWordState`, transitions, and refinement core -/

/-- Split prepend-only four-table association-list word state for `MulOTSID → FixedLenOTState`. -/
structure MulOTWordState : Type where
  /-- Sender message pairs keyed by `MulOTSID`. -/
  msgs : List (MulOTSID × OTMessages (List Bool)) := []
  /-- Receiver choice bits keyed by `MulOTSID`. -/
  choice : List (MulOTSID × Bool) := []
  /-- Delivered OT session identifiers. -/
  deliv : List MulOTSID := []
  /-- Aborted OT session identifiers. -/
  abort : List MulOTSID := []
  deriving DecidableEq, Repr

/-- Framed tuple encoding and total decoder for `MulOTWordState`. -/
dec_structure encMulOTWordState mulOTWordStateDecoder : MulOTWordState where
  msgs : (Decoder.list (mulOTSIDDecoder.pair otBitsMsgsDecoder)),
  choice : (Decoder.list (mulOTSIDDecoder.pair Decoder.bool)),
  deliv : (Decoder.list mulOTSIDDecoder),
  abort : (Decoder.list mulOTSIDDecoder)

/-- Interpret `ot` at session `sid` as a `FixedLenOTState` of width `L`, normalizing any stored
sender messages via `fitOTMessages L`. -/
@[expose] def MulOTWordState.toSession (L : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    FixedLenOTState where
  msgLen := L
  ot :=
    { senderMsgs := (ot.msgs.lookup sid).map (fitOTMessages L)
      receiverChoice := ot.choice.lookup sid
      delivered := ot.deliv.contains sid
      aborted := ot.abort.contains sid }

/-- Receiver `1`'s observable output for session `sid` at width `L`, normalizing lazily via
`BitString.listRow`. -/
@[expose] def MulOTWordState.recvOut (L : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    Option (OTOutput (List Bool)) :=
  if ot.abort.contains sid then some .aborted
  else if ot.deliv.contains sid then
    match ot.msgs.lookup sid, ot.choice.lookup sid with
    | some msgs, some b => some (.delivered (BitString.listRow L 0 (msgs.select b)))
    | _, _ => none
  else none

/-- Public `OTStatus` flags for session `sid`. -/
@[expose] def MulOTWordState.statusOf (ot : MulOTWordState) (sid : MulOTSID) : OTStatus where
  senderReady := (ot.msgs.lookup sid).isSome
  receiverReady := (ot.choice.lookup sid).isSome
  delivered := ot.deliv.contains sid
  aborted := ot.abort.contains sid

/-- Shared party-port step on `MulOTWordState` at width `L`: when `eagerNorm = true` sender
messages are normalized via `fitOTMessages L` on `send`, and when `eagerNorm = false` raw messages
are recorded and normalized lazily on receiver `query`. -/
@[expose] def MulOTWordState.stepIn (L : ℕ) (eagerNorm : Bool) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    Option (OTOutput (List Bool)) × MulOTWordState :=
  if i = 0 then
    match req.input with
    | .send msgs =>
      if (ot.msgs.lookup req.ssid).isNone then
        let msgs' := if eagerNorm then fitOTMessages L msgs else msgs
        (none, { ot with msgs := (req.ssid, msgs') :: ot.msgs })
      else (none, ot)
    | .choose _ | .query => (none, ot)
  else
    match req.input with
    | .choose b =>
      if (ot.choice.lookup req.ssid).isNone then
        (none, { ot with choice := (req.ssid, b) :: ot.choice })
      else (none, ot)
    | .query => (ot.recvOut L req.ssid, ot)
    | .send _ => (none, ot)

/-- Shared backdoor step on `MulOTWordState`. -/
@[expose] def MulOTWordState.stepBack (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) : OTBackdoorReply × MulOTWordState :=
  match q.query with
  | .query => (.status (ot.statusOf q.ssid), ot)
  | .deliver =>
    if (ot.msgs.lookup q.ssid).isSome && (ot.choice.lookup q.ssid).isSome &&
        !ot.abort.contains q.ssid then
      (.ack, { ot with deliv := q.ssid :: ot.deliv })
    else (.ack, ot)
  | .abort =>
    if !ot.deliv.contains q.ssid then (.ack, { ot with abort := q.ssid :: ot.abort })
    else (.ack, ot)

/-- `MulOTWordState.recvOut` agrees with `(ot.toSession L sid).ot.receiverOutput`. -/
theorem MulOTWordState.recvOut_eq_receiverOutput (L : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    ot.recvOut L sid = (ot.toSession L sid).ot.receiverOutput := by
  dsimp only [MulOTWordState.recvOut, MulOTWordState.toSession, OTState.receiverOutput]
  split_ifs
  · rfl
  · cases ot.msgs.lookup sid with
    | none => rfl
    | some msgs =>
      cases ot.choice.lookup sid with
      | none => rfl
      | some b => simp only [Option.map_some, fitOTMessages_select, BitString.listRow_zero]
  · rfl

private theorem fitOTMessages_if_eager (L : ℕ) (eagerNorm : Bool) (msgs : OTMessages (List Bool)) :
    fitOTMessages L (if eagerNorm then fitOTMessages L msgs else msgs) = fitOTMessages L msgs := by
  cases eagerNorm
  · rfl
  · exact fitOTMessages_eq (length_fitOTMessages_m₀ _ _) (length_fitOTMessages_m₁ _ _)

/-- `MulOTWordState.stepIn` refines `fotFixedLenInput` + `Function.update` under `toSession L` for
both eager (`eagerNorm = true`) and raw (`eagerNorm = false`) writes. -/
theorem MulOTWordState.stepIn_toSession (L : ℕ) (eagerNorm : Bool) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    ((ot.stepIn L eagerNorm i req).1, (ot.stepIn L eagerNorm i req).2.toSession L) =
      let res := fotFixedLenInput i req.input (ot.toSession L req.ssid)
      (res.1, Function.update (ot.toSession L) req.ssid res.2) := by
  dsimp only [MulOTWordState.stepIn, fotFixedLenInput]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    cases req.input with
    | choose _ | query => simp [Function.update_eq_self]
    | send msgs =>
      have hn : (ot.toSession L req.ssid).ot.senderMsgs.isNone = (ot.msgs.lookup req.ssid).isNone :=
        by simp [MulOTWordState.toSession]
      rw [hn]
      by_cases hm : (ot.msgs.lookup req.ssid).isNone = true
      · simp only [hm, ↓reduceIte]
        refine Prod.ext rfl (funext fun sid' => ?_)
        dsimp only [MulOTWordState.toSession]
        rw [congrFun (lookup_cons_eq_functionUpdate req.ssid _ ot.msgs) sid']
        by_cases hs : sid' = req.ssid
        · subst hs
          simp only [Function.update_self, Option.map_some, fitOTMessages_if_eager]
        · simp [Function.update_of_ne hs, MulOTWordState.toSession]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
  · simp only [hi, ↓reduceIte]
    cases req.input with
    | send _ => simp [Function.update_eq_self]
    | query => simp [MulOTWordState.recvOut_eq_receiverOutput, Function.update_eq_self]
    | choose b =>
      have hn : (ot.toSession L req.ssid).ot.receiverChoice.isNone =
          (ot.choice.lookup req.ssid).isNone := rfl
      rw [hn]
      split_ifs
      · refine Prod.ext rfl (funext fun sid' => ?_)
        dsimp only [MulOTWordState.toSession]
        rw [congrFun (lookup_cons_eq_functionUpdate req.ssid b ot.choice) sid']
        by_cases hs : sid' = req.ssid <;> simp [Function.update, hs, MulOTWordState.toSession]
      · simp [Function.update_eq_self]

/-- `MulOTWordState.stepBack` refines `fotFixedLenBackdoor` + `Function.update` under
`toSession L`. -/
theorem MulOTWordState.stepBack_toSession (L : ℕ) (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    ((ot.stepBack q).1, (ot.stepBack q).2.toSession L) =
      let res := fotFixedLenBackdoor q.query (ot.toSession L q.ssid)
      (res.1, Function.update (ot.toSession L) q.ssid res.2) := by
  dsimp only [MulOTWordState.stepBack, fotFixedLenBackdoor]
  cases q.query with
  | query =>
    refine Prod.ext ?_ (Function.update_eq_self _ _).symm
    simp [MulOTWordState.statusOf, MulOTWordState.toSession, OTState.status]
  | deliver =>
    dsimp only
    have hg : ((ot.toSession L q.ssid).ot.senderMsgs.isSome &&
        (ot.toSession L q.ssid).ot.receiverChoice.isSome && !(ot.toSession L q.ssid).ot.aborted) =
        ((ot.msgs.lookup q.ssid).isSome && (ot.choice.lookup q.ssid).isSome &&
          !ot.abort.contains q.ssid) := by
      simp [MulOTWordState.toSession]
    rw [hg]
    by_cases h : ((ot.msgs.lookup q.ssid).isSome && (ot.choice.lookup q.ssid).isSome &&
        !ot.abort.contains q.ssid) = true
    · simp only [h, ↓reduceIte]
      refine Prod.ext rfl (funext fun sid' => ?_)
      dsimp only [MulOTWordState.toSession]
      rw [congrFun (contains_cons_eq_functionUpdate q.ssid ot.deliv) sid']
      by_cases hs : sid' = q.ssid <;> simp [Function.update, hs, MulOTWordState.toSession]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
  | abort =>
    dsimp only
    have hd : (ot.toSession L q.ssid).ot.delivered = ot.deliv.contains q.ssid := rfl
    rw [hd]
    by_cases h : (!ot.deliv.contains q.ssid) = true
    · simp only [h, ↓reduceIte]
      refine Prod.ext rfl (funext fun sid' => ?_)
      dsimp only [MulOTWordState.toSession]
      rw [congrFun (contains_cons_eq_functionUpdate q.ssid ot.abort) sid']
      by_cases hs : sid' = q.ssid <;> simp [Function.update, hs, MulOTWordState.toSession]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]

/-! ### Encoded state-growth and reply-length bounds -/

/-- Encoded-state growth of one `MulOTWordState.stepIn`: eager writes grow by the width `L`, raw
writes only by the submitted input. -/
theorem MulOTWordState.length_stepIn_le (L : ℕ) (eagerNorm : Bool) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    (encMulOTWordState (ot.stepIn L eagerNorm i req).2).length ≤
      (encMulOTWordState ot).length + 8 * (encMulOTSID req.ssid).length +
        (if eagerNorm then 12 * L else 4 * (encOTBitsInput req.input).length) + 10 := by
  rcases req with ⟨sid, inp⟩
  dsimp only [MulOTWordState.stepIn]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    cases inp with
    | send msgs =>
      have hm : (encOTBitsMsgs msgs).length + 1 = (encOTBitsInput (.send msgs)).length := rfl
      dsimp only
      split_ifs <;>
        enc_len [encMulOTWordState_apply, encOTBitsMsgs_apply, length_fitOTMessages_m₀,
          length_fitOTMessages_m₁] at hm ⊢
    | choose _ | query => dsimp only; omega
  · simp only [hi, ↓reduceIte]
    cases inp with
    | choose b => dsimp only; split_ifs <;> enc_len [encMulOTWordState_apply]
    | send _ | query => dsimp only; omega

/-- Encoded-state growth of one `MulOTWordState.stepBack`. -/
theorem MulOTWordState.length_stepBack_le (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    (encMulOTWordState (ot.stepBack q).2).length ≤
      (encMulOTWordState ot).length + 4 * (encMulOTSID q.ssid).length + 2 := by
  rcases q with ⟨sid, cmd⟩
  cases cmd <;> dsimp only [MulOTWordState.stepBack] <;> (try split_ifs) <;>
    enc_len [encMulOTWordState_apply]

/-- Encoded-reply bound for `MulOTWordState.stepIn` over `mulOTPartyPort`. -/
theorem MulOTWordState.length_reply_stepIn_le (L : ℕ) (eagerNorm : Bool) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    (mulOTPartyPort.reply (ot.stepIn L eagerNorm i req).1).length ≤ L + 2 := by
  rcases req with ⟨sid, inp⟩
  dsimp only [MulOTWordState.stepIn]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    cases inp <;> dsimp only <;> (try split_ifs) <;> exact Nat.zero_le _
  · simp only [hi, ↓reduceIte]
    cases inp with
    | send _ => exact Nat.zero_le _
    | choose _ => dsimp only; split_ifs <;> exact Nat.zero_le _
    | query =>
      dsimp only [MulOTWordState.recvOut]
      split_ifs
      · exact Nat.le_add_left 1 _
      · cases ot.msgs.lookup sid <;> cases ot.choice.lookup sid
        all_goals try exact Nat.zero_le _
        change (true :: true :: BitString.listRow L 0 _).length ≤ _
        simp only [List.length_cons, BitString.length_listRow, le_refl]
      · exact Nat.zero_le _

/-- Every `mulOTBackPort` reply has constant encoded length. -/
theorem length_mulOTBackPort_reply_le (r : OTBackdoorReply) :
    (mulOTBackPort.reply r).length ≤ 16 := by
  rcases r with ⟨a, b, c, d⟩ | _
  · cases a <;> cases b <;> cases c <;> cases d <;> decide
  · decide

/-! ### Polynomial-time certificates -/

/-- `mulCheckReps` is computable in polynomial time from unary `κ` to unary. -/
@[fun_prop]
theorem computable_mulCheckReps_unary {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulCheckReps (κ x)) eg encUnary := by
  realize_ppt [mulCheckReps]

/-- `mulOTLen` is computable in polynomial time from unary `κ` to unary. -/
@[fun_prop]
theorem computable_mulOTLen_unary {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulOTLen (κ x)) eg encUnary := by
  realize_ppt [mulOTLen]

/-- `mulCheckReps` is computable in polynomial time from unary `κ` to binary `encNat`. -/
@[fun_prop]
theorem computable_mulCheckReps_bin {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulCheckReps (κ x)) eg encNat :=
  ComputableInPolyTime.unary_to_binary.comp (computable_mulCheckReps_unary hκ)

/-- `mulOTLen` is computable in polynomial time from unary `κ` to binary `encNat`. -/
@[fun_prop]
theorem computable_mulOTLen_bin {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulOTLen (κ x)) eg encNat :=
  ComputableInPolyTime.unary_to_binary.comp (computable_mulOTLen_unary hκ)

/-- `mulSlotStride` is computable in polynomial time from unary `κ` to binary `encNat`. -/
@[fun_prop]
theorem computable_mulSlotStride_bin {γ : Type} {eg : γ ↪ List Bool} {κ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) :
    ComputableInPolyTime (fun x => mulSlotStride (κ x)) eg encNat := by
  have hK := computable_mulCheckReps_bin hκ
  have hL := computable_mulOTLen_bin hκ
  realize_ppt [mulSlotStride]

/-- `slotR` is computable in polynomial time with binary `c, mId` and unary `κ`. -/
@[fun_prop]
theorem computable_slotR {γ : Type} {eg : γ ↪ List Bool} {c κ mId : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) :
    ComputableInPolyTime (fun x => slotR (c x) (κ x) (mId x)) eg encNat := by
  have hs := computable_mulSlotStride_bin hκ
  realize_ppt [slotR]

/-- `slotMaskR` is computable in polynomial time with binary `c, mId, j, t` and unary `κ`. -/
@[fun_prop]
theorem computable_slotMaskR {γ : Type} {eg : γ ↪ List Bool} {c κ mId j t : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (ht : ComputableInPolyTime t eg encNat) :
    ComputableInPolyTime (fun x => slotMaskR (c x) (κ x) (mId x) (j x) (t x)) eg encNat := by
  have hR := computable_slotR hc hκ hm
  have hL := computable_mulOTLen_bin hκ
  realize_ppt [slotMaskR]

/-- `slotMaskU` is computable in polynomial time with binary `c, mId, j, t` and unary `κ`. -/
@[fun_prop]
theorem computable_slotMaskU {γ : Type} {eg : γ ↪ List Bool} {c κ mId j t : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (ht : ComputableInPolyTime t eg encNat) :
    ComputableInPolyTime (fun x => slotMaskU (c x) (κ x) (mId x) (j x) (t x)) eg encNat := by
  have hR := computable_slotR hc hκ hm
  have hK := computable_mulCheckReps_bin hκ
  have hL := computable_mulOTLen_bin hκ
  realize_ppt [slotMaskU]

/-- `slotChoiceC` is computable in polynomial time with binary `c, mId, j` and unary `κ`. -/
@[fun_prop]
theorem computable_slotChoiceC {γ : Type} {eg : γ ↪ List Bool} {c κ mId j : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat) :
    ComputableInPolyTime (fun x => slotChoiceC (c x) (κ x) (mId x) (j x)) eg encNat := by
  have hR := computable_slotR hc hκ hm
  have hL := computable_mulOTLen_bin hκ
  realize_ppt [slotChoiceC]

/-- `slotRecvV` is computable in polynomial time with binary `c, mId, j, t` and unary `κ`. -/
@[fun_prop]
theorem computable_slotRecvV {γ : Type} {eg : γ ↪ List Bool} {c κ mId j t : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (ht : ComputableInPolyTime t eg encNat) :
    ComputableInPolyTime (fun x => slotRecvV (c x) (κ x) (mId x) (j x) (t x)) eg encNat := by
  have hR := computable_slotR hc hκ hm
  have hL := computable_mulOTLen_bin hκ
  realize_ppt [slotRecvV]

/-- `linB2` is computable in polynomial time with binary `c, mId, j, t` and unary `κ`. -/
@[fun_prop]
theorem computable_linB2 {γ : Type} {eg : γ ↪ List Bool}
    {c κ mId j t : γ → ℕ} {e y : γ → Bool}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hj : ComputableInPolyTime j eg encNat)
    (ht : ComputableInPolyTime t eg encNat) (he : ComputableInPolyTime e eg encBool)
    (hy : ComputableInPolyTime y eg encBool) :
    ComputableInPolyTime (fun x => linB2 (c x) (κ x) (mId x) (j x) (t x) (e x) (y x))
      eg (encList encNat) := by
  have hK := computable_mulCheckReps_bin hκ
  realize_ppt [linB2]

/-- `linD` is computable in polynomial time with binary `c, mId, idA` and unary `κ`. -/
@[fun_prop]
theorem computable_linD {γ : Type} {eg : γ ↪ List Bool} {c κ mId idA : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hi : ComputableInPolyTime idA eg encNat) :
    ComputableInPolyTime (fun x => linD (c x) (κ x) (mId x) (idA x)) eg (encList encNat) := by
  realize_ppt [linD]

/-- `linE` is computable in polynomial time with binary `c, mId, idB` and unary `κ`. -/
@[fun_prop]
theorem computable_linE {γ : Type} {eg : γ ↪ List Bool} {c κ mId idB : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hi : ComputableInPolyTime idB eg encNat) :
    ComputableInPolyTime (fun x => linE (c x) (κ x) (mId x) (idB x)) eg (encList encNat) := by
  have hmap : ComputableInPolyTime
      (fun x => (List.range (mulCheckReps (κ x))).map (slotChoiceC (c x) (κ x) (mId x)))
      eg (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range_binary' (computable_mulCheckReps_unary hκ)) (by realize_ppt)
  realize_ppt [linE]

/-- `linCheckU` is computable in polynomial time with binary `c, mId, idU` and unary `κ`. -/
@[fun_prop]
theorem computable_linCheckU {γ : Type} {eg : γ ↪ List Bool} {c κ mId idU : γ → ℕ} {e : γ → Bool}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hi : ComputableInPolyTime idU eg encNat)
    (he : ComputableInPolyTime e eg encBool) :
    ComputableInPolyTime (fun x => linCheckU (c x) (κ x) (mId x) (idU x) (e x))
      eg (encList encNat) := by
  have hmap : ComputableInPolyTime
      (fun x => (List.range (mulCheckReps (κ x))).map (fun j => slotMaskU (c x) (κ x) (mId x) j 0))
      eg (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range_binary' (computable_mulCheckReps_unary hκ)) (by realize_ppt)
  realize_ppt [linCheckU]

/-- `linCheckV` is computable in polynomial time with binary `c, mId, idV` and unary `κ`. -/
@[fun_prop]
theorem computable_linCheckV {γ : Type} {eg : γ ↪ List Bool} {c κ mId idV : γ → ℕ} {d : γ → Bool}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hm : ComputableInPolyTime mId eg encNat) (hi : ComputableInPolyTime idV eg encNat)
    (hd : ComputableInPolyTime d eg encBool) :
    ComputableInPolyTime (fun x => linCheckV (c x) (κ x) (mId x) (idV x) (d x))
      eg (encList encNat) := by
  have hV : ComputableInPolyTime
      (fun x => (List.range (mulCheckReps (κ x))).map (fun j => slotRecvV (c x) (κ x) (mId x) j 0))
      eg (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range_binary' (computable_mulCheckReps_unary hκ)) (by realize_ppt)
  have hC : ComputableInPolyTime
      (fun x => (List.range (mulCheckReps (κ x))).map (slotChoiceC (c x) (κ x) (mId x)))
      eg (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range_binary' (computable_mulCheckReps_unary hκ)) (by realize_ppt)
  realize_ppt [linCheckV]

/-- `lookupMulReq` is computable in polynomial time. -/
@[fun_prop]
theorem computable_lookupMulReq {γ : Type} {eg : γ ↪ List Bool}
    {c : γ → ℕ} {l : γ → List (ℕ × MulSpec)} {mId : γ → ℕ}
    (hc : ComputableInPolyTime c eg encNat)
    (hl : ComputableInPolyTime l eg (encList (encProd encNat encMulSpec)))
    (hm : ComputableInPolyTime mId eg encNat) :
    ComputableInPolyTime (fun x => lookupMulReq (c x) (l x) (mId x))
      eg (encSilentOption encMulSpec) := by
  realize_ppt [lookupMulReq]

@[local fun_prop]
private theorem computable_mulOTWord_recvOut {γ : Type} {eg : γ ↪ List Bool}
    {L : γ → ℕ} {ot : γ → MulOTWordState} {sid : γ → MulOTSID}
    (hL : ComputableInPolyTime L eg encUnary)
    (hot : ComputableInPolyTime ot eg encMulOTWordState)
    (hsid : ComputableInPolyTime sid eg encMulOTSID) :
    ComputableInPolyTime (fun x => (ot x).recvOut (L x) (sid x))
      eg (encSilentOption encOTBitsOutput) := by
  have hSomeB : ComputableInPolyTime (Option.some : List Bool → Option (List Bool))
      encBits (encSilentOption encBits) := by realize_ppt
  have hSomeO : ComputableInPolyTime
      (Option.some : OTOutput (List Bool) → Option (OTOutput (List Bool)))
      encOTBitsOutput (encSilentOption encOTBitsOutput) := by realize_ppt
  have hDel : ComputableInPolyTime (fun bs : List Bool => OTOutput.delivered bs)
      encBits encOTBitsOutput :=
    (ComputableInPolyTime.of_eq (f := (otOutputEquiv (List Bool)).symm)
      (encIn := encSilentOption encBits) (encOut := encOTBitsOutput)
      (fun o => by simp [encOTBitsOutput])).comp hSomeB
  have hInner : ComputableInPolyTime (fun x =>
      ((ot x).msgs.lookup (sid x)).elim (none : Option (OTOutput (List Bool))) fun msgs =>
        ((ot x).choice.lookup (sid x)).elim none fun b =>
          some (OTOutput.delivered (Cslib.BitString.listRow (L x) 0 (msgs.select b))))
      eg (encSilentOption encOTBitsOutput) := by
    refine ComputableInPolyTime.optionElimWithInput (by realize_ppt) (.const none) ?_
    refine ComputableInPolyTime.optionElimWithInput (by realize_ppt) (.const none) ?_
    have hrow : ComputableInPolyTime
        (fun q : (γ × OTMessages (List Bool)) × Bool =>
          Cslib.BitString.listRow (L q.1.1) 0 (q.1.2.select q.2))
        (encProd (encProd eg encOTBitsMsgs) encBool) encBits :=
      ComputableInPolyTime.bitsRowWithInput
        (hL.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))) (.const 0) (by realize_ppt)
    exact hSomeO.comp (hDel.comp hrow)
  have hAb : ComputableInPolyTime (fun x => (ot x).abort.contains (sid x)) eg encBool := by
    realize_ppt
  have hDl : ComputableInPolyTime (fun x => (ot x).deliv.contains (sid x)) eg encBool := by
    realize_ppt
  exact (ComputableInPolyTime.ite hAb (.const (some OTOutput.aborted))
    (ComputableInPolyTime.ite hDl hInner (.const none))).of_enc_eq fun x =>
      congrArg _ (by
        dsimp only [MulOTWordState.recvOut]
        cases (ot x).msgs.lookup (sid x) <;> cases (ot x).choice.lookup (sid x) <;> rfl)

/-- `MulOTWordState.stepIn` is computable in polynomial time (unary width `L`). -/
@[fun_prop]
theorem computable_mulOTWord_stepIn {γ : Type} {eg : γ ↪ List Bool}
    {L : γ → ℕ} {eagerNorm : γ → Bool} {i : γ → Fin 2}
    {req : γ → SubSessionInput MulOTSID (OTInput (List Bool))} {ot : γ → MulOTWordState}
    (hL : ComputableInPolyTime L eg encUnary)
    (he : ComputableInPolyTime eagerNorm eg encBool)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2)))
    (hreq : ComputableInPolyTime req eg
      (encSubSessionInput MulOTSID (OTInput (List Bool)) encMulOTSID encOTBitsInput))
    (hot : ComputableInPolyTime ot eg encMulOTWordState) :
    ComputableInPolyTime (fun x => (ot x).stepIn (L x) (eagerNorm x) (i x) (req x))
      eg (encProd (encSilentOption encOTBitsOutput) encMulOTWordState) := by
  let eOut := encProd (encSilentOption encOTBitsOutput) encMulOTWordState
  have hInEq : ComputableInPolyTime (otInputEquiv (List Bool)) encOTBitsInput
      (encSum encOTBitsMsgs (encSilentOption encBool)) := .of_eq fun _ => rfl
  let fSend (x : γ) (m : OTMessages (List Bool)) :
      Option (OTOutput (List Bool)) × MulOTWordState :=
    if decide (i x = 0) && ((ot x).msgs.lookup (req x).ssid).isNone then
      let msgs' := if eagerNorm x then fitOTMessages (L x) m else m
      (none, { ot x with msgs := ((req x).ssid, msgs') :: (ot x).msgs })
    else (none, ot x)
  let fRest (x : γ) (ob : Option Bool) : Option (OTOutput (List Bool)) × MulOTWordState :=
    match ob with
    | some b =>
      if !decide (i x = 0) && ((ot x).choice.lookup (req x).ssid).isNone then
        (none, { ot x with choice := ((req x).ssid, b) :: (ot x).choice })
      else (none, ot x)
    | none =>
      if !decide (i x = 0) then ((ot x).recvOut (L x) (req x).ssid, ot x)
      else (none, ot x)
  have hSend : ComputableInPolyTime (fun p : γ × OTMessages (List Bool) => fSend p.1 p.2)
      (encProd eg encOTBitsMsgs) eOut := by
    dsimp only [fSend]
    realize_ppt
  have hRest : ComputableInPolyTime (fun p : γ × Option Bool => fRest p.1 p.2)
      (encProd eg (encSilentOption encBool)) eOut := by
    refine ComputableInPolyTime.finite_cases (tagEncoding := encSilentOption encBool)
      (tag := Prod.snd) (branch := fun ob p => fRest p.1 ob) (.snd _ _) fun ob => ?_
    cases ob <;> dsimp only [fRest] <;> realize_ppt
  have hSum := ComputableInPolyTime.sumElimSnd (left := fSend) (right := fRest) hSend hRest
  have hInp : ComputableInPolyTime (fun x => (req x).input) eg encOTBitsInput := by realize_ppt
  have harg : ComputableInPolyTime (fun x => (x, otInputEquiv (List Bool) (req x).input))
      eg (encProd eg (encSum encOTBitsMsgs (encSilentOption encBool))) :=
    ComputableInPolyTime.id'.prod (hInEq.comp hInp)
  exact (hSum.comp harg).of_enc_eq fun x => congrArg eOut (by
    dsimp only [MulOTWordState.stepIn, Function.comp_apply, fSend, fRest]
    rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) (i x) with h0 | h1
    · rw [h0]
      cases (req x).input <;> rfl
    · rw [h1]
      cases (req x).input <;> rfl)

/-- `MulOTWordState.stepBack` is computable in polynomial time. -/
@[fun_prop]
theorem computable_mulOTWord_stepBack {γ : Type} {eg : γ ↪ List Bool}
    {q : γ → SubSessionBackdoor MulOTSID OTBackdoor} {ot : γ → MulOTWordState}
    (hq : ComputableInPolyTime q eg mulOTBackPort.query)
    (hot : ComputableInPolyTime ot eg encMulOTWordState) :
    ComputableInPolyTime (fun x => (ot x).stepBack (q x))
      eg (encProd mulOTBackPort.reply encMulOTWordState) := by
  have _ := finite_otBackdoor
  have hq' : ComputableInPolyTime q eg
      (encSubSessionBackdoor MulOTSID OTBackdoor encMulOTSID fotBoolBackPort.query) := hq
  have hSomeS : ComputableInPolyTime (Option.some : OTStatus → Option OTStatus)
      encOTStatus (encSilentOption encOTStatus) := by realize_ppt
  have hStat : ComputableInPolyTime (fun st : OTStatus => OTBackdoorReply.status st)
      encOTStatus fotBoolBackPort.reply :=
    (ComputableInPolyTime.of_eq (f := otBackdoorReplyEquiv.symm)
      (encIn := encSilentOption encOTStatus) (encOut := fotBoolBackPort.reply)
      (fun o => by cases o <;> rfl)).comp hSomeS
  have hcmd : ComputableInPolyTime (fun x => (q x).query) eg fotBoolBackPort.query := by
    realize_ppt
  let fBack (cmd : OTBackdoor) (x : γ) : OTBackdoorReply × MulOTWordState :=
    match cmd with
    | .query => (.status ((ot x).statusOf (q x).ssid), ot x)
    | .deliver =>
      if ((ot x).msgs.lookup (q x).ssid).isSome && ((ot x).choice.lookup (q x).ssid).isSome &&
          !(ot x).abort.contains (q x).ssid then
        (.ack, { ot x with deliv := (q x).ssid :: (ot x).deliv })
      else (.ack, ot x)
    | .abort =>
      if !(ot x).deliv.contains (q x).ssid then
        (.ack, { ot x with abort := (q x).ssid :: (ot x).abort })
      else (.ack, ot x)
  have hcases : ComputableInPolyTime (fun x => fBack (q x).query x)
      eg (encProd fotBoolBackPort.reply encMulOTWordState) := by
    refine ComputableInPolyTime.finite_cases (tagEncoding := fotBoolBackPort.query)
      (tag := fun x => (q x).query) (branch := fBack) hcmd fun cmd => ?_
    cases cmd with
    | query =>
      have hSt : ComputableInPolyTime (fun x => (ot x).statusOf (q x).ssid) eg encOTStatus := by
        realize_ppt [MulOTWordState.statusOf]
      exact (hStat.comp hSt).prod hot
    | deliver =>
      have hc : ComputableInPolyTime (fun x =>
          ((ot x).msgs.lookup (q x).ssid).isSome && ((ot x).choice.lookup (q x).ssid).isSome &&
            !(ot x).abort.contains (q x).ssid) eg encBool := by realize_ppt
      exact ComputableInPolyTime.ite hc
        ((ComputableInPolyTime.const OTBackdoorReply.ack).prod (by realize_ppt))
        ((ComputableInPolyTime.const OTBackdoorReply.ack).prod hot)
    | abort =>
      have hc : ComputableInPolyTime (fun x => !(ot x).deliv.contains (q x).ssid) eg encBool := by
        realize_ppt
      exact ComputableInPolyTime.ite hc
        ((ComputableInPolyTime.const OTBackdoorReply.ack).prod (by realize_ppt))
        ((ComputableInPolyTime.const OTBackdoorReply.ack).prod hot)
  exact hcases.of_enc_eq fun x => rfl

/-! ### Checked wire-layout and parameterized OT trace witnesses -/

/- Encoded-word pins for `fotBitsIn`, `mulOTPartyPort`, and `mulOTBackPort`, plus codec
round-trip and eager vs raw `MulOTWordState` behavior checks. -/
private example :
    let sid : MulOTSID := ⟨⟨0, 1, 2, 3⟩, 0, 0⟩
    let msgs : OTMessages (List Bool) := ⟨[true, false, true, true], [true]⟩
    let otRaw := (({} : MulOTWordState).stepIn 3 false 0 ⟨sid, .send msgs⟩).2
    let otEager := (({} : MulOTWordState).stepIn 3 true 0 ⟨sid, .send msgs⟩).2
    fotBitsIn.queryDecoder.decode (fotBitsIn.query (.send ⟨[true], [false]⟩)) =
        .send ⟨[true], [false]⟩ ∧
      fotBitsIn.query .query = [true] ∧
      fotBitsIn.query (.choose true) = [true, true, true] ∧
      mulOTPartyPort.reply none = [] ∧
      mulOTPartyPort.reply (some .aborted) = [true] ∧
      mulOTPartyPort.reply (some (.delivered [true, false])) = [true, true, true, false] ∧
      mulOTBackPort.reply .ack = [] ∧
      mulOTWordStateDecoder.decode (encMulOTWordState otEager) = otEager ∧
      otRaw.msgs = [(sid, msgs)] ∧
      otEager.msgs = [(sid, ⟨[true, false, true], [true, false, false]⟩)] :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    mulOTWordStateDecoder.decode_enc _, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC

end
