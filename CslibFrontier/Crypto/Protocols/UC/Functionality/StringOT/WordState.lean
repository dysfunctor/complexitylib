/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.Ports
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Binary Word Ports and Strict-PPT Certificates for `fot Bool` and `fotFixedLen`

Certified binary `WordPort` presentations for the single-session ideal fixed-length string
1-out-of-2 oblivious transfer functionality `fotFixedLen len` (`UC.Functionality.StringOT`) and
uniform strict-PPT certificates for `fot Bool` and `fotFixedLen len` in this library's
static-corruption, two-party, pull-based word-port UC model (`UC.WordInterface`, `UC.PPT`). No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Design notes

* **Reusing `Functionality.StringOT.Ports` and `ObliviousTransfer.Ports`:** `fotFixedLenPartyPort`
  and `fotFixedLenIdealNetPort` wrap `fotBitsIn` (`UC.Functionality.StringOT.Ports`) and
  `fotBoolBackPort` (`UC.ObliviousTransfer.Ports`) directly without duplicate definitions.
* **Pre-padded state codec:** `IdealFunctionality.PPTCertificate.preserve_onInput` bounds additive
  state growth by the request word alone, whereas `fotFixedLenInput` eagerly stores
  `fitOTMessages s.msgLen msgs` on the first `send`. The private `WordCodec FixedLenOTState` stores
  `msgLen` in unary and pads `senderMsgs = none` with `3 * msgLen + 1` zero bits—matching the exact
  length of `encOTBitsMsgs` on any `msgLen`-bit pair—so `send` has zero growth and every step
  grows the encoded state by at most `4` bits without a wrapper functionality.
* **Length schedule:** `fotFixedLen_isPPT` takes `ComputableInPolyTime len encUnary encUnary`
  (equivalent to binary poly-time computability plus a polynomial bound via
  `ComputableInPolyTime.binary_to_unary_bounded`). A polynomial bound is necessary because delivery
  emits `len κ` bits.

## Main declarations

* Ports/lemmas: `fotFixedLenPartyPort`, `fotFixedLenIdealNetPort`,
  `length_fotFixedLenPartyPort_reply`, `length_fotBoolBackPort_reply_le`, `otBitsInputTag`,
  `otBitsInputMsgs`, `otBitsInputChoice`.
* Certificates: `fotBool_isPPT`, `fotBool_isReplyBounded`, `fotFixedLen_isPPT`,
  `fotFixedLen_exists_stepPolyBounded` (`StepPolyBounded cert 11 0`), and
  `computable_fitOTMessages`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Binary word ports for `fotFixedLen` -/

/-- Certified binary word presentation of the two-party `fotFixedLen` party port. -/
@[expose] def fotFixedLenPartyPort :
    WordPort (Fin 2 × OTInput (List Bool)) (Option (OTOutput (List Bool))) :=
  WordPort.party fotBitsIn

/-- Certified routed ideal network word port for `fotFixedLen` behind static two-party corruption
routing, formed as `WordPort.sum fotFixedLenPartyPort fotBoolBackPort`. -/
@[expose] def fotFixedLenIdealNetPort :
    WordPort (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :=
  WordPort.sum fotFixedLenPartyPort fotBoolBackPort

/-- Exact encoded bit length of a `fotFixedLenPartyPort` reply: `0` on `none`, `1` on
`some .aborted`, and `m.length + 2` on `some (.delivered m)`. -/
theorem length_fotFixedLenPartyPort_reply (r : Option (OTOutput (List Bool))) :
    (fotFixedLenPartyPort.reply r).length =
      match r with
      | none => 0
      | some .aborted => 1
      | some (.delivered m) => m.length + 2 := by
  rcases r with _ | (_ | m) <;> dsimp only [fotFixedLenPartyPort, fotBitsIn,
    WordPort.party, WordPort.ofDecoder, encOTBitsOutput, otOutputEquiv] <;>
    simp [encSilentOption_none, encSilentOption_some, encBits_apply]

/-- Every encoded reply of `fotBoolBackPort` has at most `11` bits. -/
theorem length_fotBoolBackPort_reply_le (r : OTBackdoorReply) :
    (fotBoolBackPort.reply r).length ≤ 11 := by
  rcases r with ⟨a, b, c, d⟩ | _
  · cases a <;> cases b <;> cases c <;> cases d <;> decide
  · decide

/-! ### Shared polynomial-time helpers for `OTInput (List Bool)` and `fitOTMessages` -/

/-- Constructor tag for `OTInput (List Bool)`: `0` for `send`, `1` for `choose`, `2` for `query`. -/
@[expose] def otBitsInputTag (x : OTInput (List Bool)) : Fin 3 :=
  Sum.elim (fun _ => 0) (fun o => if o.isSome then 1 else 2) (otInputEquiv (List Bool) x)

/-- Extract the message pair from `OTInput.send`, defaulting to `⟨[], []⟩`. -/
@[expose] def otBitsInputMsgs (x : OTInput (List Bool)) : OTMessages (List Bool) :=
  Sum.elim id (fun _ => ⟨[], []⟩) (otInputEquiv (List Bool) x)

/-- Extract the choice bit from `OTInput.choose`, defaulting to `false`. -/
@[expose] def otBitsInputChoice (x : OTInput (List Bool)) : Bool :=
  Sum.elim (fun _ => false) (fun o => o.getD false) (otInputEquiv (List Bool) x)

private theorem computable_otInputElim {α : Type} {e : α ↪ List Bool}
    {f : OTMessages (List Bool) ⊕ Option Bool → α}
    (hf : ComputableInPolyTime f (encSum encOTBitsMsgs (encSilentOption encBool)) e) :
    ComputableInPolyTime (fun x => f (otInputEquiv (List Bool) x)) fotBitsIn.query e :=
  hf.comp (ComputableInPolyTime.of_eq fun _ => rfl)

/-- `otBitsInputTag` is computable in polynomial time over `fotBitsIn.query`. -/
@[fun_prop] theorem computable_otBitsInputTag :
    ComputableInPolyTime otBitsInputTag fotBitsIn.query (encFinEnum (Fin 3)) :=
  computable_otInputElim (by realize_ppt)

/-- `otBitsInputMsgs` is computable in polynomial time over `fotBitsIn.query`. -/
@[fun_prop] theorem computable_otBitsInputMsgs :
    ComputableInPolyTime otBitsInputMsgs fotBitsIn.query encOTBitsMsgs :=
  computable_otInputElim (by realize_ppt)

/-- `otBitsInputChoice` is computable in polynomial time over `fotBitsIn.query`. -/
@[fun_prop] theorem computable_otBitsInputChoice :
    ComputableInPolyTime otBitsInputChoice fotBitsIn.query encBool :=
  computable_otInputElim (by realize_ppt)

/-- Width normalization `fitOTMessages` is computable in polynomial time in unary width `l` and the
input message pair. -/
@[fun_prop] theorem computable_fitOTMessages {α : Type} {ea : α ↪ List Bool}
    {l : α → ℕ} {msgs : α → OTMessages (List Bool)}
    (hl : ComputableInPolyTime l ea encUnary) (hm : ComputableInPolyTime msgs ea encOTBitsMsgs) :
    ComputableInPolyTime (fun a => fitOTMessages (l a) (msgs a)) ea encOTBitsMsgs :=
  (show ComputableInPolyTime (fun a => (⟨Cslib.BitString.listRow (l a) 0 (msgs a).m₀,
      Cslib.BitString.listRow (l a) 0 (msgs a).m₁⟩ : OTMessages (List Bool)))
      ea encOTBitsMsgs by realize_ppt).of_enc_eq fun _ => by
    simp only [fitOTMessages, Cslib.BitString.listRow_zero]

/-! ### Strict-PPT and reply-bound certificates for `fot Bool` -/

private dec_structure encOTBoolState otBoolStateDecoder : OTState Bool where
  senderMsgs : (Decoder.option otBoolMsgsDecoder),
  receiverChoice : (Decoder.option Decoder.bool),
  delivered : Decoder.bool,
  aborted : Decoder.bool

private theorem finite_otBoolState : Finite (OTState Bool) := by
  have : Finite (OTMessages Bool) := Finite.of_equiv (Bool × Bool)
    ⟨fun p => ⟨p.1, p.2⟩, fun m => (m.m₀, m.m₁), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  exact Finite.of_equiv (Option (OTMessages Bool) × Option Bool × Bool × Bool)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun s => (s.senderMsgs, s.receiverChoice, s.delivered,
      s.aborted), fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩

private theorem length_encOTBoolState_le (s : OTState Bool) :
    (encOTBoolState s).length ≤ 20 := by
  rcases s with ⟨_ | ⟨_ | _, _ | _⟩, _ | (_ | _), _ | _, _ | _⟩ <;> decide

/-- In the word-port UC model over `(fotBoolPartyPort, fotBoolBackPort)`, `fot Bool` is uniform
strict PPT (with constant encoded-state growth bound `20`). -/
theorem fotBool_isPPT : (fot Bool).IsPPT fotBoolPartyPort fotBoolBackPort := by
  have := finite_otBoolState
  have := finite_otInputBool
  have : Finite OTBackdoor := Finite.of_equiv _ otBackdoorEquiv.symm
  let inFn : (Fin 2 × OTInput Bool) × OTState Bool → Option (OTOutput Bool) × OTState Bool
    | ((i, x), s) =>
      if i = 0 then
        match x with
        | .send msgs => if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs })
            else (none, s)
        | _ => (none, s)
      else
        match x with
        | .choose b => if s.receiverChoice.isNone then (none, { s with receiverChoice := some b })
            else (none, s)
        | .query => (s.receiverOutput, s)
        | _ => (none, s)
  let bkFn : OTBackdoor × OTState Bool → OTBackdoorReply × OTState Bool
    | (.query, s) => (.status s.status, s)
    | (.deliver, s) =>
      if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
        (.ack, { s with delivered := true })
      else (.ack, s)
    | (.abort, s) =>
      if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)
  refine ⟨{
    stateCodec := WordCodec.ofDecoder otBoolStateDecoder
    init := (ComputableInPolyTime.const (encIn := encProd encUnary (encFinite (Finset (Fin 2))))
      (encOut := encBits) (encOTBoolState {})).isPPTOn.congr fun _ => by
        simp only [fot, map_pure]; rfl
    onInput := IdealFunctionality.wordStep_isPPTOn otBoolStateDecoder inFn
      (fun q => (fot Bool).onInput q.1 q.2)
      (fun ⟨_, x⟩ _ => by dsimp only [fot, inFn, StateT.run]; split_ifs <;> cases x <;> rfl)
      (ComputableInPolyTime.of_finite inFn)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn otBoolStateDecoder bkFn
      (fot Bool).onBackdoor
      (fun q s => by cases q <;> dsimp only [fot, bkFn, StateT.run] <;> split_ifs <;> rfl)
      (ComputableInPolyTime.of_finite bkFn)
    normalize := otBoolStateDecoder.computableInPolyTime.encoding_comp
    growth := fun _ => 20
    growth_poly := PolyBounded.const 20
    preserve_onInput := fun _ s res _ =>
      (length_encOTBoolState_le res.2).trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ s res _ =>
      (length_encOTBoolState_le res.2).trans (Nat.le_add_left _ _) }⟩

/-- Every encoded reply of `(fot Bool).toProtocol` over `(fotBoolPartyPort, fotBoolBackPort)` has at
most `11` bits. -/
theorem fotBool_isReplyBounded :
    Machine.IsReplyBounded (fot Bool).toProtocol WordInterface.empty
      (WordInterface.protocol fotBoolPartyPort fotBoolBackPort) :=
  ⟨fun _ => 11, PolyBounded.const 11, fun _ q _ x _ => by
    rcases q with ⟨_, _⟩ | _
    · exact (length_fotBoolPartyPort_reply_le x.1).trans (by dsimp only; omega)
    · exact length_fotBoolBackPort_reply_le x.1⟩

/-! ### Pre-padded state codec and strict-PPT certificate for `fotFixedLen` -/

private structure FixedLenOTRaw : Type where
  msgLen : ℕ
  senderRaw : List Bool
  receiverChoice : Option Bool
  delivered : Bool
  aborted : Bool

private dec_structure encFixedLenOTRaw fixedLenOTRawDecoder : FixedLenOTRaw where
  msgLen : Decoder.unary,
  senderRaw : Decoder.bits,
  receiverChoice : (Decoder.option Decoder.bool),
  delivered : Decoder.bool,
  aborted : Decoder.bool

private def encodeSenderRaw (l : ℕ) (m : Option (OTMessages (List Bool))) : List Bool :=
  match m with
  | none => false :: List.replicate (3 * l + 1) false
  | some msgs => true :: encOTBitsMsgs msgs

private def decodeSenderRaw (w : List Bool) : Option (OTMessages (List Bool)) :=
  if w.headD false then some (otBitsMsgsDecoder.decode w.tail) else none

private theorem decodeSenderRaw_encode (l : ℕ) : ∀ m, decodeSenderRaw (encodeSenderRaw l m) = m
  | none => rfl
  | some _ => by
    simp only [encodeSenderRaw, decodeSenderRaw, List.headD_cons, ↓reduceIte, List.tail_cons,
      otBitsMsgsDecoder.decode_enc]

private def encodeFixedLenOT (s : FixedLenOTState) : FixedLenOTRaw :=
  ⟨s.msgLen, encodeSenderRaw s.msgLen s.ot.senderMsgs, s.ot.receiverChoice, s.ot.delivered,
    s.ot.aborted⟩

private def decodeFixedLenOT (r : FixedLenOTRaw) : FixedLenOTState :=
  ⟨r.msgLen, ⟨decodeSenderRaw r.senderRaw, r.receiverChoice, r.delivered, r.aborted⟩⟩

private theorem decodeFixedLenOT_encode (s : FixedLenOTState) :
    decodeFixedLenOT (encodeFixedLenOT s) = s := by
  rcases s with ⟨l, ⟨sm, rc, d, a⟩⟩
  simp only [encodeFixedLenOT, decodeFixedLenOT, decodeSenderRaw_encode]

private def fixedLenOTCodec : WordCodec FixedLenOTState where
  enc := ⟨fun s => encFixedLenOTRaw (encodeFixedLenOT s), fun _ _ h => by
    have := congrArg decodeFixedLenOT (encFixedLenOTRaw.injective h)
    rwa [decodeFixedLenOT_encode, decodeFixedLenOT_encode] at this⟩
  decode w := decodeFixedLenOT (fixedLenOTRawDecoder.decode w)
  decode_enc s := by
    change decodeFixedLenOT
      (fixedLenOTRawDecoder.decode (encFixedLenOTRaw (encodeFixedLenOT s))) = s
    rw [fixedLenOTRawDecoder.decode_enc, decodeFixedLenOT_encode]

@[local fun_prop] private theorem computable_encodeSenderRaw {α : Type} {ea : α ↪ List Bool}
    {l : α → ℕ} {m : α → Option (OTMessages (List Bool))}
    (hl : ComputableInPolyTime l ea encUnary)
    (hm : ComputableInPolyTime m ea (encSilentOption encOTBitsMsgs)) :
    ComputableInPolyTime (fun a => encodeSenderRaw (l a) (m a)) ea encBits :=
  (show ComputableInPolyTime (fun a => if (m a).isSome then [true] ++
      encOTBitsMsgs ((m a).getD ⟨[], []⟩) else [false] ++ List.replicate (3 * l a + 1) false)
      ea encBits by realize_ppt).of_enc_eq fun a => by cases m a <;> rfl

@[local fun_prop] private theorem computable_decodeSenderRaw {α : Type} {ea : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w ea encBits) :
    ComputableInPolyTime (fun a => decodeSenderRaw (w a)) ea (encSilentOption encOTBitsMsgs) := by
  have _ := otBitsMsgsDecoder.computableInPolyTime; realize_ppt [decodeSenderRaw]

private def normFixedLenOTRaw (r : FixedLenOTRaw) : FixedLenOTRaw :=
  encodeFixedLenOT (decodeFixedLenOT r)

@[local fun_prop] private theorem computable_normFixedLenOTRaw :
    ComputableInPolyTime normFixedLenOTRaw encFixedLenOTRaw encFixedLenOTRaw := by
  realize_ppt [normFixedLenOTRaw, encodeFixedLenOT, decodeFixedLenOT]

private theorem computable_fixedLenOT_recvOut :
    ComputableInPolyTime (fun r : FixedLenOTRaw => (decodeFixedLenOT r).ot.receiverOutput)
      encFixedLenOTRaw fotFixedLenPartyPort.reply := by
  have hraw : ComputableInPolyTime (fun r : FixedLenOTRaw =>
      if r.aborted then some (none : Option (List Bool))
      else if r.delivered && (decodeSenderRaw r.senderRaw).isSome && r.receiverChoice.isSome then
        let m := (decodeSenderRaw r.senderRaw).getD ⟨[], []⟩
        some (some (if r.receiverChoice.getD false then m.m₁ else m.m₀))
      else none) encFixedLenOTRaw (encSilentOption (encSilentOption encBits)) := by
    realize_ppt
  refine hraw.of_enc_eq fun r => ?_
  dsimp only [decodeFixedLenOT, OTState.receiverOutput, OTMessages.select]
  cases r.aborted <;> cases r.delivered <;> cases decodeSenderRaw r.senderRaw <;>
    cases r.receiverChoice <;> rfl

private theorem computable_fixedLenOT_stepInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × OTInput (List Bool)) × FixedLenOTRaw =>
        let res := fotFixedLenInput p.1.1 p.1.2 (decodeFixedLenOT p.2)
        (res.1, encodeFixedLenOT res.2))
      (encProd fotFixedLenPartyPort.query encFixedLenOTRaw)
      (encProd fotFixedLenPartyPort.reply encFixedLenOTRaw) := by
  have hq := computable_fixedLenOT_recvOut
  let branch : Fin 3 → (Fin 2 × OTInput (List Bool)) × FixedLenOTRaw →
      Option (OTOutput (List Bool)) × FixedLenOTRaw
    | 0 => fun p =>
      let r' := normFixedLenOTRaw p.2
      if p.1.1 == 0 && (decodeSenderRaw p.2.senderRaw).isNone then
        (none, { r' with senderRaw :=
          encodeSenderRaw p.2.msgLen (some (fitOTMessages p.2.msgLen (otBitsInputMsgs p.1.2))) })
      else (none, r')
    | 1 => fun p =>
      let r' := normFixedLenOTRaw p.2
      if !(p.1.1 == 0) && p.2.receiverChoice.isNone then
        (none, { r' with receiverChoice := some (otBitsInputChoice p.1.2) })
      else (none, r')
    | 2 => fun p =>
      if !(p.1.1 == 0) then ((decodeFixedLenOT p.2).ot.receiverOutput, normFixedLenOTRaw p.2)
      else (none, normFixedLenOTRaw p.2)
  refine (ComputableInPolyTime.finite_cases
    (output := encProd fotFixedLenPartyPort.reply encFixedLenOTRaw)
    (tagEncoding := encFinEnum (Fin 3))
    (tag := fun p : (Fin 2 × OTInput (List Bool)) × FixedLenOTRaw => otBitsInputTag p.1.2)
    (branch := branch) (by realize_ppt [fotFixedLenPartyPort, WordPort.party])
    fun t => ?_).of_enc_eq fun ⟨⟨i, x⟩, r⟩ => congrArg _ ?_
  · fin_cases t <;> dsimp only [branch] <;> realize_ppt [fotFixedLenPartyPort, WordPort.party]
  · have h1ne : (1 : Fin 2) ≠ 0 := by decide
    fin_cases i <;> cases x <;>
      dsimp only [branch, fotFixedLenInput, normFixedLenOTRaw, encodeFixedLenOT, decodeFixedLenOT,
        otBitsInputTag, otBitsInputMsgs, otBitsInputChoice, otInputEquiv, Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.elim_inr, Option.isSome_some, Option.isSome_none, Option.getD_some]
    · by_cases h : (decodeSenderRaw r.senderRaw).isNone = true <;> simp [h]
    · rfl
    · rfl
    · rfl
    · by_cases h : r.receiverChoice.isNone = true <;> simp [h]
    · simp only [Fin.mk_one, h1ne, ↓reduceIte, Bool.false_eq_true]; rfl

private theorem computable_fixedLenOT_stepBackdoor :
    ComputableInPolyTime
      (fun p : OTBackdoor × FixedLenOTRaw =>
        let res := fotFixedLenBackdoor p.1 (decodeFixedLenOT p.2)
        (res.1, encodeFixedLenOT res.2))
      (encProd fotBoolBackPort.query encFixedLenOTRaw)
      (encProd fotBoolBackPort.reply encFixedLenOTRaw) := by
  have : Finite OTBackdoor := Finite.of_equiv _ otBackdoorEquiv.symm
  have := finite_otStatus
  have hstat : ComputableInPolyTime OTBackdoorReply.status encOTStatus fotBoolBackPort.reply :=
    ComputableInPolyTime.of_finite _
  let branch : OTBackdoor → OTBackdoor × FixedLenOTRaw → OTBackdoorReply × FixedLenOTRaw
    | .query => fun p =>
      (.status ⟨(decodeSenderRaw p.2.senderRaw).isSome, p.2.receiverChoice.isSome,
        p.2.delivered, p.2.aborted⟩, normFixedLenOTRaw p.2)
    | .deliver => fun p =>
      if (decodeSenderRaw p.2.senderRaw).isSome && p.2.receiverChoice.isSome && !p.2.aborted then
        (.ack, { normFixedLenOTRaw p.2 with delivered := true })
      else (.ack, normFixedLenOTRaw p.2)
    | .abort => fun p =>
      if !p.2.delivered then (.ack, { normFixedLenOTRaw p.2 with aborted := true })
      else (.ack, normFixedLenOTRaw p.2)
  refine (ComputableInPolyTime.finite_cases
    (output := encProd fotBoolBackPort.reply encFixedLenOTRaw)
    (tagEncoding := fotBoolBackPort.query)
    (tag := fun p : OTBackdoor × FixedLenOTRaw => p.1) (branch := branch)
    (by realize_ppt) fun q => ?_).of_enc_eq fun ⟨q, r⟩ => congrArg _ ?_
  · cases q <;> dsimp only [branch] <;> realize_ppt
  · cases q with
    | query => rfl
    | deliver =>
      dsimp only [branch, fotFixedLenBackdoor, normFixedLenOTRaw, encodeFixedLenOT,
        decodeFixedLenOT]
      by_cases h : ((decodeSenderRaw r.senderRaw).isSome && r.receiverChoice.isSome &&
          !r.aborted) = true <;> simp [h]
    | abort =>
      dsimp only [branch, fotFixedLenBackdoor, normFixedLenOTRaw, encodeFixedLenOT,
        decodeFixedLenOT]
      by_cases h : (!r.delivered) = true <;> simp [h]

private theorem length_encFixedLenOTRaw (r : FixedLenOTRaw) :
    (encFixedLenOTRaw r).length =
      2 * r.msgLen + 2 * r.senderRaw.length +
        2 * (encSilentOption encBool r.receiverChoice).length + 7 := by
  enc_len [encFixedLenOTRaw_apply]

private theorem length_fixedLenOTCodec (s : FixedLenOTState) :
    (fixedLenOTCodec.enc s).length =
      2 * s.msgLen + 2 * (encodeSenderRaw s.msgLen s.ot.senderMsgs).length +
        2 * (encSilentOption encBool s.ot.receiverChoice).length + 7 :=
  length_encFixedLenOTRaw (encodeFixedLenOT s)

private theorem length_fixedLenOT_input_le (q : Fin 2 × OTInput (List Bool))
    (s : FixedLenOTState) :
    (fixedLenOTCodec.enc (fotFixedLenInput q.1 q.2 s).2).length ≤
      (fixedLenOTCodec.enc s).length + 4 ∧
    (fotFixedLenPartyPort.reply (fotFixedLenInput q.1 q.2 s).1).length ≤
      (fixedLenOTCodec.enc s).length + 2 := by
  have hnone : (fotFixedLenPartyPort.reply none).length ≤ (fixedLenOTCodec.enc s).length + 2 := by
    rw [length_fotFixedLenPartyPort_reply]; exact Nat.zero_le _
  rcases q with ⟨i, x⟩
  by_cases hi : i = 0
  · subst hi
    cases x with
    | send msgs =>
      rcases s with ⟨l, ⟨_ | cur, rc, d, a⟩⟩
      · have hfit : (encOTBitsMsgs (fitOTMessages l msgs)).length = 3 * l + 1 := by
          rw [length_encOTBitsMsgs, length_fitOTMessages_m₀, length_fitOTMessages_m₁]; omega
        refine ⟨?_, hnone⟩
        simp only [fotFixedLenInput, ↓reduceIte, Option.isNone_none, length_fixedLenOTCodec,
          encodeSenderRaw, List.length_cons, List.length_replicate, hfit]
        omega
      · exact ⟨Nat.le_add_right _ _, hnone⟩
    | choose _ | query => exact ⟨Nat.le_add_right _ _, hnone⟩
  · cases x with
    | choose b =>
      rcases s with ⟨l, ⟨sm, _ | _, d, a⟩⟩
      · refine ⟨?_, ?_⟩
        · simp only [fotFixedLenInput, hi, ↓reduceIte, Option.isNone_none, length_fixedLenOTCodec]
          have hb : (encSilentOption encBool (some b)).length = 2 := by cases b <;> rfl
          have hn : (encSilentOption encBool none).length = 0 := rfl
          omega
        · simp only [fotFixedLenInput, hi, ↓reduceIte, Option.isNone_none]; exact hnone
      · simp only [fotFixedLenInput, hi, ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
        exact ⟨Nat.le_add_right _ _, hnone⟩
    | query =>
      refine ⟨by simp only [fotFixedLenInput, hi, ↓reduceIte]; exact Nat.le_add_right _ _, ?_⟩
      simp only [fotFixedLenInput, hi, ↓reduceIte, OTState.receiverOutput]
      split_ifs
      · have hab := length_fotFixedLenPartyPort_reply (some .aborted)
        dsimp only at hab
        omega
      · rcases s with ⟨l, ⟨_ | msgs, _ | b, d, a⟩⟩
        all_goals try exact hnone
        have hm := length_encOTBitsMsgs msgs
        have hsel : (msgs.select b).length ≤ (encOTBitsMsgs msgs).length := by
          cases b <;> simp only [OTMessages.select, Bool.false_eq_true, ↓reduceIte] <;> omega
        have hr := length_fotFixedLenPartyPort_reply (some (.delivered (msgs.select b)))
        rw [length_fixedLenOTCodec]
        simp only [encodeSenderRaw, List.length_cons] at hr ⊢
        omega
      · exact hnone
    | send _ => exact ⟨by simp only [fotFixedLenInput, hi, ↓reduceIte]; exact Nat.le_add_right _ _,
        by simp only [fotFixedLenInput, hi, ↓reduceIte]; exact hnone⟩

private theorem length_fixedLenOT_backdoor_le (q : OTBackdoor) (s : FixedLenOTState) :
    (fixedLenOTCodec.enc (fotFixedLenBackdoor q s).2).length ≤ (fixedLenOTCodec.enc s).length := by
  cases q <;> dsimp only [fotFixedLenBackdoor] <;> (try split_ifs) <;>
    simp only [length_fixedLenOTCodec, le_rfl]

private theorem wordStep_fixedLenOT_isPPTOn {Q R : Type} (port : WordPort Q R)
    (stepFn : Q → FixedLenOTState → R × FixedLenOTState)
    (step : Q → StateT FixedLenOTState ProbComp R)
    (hEq : ∀ q s, (step q).run s = pure (stepFn q s))
    (hPoly : ComputableInPolyTime
      (fun p : Q × FixedLenOTRaw =>
        let res := stepFn p.1 (decodeFixedLenOT p.2); (res.1, encodeFixedLenOT res.2))
      (encProd port.query encFixedLenOTRaw) (encProd port.reply encFixedLenOTRaw)) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep port fixedLenOTCodec step) := by
  have hq := port.queryDecoder.computableInPolyTime
  have hs := fixedLenOTRawDecoder.computableInPolyTime
  have hprep : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (port.queryDecoder.decode p.1, fixedLenOTRawDecoder.decode p.2))
      (encProd encBits encBits) (encProd port.query encFixedLenOTRaw) := by realize_ppt
  have hW : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let res := stepFn (port.queryDecoder.decode p.1)
          (decodeFixedLenOT (fixedLenOTRawDecoder.decode p.2))
        (port.reply res.1, encFixedLenOTRaw (encodeFixedLenOT res.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (hPoly.comp hprep).of_enc_eq fun _ => rfl
  exact hW.isPPTOn.congr fun p => by
    dsimp only [IdealFunctionality.wordStep, fixedLenOTCodec]; rw [hEq, map_pure]; rfl

private noncomputable def fotFixedLenCert {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (fotFixedLen len).PPTCertificate fotFixedLenPartyPort fotBoolBackPort :=
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => encodeFixedLenOT { msgLen := len p.1 })
      (encProd encUnary (encFinite (Finset (Fin 2)))) encFixedLenOTRaw := by
    realize_ppt [encodeFixedLenOT]
  { stateCodec := fixedLenOTCodec
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      simp only [fotFixedLen, fixedLenOTCodec, map_pure]; rfl
    onInput := wordStep_fixedLenOT_isPPTOn fotFixedLenPartyPort (fun q => fotFixedLenInput q.1 q.2)
      (fun q => (fotFixedLen len).onInput q.1 q.2) (fun _ _ => rfl) computable_fixedLenOT_stepInput
    onBackdoor := wordStep_fixedLenOT_isPPTOn fotBoolBackPort fotFixedLenBackdoor
      (fotFixedLen len).onBackdoor (fun _ _ => rfl) computable_fixedLenOT_stepBackdoor
    normalize := (computable_normFixedLenOTRaw.comp
      fixedLenOTRawDecoder.computableInPolyTime).encoding_comp
    growth := fun _ => 4
    growth_poly := PolyBounded.const 4
    preserve_onInput := fun _ s res hres => by
      simp only [fotFixedLen, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
      exact (length_fixedLenOT_input_le _ s).1
    preserve_onBackdoor := fun _ s res hres => by
      simp only [fotFixedLen, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
      exact (length_fixedLenOT_backdoor_le _ s).trans (Nat.le_add_right _ _) }

/-- In the word-port UC model over `(fotFixedLenPartyPort, fotBoolBackPort)`, `fotFixedLen len`
is uniform strict PPT whenever `len` is computable in polynomial time from unary `κ` to unary
`len κ` (equivalently, binary polynomial-time computable and polynomially bounded). -/
theorem fotFixedLen_isPPT {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary) :
    (fotFixedLen len).IsPPT fotFixedLenPartyPort fotBoolBackPort :=
  ⟨fotFixedLenCert hlen⟩

/-- `(fotFixedLen len).toProtocol` admits a `PPTCertificate` satisfying `StepPolyBounded cert 11 0`
whenever `ComputableInPolyTime len encUnary encUnary`. -/
theorem fotFixedLen_exists_stepPolyBounded {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    ∃ cert : PPTCertificate (fotFixedLen len).toProtocol WordInterface.empty
      (WordInterface.protocol fotFixedLenPartyPort fotBoolBackPort),
      StepPolyBounded cert 11 0 := by
  refine ⟨(fotFixedLenCert hlen).toProtocol, fun p q s y hy => ?_⟩
  rcases q with ⟨i, x⟩ | bq <;>
    dsimp only [IdealFunctionality.toProtocol, fotFixedLen, StateT.run,
      IdealFunctionality.PPTCertificate.toProtocol, fotFixedLenCert,
      WordInterface.protocol, WordInterface.sum, WordInterface.net] at hy ⊢ <;>
    rw [ProbOracleComp.sample_pure] at hy <;>
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
  · have h := length_fixedLenOT_input_le (i, x) s
    dsimp only at h ⊢; simp only [pow_zero, mul_one]; exact ⟨by omega, by omega⟩
  · have hb : (fotBoolBackPort.reply (fotFixedLenBackdoor bq s).1).length ≤ 11 :=
      length_fotBoolBackPort_reply_le _
    have hs := length_fixedLenOT_backdoor_le bq s
    simp only [pow_zero, mul_one]; exact ⟨by omega, by omega⟩

/-! ### Checked wire-layout pins and zero-length boundary witness -/

private example :
    let msgs : OTMessages (List Bool) := ⟨[true, false], []⟩
    let dP := fotFixedLenPartyPort.queryDecoder.decode
    dP (fotFixedLenPartyPort.query (0, .send msgs)) = (0, .send msgs) ∧
      dP (fotFixedLenPartyPort.query (1, .choose true)) = (1, .choose true) ∧
      dP (fotFixedLenPartyPort.query (1, .query)) = (1, .query) ∧
      fotFixedLenPartyPort.reply none = [] ∧
      fotFixedLenPartyPort.reply (some .aborted) = [true] ∧
      fotFixedLenPartyPort.reply (some (.delivered [true, false])) = [true, true, true, false] ∧
      fotBoolBackPort.reply .ack = [] ∧
      fotFixedLenIdealNetPort.queryDecoder.decode
        (fotFixedLenIdealNetPort.query (.inr .deliver)) = .inr .deliver ∧
      (fotBoolBackPort.reply (.status ⟨true, true, true, true⟩)).length ≤ 11 :=
  ⟨fotFixedLenPartyPort.queryDecoder.decode_enc _,
    fotFixedLenPartyPort.queryDecoder.decode_enc _,
    fotFixedLenPartyPort.queryDecoder.decode_enc _, by decide, by decide, by decide, by decide,
    fotFixedLenIdealNetPort.queryDecoder.decode_enc _, length_fotBoolBackPort_reply_le _⟩

private example :
    let s0 : FixedLenOTState := { msgLen := 0 }
    let s1 := (fotFixedLenInput 0 (.send ⟨[true, false], [true]⟩) s0).2
    let s2 := (fotFixedLenInput 1 (.choose false) s1).2
    let s3 := (fotFixedLenBackdoor .deliver s2).2
    (fotFixedLenInput 1 .query s3).1 = some (.delivered []) :=
  rfl

end Cslib.Crypto.Protocols.UC

end
